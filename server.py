#!/usr/bin/env python3
"""
SQUIDGE multiplayer server. Python 3.8+, standard library only.

    python3 server.py                 # serve on port 8765
    python3 server.py --port 9000

Open the printed address on any computer or phone on the same network. The
same port serves the game page and the WebSocket.

How it works: one player in each room (the host) runs the physics. Guests send
their inputs, the host sends world snapshots, and this server relays both,
manages rooms, and hands the simulation to another player if the host leaves
or goes quiet.
"""
import argparse, asyncio, base64, hashlib, json, os, random, socket, struct, time

HERE = os.path.dirname(os.path.abspath(__file__))
GUID = b"258EAFA5-E914-47DA-95CA-C5AB0DC85B11"
MAX_PLAYERS = 8
MAX_ROOMS = 200
MAX_CLIENTS = 800
MAX_HOST_MSG = 70_000        # a full world snapshot
MAX_GUEST_MSG = 2_048
BACKLOG = 256 * 1024         # bytes queued to a slow client before frames are skipped
HOST_SILENCE = 5.0           # seconds without a snapshot before the host is replaced
IDLE_TIMEOUT = 40.0
LEVELS = 16          # fifteen levels plus Squidge City
CODE_CHARS = "ABCDEFGHJKLMNPQRSTUVWXYZ23456789"

rooms = {}
clients = set()


class Closed(Exception):
    pass


def clean(value, limit):
    text = value if isinstance(value, str) else ""
    return "".join(c for c in text if c.isprintable()).strip()[:limit]


def small_int(value, low, high):
    return max(low, min(high, value)) if isinstance(value, int) and not isinstance(value, bool) else low


class Client:
    def __init__(self, reader, writer):
        self.r, self.w = reader, writer
        self.room = None
        self.id = 0
        self.name, self.color = "Squidge", 0
        self.behind = False
        self.budget, self.stamp = 200.0, time.monotonic()

    # ---- WebSocket framing ----
    def frame(self, op, data):
        n = len(data)
        if n < 126:
            head = struct.pack("!BB", 0x80 | op, n)
        elif n < 65536:
            head = struct.pack("!BBH", 0x80 | op, 126, n)
        else:
            head = struct.pack("!BBQ", 0x80 | op, 127, n)
        if not self.w.is_closing():
            self.w.write(head + data)

    def send(self, **msg):
        self.frame(1, json.dumps(msg, separators=(",", ":")).encode())

    def queued(self):
        return self.w.transport.get_write_buffer_size()

    async def recv(self):
        """Return (opcode, payload) for one whole message, answering pings on the way."""
        parts, kind, size = [], 0, 0
        while True:
            b0, b1 = await self.r.readexactly(2)
            op, n = b0 & 15, b1 & 127
            if b0 & 0x70 or not b1 & 0x80:
                raise Closed
            if n == 126:
                n = struct.unpack("!H", await self.r.readexactly(2))[0]
            elif n == 127:
                n = struct.unpack("!Q", await self.r.readexactly(8))[0]
            limit = MAX_HOST_MSG if self.room and self.room.host is self else MAX_GUEST_MSG
            # a just-demoted host may still have one snapshot in flight
            if n + size > max(limit, MAX_HOST_MSG if self.room else 0) or (op >= 8 and n > 125):
                raise Closed
            mask = await self.r.readexactly(4)
            data = await self.r.readexactly(n)
            if n:
                key = (mask * (n // 4 + 1))[:n]
                data = (int.from_bytes(data, "big") ^ int.from_bytes(key, "big")).to_bytes(n, "big")
            if op == 8:
                raise Closed
            if op == 9:
                self.frame(10, data)
                continue
            if op == 10:
                continue
            if op:
                if parts:
                    raise Closed
                kind = op
            elif not kind:
                raise Closed
            parts.append(data)
            size += n
            if b0 & 0x80:
                return kind, b"".join(parts)

    def allow(self):
        """Token bucket: generous for 60 messages a second, fatal for floods."""
        now = time.monotonic()
        self.budget = min(200.0, self.budget + (now - self.stamp) * 90)
        self.stamp = now
        self.budget -= 1
        return self.budget > 0


class Room:
    def __init__(self, code, public, level):
        self.code, self.public, self.level = code, public, level
        self.members = {}
        self.host = None
        self.epoch = 0           # grows on every level or host change
        self.last_state = time.monotonic()

    def info(self):
        return [{"id": c.id, "name": c.name, "color": c.color} for c in self.members.values()]

    def broadcast(self, skip=None, **msg):
        for c in self.members.values():
            if c is not skip:
                c.send(**msg)

    def add(self, c):
        c.id = next(i for i in range(1, MAX_PLAYERS + 1) if i not in self.members)
        self.members[c.id] = c
        c.room, c.behind = self, False
        if self.host is None:
            self.host = c
            self.last_state = time.monotonic()
        c.send(t="joined", id=c.id, code=self.code, host=self.host.id, level=self.level,
               epoch=self.epoch, players=self.info())
        self.broadcast(skip=c, t="join", id=c.id, name=c.name, color=c.color)
        if self.host is not c:
            self.host.send(t="resync")

    def remove(self, c):
        self.members.pop(c.id, None)
        c.room = None
        if not self.members:
            rooms.pop(self.code, None)
            return
        self.broadcast(t="leave", id=c.id)
        if self.host is c:
            self.promote(next(iter(self.members.values())))

    def promote(self, c):
        self.host = c
        self.epoch = (self.epoch + 1) % 256
        self.last_state = time.monotonic()
        self.broadcast(t="host", id=c.id, epoch=self.epoch)

    def relay_state(self, data):
        # byte 3 is the epoch: drop snapshots from before a level or host change
        if len(data) < 16 or data[0] != 1 or data[3] != self.epoch:
            return
        self.last_state = time.monotonic()
        need = False
        for c in self.members.values():
            if c is self.host:
                continue
            q = c.queued()
            if c.behind:
                # snapshots are deltas, so a client that missed some waits for a full one
                if q < BACKLOG // 8:
                    if data[2] & 1:
                        c.behind = False
                    else:
                        need = True
                        continue
                else:
                    continue
            elif q > BACKLOG:
                c.behind = True
                continue
            c.frame(2, data)
        if need:
            self.host.send(t="resync")


def make_room(public, level):
    if len(rooms) >= MAX_ROOMS:
        return None
    while True:
        code = "".join(random.choice(CODE_CHARS) for _ in range(4))
        if code not in rooms:
            rooms[code] = Room(code, public, level)
            return rooms[code]


def on_text(c, raw):
    try:
        m = json.loads(raw)
    except (ValueError, RecursionError):
        return
    if not isinstance(m, dict):
        return
    t = m.get("t")
    if t == "list":
        found = [r for r in rooms.values() if r.public and len(r.members) < MAX_PLAYERS][:30]
        c.send(t="rooms", rooms=[{"code": r.code, "n": len(r.members), "level": r.level,
                                  "host": r.host.name} for r in found])
    elif t in ("create", "join"):
        c.name = clean(m.get("name"), 14) or "Squidge"
        c.color = small_int(m.get("color"), 0, 7)
        if t == "create":
            room = make_room(m.get("public") is not False, small_int(m.get("level"), 0, LEVELS - 1))
            if room is None:
                return c.send(t="error", m="The server is full. Try again soon.")
        else:
            room = rooms.get(clean(m.get("code"), 4).upper())
            if room is None:
                return c.send(t="error", m="No room with that code.")
            if room is not c.room and len(room.members) >= MAX_PLAYERS:
                return c.send(t="error", m="That room is full.")
        if c.room is room:
            return
        if c.room:
            c.room.remove(c)
        room.add(c)
    elif t == "leave":
        if c.room:
            c.room.remove(c)
    elif t == "ping":
        c.send(t="pong", n=small_int(m.get("n"), 0, 2 ** 40))
    elif c.room and t == "chat":
        text = clean(m.get("m"), 120)
        if text:
            c.room.broadcast(t="chat", id=c.id, m=text)
    elif c.room and t == "level" and c.room.host is c:
        r = c.room
        r.level = small_int(m.get("level"), 0, LEVELS - 1)
        r.epoch = (r.epoch + 1) % 256
        r.last_state = time.monotonic()
        r.broadcast(t="level", level=r.level, epoch=r.epoch)


def on_binary(c, data):
    r = c.room
    if not r:
        return
    if r.host is c:
        r.relay_state(data)
    elif len(data) <= 64 and data[:1] == b"\x02" and r.host.queued() < BACKLOG:
        r.host.frame(2, bytes([2, c.id]) + data[1:])   # stamp the real sender


# ---- HTTP ----
def reply(writer, status, body=b"", kind="text/plain; charset=utf-8"):
    writer.write((f"HTTP/1.1 {status}\r\nContent-Type: {kind}\r\nContent-Length: {len(body)}\r\n"
                  "Cache-Control: no-cache\r\nX-Content-Type-Options: nosniff\r\nConnection: close\r\n\r\n").encode() + body)


async def serve(reader, writer):
    client = None
    try:
        head = await asyncio.wait_for(reader.readuntil(b"\r\n\r\n"), 10)
        lines = head.decode("latin-1").split("\r\n")
        method, path, _ = (lines[0].split(" ") + ["", ""])[:3]
        headers = {}
        for line in lines[1:]:
            k, _, v = line.partition(":")
            headers[k.strip().lower()] = v.strip()
        if headers.get("upgrade", "").lower() == "websocket":
            key = headers.get("sec-websocket-key", "")
            if not key or len(clients) >= MAX_CLIENTS:
                return reply(writer, "503 Service Unavailable")
            accept = base64.b64encode(hashlib.sha1(key.encode() + GUID).digest()).decode()
            writer.write(("HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\n"
                          f"Sec-WebSocket-Accept: {accept}\r\n\r\n").encode())
            sock = writer.get_extra_info("socket")
            if sock is not None:
                sock.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
            client = Client(reader, writer)
            clients.add(client)
            while True:
                op, data = await asyncio.wait_for(client.recv(), IDLE_TIMEOUT)
                if not client.allow():
                    break
                if op == 1:
                    on_text(client, data)
                elif op == 2:
                    on_binary(client, data)
        elif method not in ("GET", "HEAD"):
            reply(writer, "405 Method Not Allowed")
        elif path.split("?")[0] in ("/", "/index.html", "/client.html"):
            # read per request so edits show up on refresh
            try:
                with open(os.path.join(HERE, "client.html"), "rb") as f:
                    reply(writer, "200 OK", f.read() if method == "GET" else b"", "text/html; charset=utf-8")
            except OSError:
                reply(writer, "404 Not Found", b"client.html must sit next to server.py")
        else:
            reply(writer, "404 Not Found", b"Not found")
        await writer.drain()
    except (Closed, asyncio.IncompleteReadError, asyncio.LimitOverrunError, asyncio.TimeoutError, OSError):
        pass
    finally:
        if client:
            clients.discard(client)
            if client.room:
                client.room.remove(client)
        try:
            writer.close()
        except OSError:
            pass


async def watchdog():
    """Replace hosts that froze, e.g. a phone that was locked mid-game."""
    while True:
        await asyncio.sleep(1)
        now = time.monotonic()
        for r in list(rooms.values()):
            if len(r.members) > 1 and now - r.last_state > HOST_SILENCE:
                ids = sorted(r.members)
                later = [i for i in ids if i > r.host.id] or ids
                r.promote(r.members[later[0]])


def lan_address():
    s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    try:
        s.connect(("192.0.2.1", 9))   # no packet is sent; this only picks a route
        return s.getsockname()[0]
    except OSError:
        return None
    finally:
        s.close()


async def main():
    ap = argparse.ArgumentParser(description="SQUIDGE multiplayer server")
    ap.add_argument("--host", default="0.0.0.0", help="address to listen on (default: all)")
    ap.add_argument("--port", type=int, default=8765)
    a = ap.parse_args()
    server = await asyncio.start_server(serve, a.host, a.port, limit=1 << 17)
    print(f"SQUIDGE is running\n  this computer : http://localhost:{a.port}")
    ip = lan_address()
    if ip and a.host in ("0.0.0.0", ip):
        print(f"  same network  : http://{ip}:{a.port}   (open this on phones)")
    print("Ctrl+C to stop", flush=True)
    task = asyncio.create_task(watchdog())
    async with server:
        await server.serve_forever()
    await task


if __name__ == "__main__":
    try:
        asyncio.run(main())
    except KeyboardInterrupt:
        pass
