#!/usr/bin/env python3
"""Read Phoenix's PerpAssetMap from mainnet now and print what the feed would say for each market.

Needs only Python. It sends nothing. RPC=<url> uses another RPC than the public one.
"""
import base64, json, os, struct, urllib.request

MAP = "2nHGAaEw3D5dd4hVueaUNoygkQFmoeKqRQWnSPqSMFUC"
RPC = os.environ.get("RPC", "https://api.mainnet-beta.solana.com")

body = {"jsonrpc": "2.0", "id": 1, "method": "getAccountInfo", "params": [MAP, {"encoding": "base64"}]}
request = urllib.request.Request(RPC, json.dumps(body).encode(), {"content-type": "application/json"})
answer = json.load(urllib.request.urlopen(request, timeout=60))["result"]
now, data = answer["context"]["slot"], base64.b64decode(answer["value"]["data"][0])
assert answer["value"]["owner"] == "EtrnLzgbS7nMMy5fbD42kXiUzGg8XQzJ972Xtk1cjWih"
word = lambda at: struct.unpack_from("<Q", data, at)[0]

print(f"slot {now}\n{'place':>5} {'market':16} {'price':>16} {'width bps':>10} {'age, slots':>10}")
for place in range(struct.unpack_from("<I", data, 32)[0]):
    at = 48 + 1584 * place
    if data[at + 1583] or data[at + 1466]:
        continue
    name = data[at:at + 16].rstrip(b"\0").decode()
    mark, tick = word(at + 40), word(at + 952) * 10.0 ** struct.unpack_from("<b", data, at + 962)[0]
    said = [(word(at + 48 + 16 * i), word(at + 56 + 16 * i)) for i in range(5)]
    since = sorted(s for s, _ in said)[2]
    prices = sorted(p for s, p in said if s >= since)
    middle = prices[(len(prices) - 1) // 2]
    if not since or not middle:
        print(f"{place:5} {name:16} {'no price':>16}")
        continue
    width = max(abs(p - middle) for p in prices + [mark])
    print(f"{place:5} {name:16} {middle * tick / 1e6:16.6f} {width / middle * 1e4:10.1f} {now - since:10}")
