# percolator-phoenix-feed

Gold, oil, 56 stocks and funds, 7 currency pairs and 57 crypto markets for Percolator, with prices that are already on
Solana.

Phoenix keeps the prices of all its perps in one account on mainnet, its `PerpAssetMap`. For each market that account has
what five oracle keys last said, and it is rewritten every few slots. This is a small Lean program that reads one market
of it and writes Percolator's own custom feed. Percolator's oracle adapter takes that feed as it is, with no change to
the adapter or to Core.

There is no API, no price service to pay, no key and no setting. Anybody can push a price, and all that a push can do is
copy what Phoenix's account says.

**Status: tested on LiteSVM with mainnet's own bytes. Not deployed. No third-party audit.**

## What it writes

* **price**: the middle one of the oracles' prices, not Phoenix's mark. Phoenix's order book moves the mark.
* **confidence**: the largest distance from that price to any oracle that counts, and to Phoenix's mark. If they
  disagree, the feed gets wide and the adapter's `maxConfBps` refuses it.
* **publish slot**: the latest slot since which three of the five have spoken. Two that go on alone do not make a price
  look fresh.

An asset that costs less than a cent is priced by the thousand, because the adapter takes no price below $0.01. That is
six of the 124 today: SKR, MON, PUMP, kBONK, kSHIB, kPEPE.

## What is proved

`PhoenixFeed/Proofs.lean`, about the functions in `Rules.lean` that the program calls, for any slots, prices and mark. No
`sorry`, no axioms besides Lean's own.

* The published slot has three oracles behind it, and no later one has (`since_quorum`, `since_latest`).
* The price is one that an oracle gave, at least half of those that count are at or below it, and at least half at or
  above (`middle_heard`, `middle_low`, `middle_high`). One liar among three to five cannot take it past the others.
* The mark cannot move the price (`middle_ignores_mark`).
* Every price that counts, and the mark, is within the confidence, also after the change of units (`width_oracles`,
  `width_mark`, `scale_covers`).
* The change from ticks to millionths is exact, rounded down, never 0 and never above Percolator's largest price
  (`scale_exact`, `up_down`).

Not proved: that `Program.lean` loads the right bytes of the account. That is tested. `lean-svm` certifies the
compilation; its check of the read bounds finds no certificate for this program.

## What is tested

With the Core and the oracle adapter that run on mainnet (round 17), and Phoenix's account as it was at slots 486931483
and 486933041:

* All 124 markets that Phoenix lists become Percolator markets and get their price.
* Two accounts trade bitcoin, gold, two stocks and a currency at the first prices and close at the second ones. The money
  that changes hands is the move of the prices, to the millionth.
* One or two oracles lie, by any amount: the price stays with the others, and the adapter refuses it for its width.
* Two of five go on alone: the price goes stale.
* Wrong owner, wrong map, wrong market, a market that left its place, a second `Init`, odd ticks, 3,000 random inputs
  against a second reader written in Rust.

A push is 550 compute units. Push, record and crank together are at most 4,339 and 411 bytes.

## What it costs

| | SOL |
| --- | --- |
| the program, once, for everybody | about 0.024 |
| a feed, once for each market | 0.0006 |
| Percolator's market and adapter account, once for each market | 0.0030 |
| a price update | 0.000005 for a transaction, paid by whoever sends it |

A trade can carry its own price update, so a market without trades needs no keeper to have a fresh price when somebody
comes. Core still limits how far one update moves the mark, so a market that slept through a large move needs several.

## Before you use it

* **You trust Phoenix.** One key of theirs is the oracle authority, and their program can be upgraded. Five oracle keys
  are not proof of five independent parties.
* **At weekends the stocks are Phoenix's own price.** Its docs say that outside external hours (for stocks Friday to
  Sunday 8 pm New York) the index follows Phoenix's order book. Then the oracles' prices are not independent of that
  book, and whoever moves it moves this feed. Commodities and currencies have such hours too. At the reopening the price
  can jump. A market on these needs margins for that, or its own closing hours.
* **The layout is Phoenix's.** If they change the size, the marker or the market's place, the feed refuses and the market
  goes stale. A change that keeps all three would not be noticed.
* Prices are in dollars, or in the currency that Phoenix quotes: USDJPY is in yen.

## Run it

```
python3 scripts/live.py     # what the feed would say now, for every market; needs only Python
bash scripts/test.sh        # the tests; needs Rust 1.97.1
bash scripts/build.sh       # the proofs, then the program from Lean, with the same hash; needs elan
```

Apache-2.0. The parts from percolator-lean and the bytes from mainnet are listed in `NOTICE`.
