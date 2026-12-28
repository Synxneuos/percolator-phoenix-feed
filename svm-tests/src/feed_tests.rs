use super::*;
use crate::phoenix::*;
use crate::world::*;

fn find(all: &[Listed], symbol: &str) -> Listed {
    all.iter().find(|l| l.symbol == symbol).unwrap_or_else(|| panic!("no {symbol}")).clone()
}

/// The feed holds what a second reading of the map, with a sort instead of counting, says.
fn holds(p: &Phoenix, feed: Address, l: &Listed) {
    let (ticks, width, since) = l.expected();
    let (price, conf, slot) = p.read(feed);
    assert_eq!(slot, since, "{}", l.symbol);
    assert_eq!(price, (ticks as f64 * l.tick * l.units as f64 + 1e-6).floor() as u64, "{}", l.symbol);
    let exact = width as f64 * l.tick * l.units as f64;
    assert!(conf as f64 >= exact && conf as f64 <= exact + 2.001, "{}: {conf} for {exact}", l.symbol);
}

/// Every market that Phoenix lists, crypto, stocks, funds, commodities and currencies, becomes a
/// market of Percolator's mainnet Core through Percolator's mainnet adapter.
#[test]
fn all_markets() {
    let mut p = Phoenix::new();
    let all = listed(&map_at(FIRST));
    assert_eq!(all.len(), 124);
    let terms = p.w.terms();
    let mut most = (0, 0);
    let lines: Vec<_> = all.iter().map(|l| p.line(l, &terms, 500)).collect();
    p.w.wait(1); // Core takes no price in the slot of a market's creation
    for (l, line) in all.iter().zip(&lines) {
        let (units, bytes) = p.update(line).unwrap_or_else(|e| panic!("{}: {e}", l.symbol));
        most = (most.0.max(units), most.1.max(bytes));
        holds(&p, line.feed, l);
        assert_eq!(p.mark(line), p.read(line.feed).0, "{}", l.symbol);
    }
    println!("{} markets, push + record + crank: at most {} units, {} bytes", all.len(), most.0, most.1);
}

#[test]
fn units_of_a_push() {
    let mut p = Phoenix::new();
    let all = listed(&map_at(FIRST));
    let feed = p.new_feed(&find(&all, "GOLD"));
    let (units, bytes) = p.w.send(p.push_ix(feed, MAP), &[]).unwrap();
    println!("push alone: {units} units, {bytes} bytes");
}

/// Bitcoin, gold, two stocks and a currency are traded between two accounts. Some minutes of real
/// mainnet later the prices have moved, and the money moves with them.
#[test]
fn trades_follow_the_price() {
    let mut p = Phoenix::new();
    let (then, now) = (listed(&map_at(FIRST)), listed(&map_at(SECOND)));
    let terms = p.w.terms();
    let names = ["BTC", "GOLD", "NVDA", "ANT", "EURUSD"];
    let lines: Vec<_> = names.iter().map(|n| p.line(&find(&then, n), &terms, 500)).collect();
    set_slot(&mut p.w.svm, FIRST + 3);
    for line in &lines {
        p.update(line).unwrap();
    }
    let (alice, bob) = (p.w.owner(1_000_000 * U), p.w.owner(1_000_000 * U));
    for line in &lines {
        p.w.trade(line.market, &alice, &bob, U).unwrap();
    }
    let old: Vec<u64> = lines.iter().map(|l| p.mark(l)).collect();
    p.map(map_at(SECOND));
    for step in 0..40 {
        // the price goes there in steps of at most 0.75%
        set_slot(&mut p.w.svm, SECOND + 2 + 2 * step);
        for line in &lines {
            p.update(line).unwrap();
        }
    }
    let mut gained = 0i64;
    for ((name, line), old) in names.iter().zip(&lines).zip(old) {
        let l = find(&now, name);
        holds(&p, line.feed, &l);
        assert_eq!(p.mark(line), p.read(line.feed).0, "{name}");
        println!("{name}: {old} -> {}", p.mark(line));
        gained += p.mark(line) as i64 - old as i64;
    }
    assert_ne!(gained, 0);
    // Core trades only settled portfolios. Then both leave, and the difference of what they take out is the move of the prices
    p.w.keeper();
    for (line, name) in lines.iter().zip(names) {
        p.w.trade(line.market, &bob, &alice, U).unwrap_or_else(|e| panic!("{name}: {e}"));
    }
    let (a, b) = (p.w.money(&alice) as i64, p.w.money(&bob) as i64);
    println!("alice {a}, bob {b}, prices moved by {gained}");
    assert_eq!((a, b), (1_000_000 * U as i64 + gained, 1_000_000 * U as i64 - gained));
}

/// Percolator's adapter takes no price below a cent, so an asset that costs less is priced by the thousand.
#[test]
fn less_than_a_cent() {
    let mut p = Phoenix::new();
    let all = listed(&map_at(FIRST));
    let cheap: Vec<_> = all.iter().filter(|l| l.units == 1_000).collect();
    println!("by the thousand: {:?}", cheap.iter().map(|l| &l.symbol).collect::<Vec<_>>());
    assert_eq!(cheap.len(), 6);
    let mut skr = find(&all, "SKR");
    skr.units = 1;
    let line = p.line(&skr, &p.w.terms(), 500);
    p.w.wait(1);
    let error = p.update(&line).expect_err("less than a cent");
    assert!(error.contains("InstructionError(2, Custom(103))"), "{error}");
    for units in [0, 2, 999, 1_001, u64::MAX] {
        skr.units = units;
        let key = create_prog_acc_kp(&mut p.w.svm, &p.feed, FEED_SIZE);
        p.w.refused(p.init_ix(key.pubkey(), MAP, &skr), &[&key], "units");
    }
}

/// The price of one or two oracles, however wrong, cannot leave the range of the others, and it widens the feed so much
/// that Percolator's adapter does not take it.
#[test]
fn a_lying_oracle() {
    let mut p = Phoenix::new();
    let map = map_at(FIRST);
    let gold = find(&listed(&map), "GOLD");
    let terms = p.w.terms();
    let line = p.line(&gold, &terms, 100);
    set_slot(&mut p.w.svm, FIRST + 3);
    p.update(&line).unwrap();
    let honest = p.mark(&line);
    for liars in [vec![0], vec![4], vec![1, 3]] {
        for lie in [1u64, 1_000_000] {
            // everyone has spoken in the same slot, so that all five count
            let mut wrong = map.clone();
            for i in 0..5 {
                let at = oracle_at(&gold, i);
                wrong[at..at + 8].copy_from_slice(&(FIRST + 3).to_le_bytes());
                if liars.contains(&i) {
                    wrong[at + 8..at + 16].copy_from_slice(&lie.to_le_bytes());
                }
            }
            p.map(wrong.clone());
            p.w.wait(2);
            p.w.send(p.push_ix(line.feed, MAP), &[]).unwrap();
            holds(&p, line.feed, &find(&listed(&wrong), "GOLD"));
            let (price, width, _) = p.read(line.feed);
            assert!(price.abs_diff(honest) * 1000 < honest, "{price} for {honest}");
            assert!(width > honest / 2);
            p.update(&line).expect_err("a price this wide");
            assert_eq!(p.mark(&line), honest);
        }
    }
}

/// Two oracles that go on speaking do not make a price fresh. Three do.
#[test]
fn silence() {
    let mut p = Phoenix::new();
    let map = map_at(FIRST);
    let gold = find(&listed(&map), "GOLD");
    let terms = p.w.terms();
    let line = p.line(&gold, &terms, 500);
    set_slot(&mut p.w.svm, FIRST + 3);
    p.update(&line).unwrap();
    let later = FIRST + 500;
    set_slot(&mut p.w.svm, later);
    let speak = |map: &mut Vec<u8>, i: usize| {
        let at = oracle_at(&gold, i);
        map[at..at + 8].copy_from_slice(&later.to_le_bytes());
    };
    let mut two = map.clone();
    speak(&mut two, 0);
    speak(&mut two, 1);
    p.map(two.clone());
    p.w.send(p.push_ix(line.feed, MAP), &[]).unwrap();
    assert!(p.read(line.feed).2 <= FIRST);
    p.update(&line).expect_err("two of five");
    speak(&mut two, 2);
    p.map(two);
    p.update(&line).unwrap();
    assert_eq!(p.read(line.feed).2, later);
}

#[test]
fn an_older_map_changes_nothing() {
    let mut p = Phoenix::new();
    let gold = find(&listed(&map_at(FIRST)), "GOLD");
    let feed = p.new_feed(&gold);
    p.at(SECOND);
    p.w.send(p.push_ix(feed, MAP), &[]).unwrap();
    let was = p.w.data(feed);
    p.map(map_at(FIRST));
    p.w.refused(p.push_ix(feed, MAP), &[], "older");
    assert_eq!(p.w.data(feed), was);
}

#[test]
fn refusals() {
    let mut p = Phoenix::new();
    let map = map_at(FIRST);
    let all = listed(&map);
    let (gold, btc) = (find(&all, "GOLD"), find(&all, "BTC"));
    let new = |p: &mut Phoenix| create_prog_acc_kp(&mut p.w.svm, &p.feed, FEED_SIZE);

    // Init: a market that is not at that place, a place that holds none, no signature
    let key = new(&mut p);
    let mut wrong = gold.clone();
    wrong.market = btc.market;
    p.w.refused(p.init_ix(key.pubkey(), MAP, &wrong), &[&key], "another market's address");
    for place in [99, 200, 1023, 1024, u64::MAX, u64::MAX / 1584 + 1] {
        wrong = gold.clone();
        wrong.place = place;
        p.w.refused(p.init_ix(key.pubkey(), MAP, &wrong), &[&key], "a place without this market");
    }
    let mut unsigned = p.init_ix(key.pubkey(), MAP, &gold);
    unsigned.accounts[0].is_signer = false;
    p.w.refused(unsigned, &[], "nobody signs");
    p.w.refused(p.push_ix(key.pubkey(), MAP), &[], "a feed before its Init");
    let init = p.init_ix(key.pubkey(), MAP, &gold);
    p.w.wrong_lengths_any(key.pubkey(), &init, &[&key]);
    p.w.send(init, &[&key]).unwrap();
    assert_eq!(&p.w.data(key.pubkey())[..32], &[0u8; 32], "no feed before its first price");
    p.w.refused(p.init_ix(key.pubkey(), MAP, &btc), &[&key], "a second Init");
    let feed = key.pubkey();
    p.w.send(p.push_ix(feed, MAP), &[]).unwrap();
    p.w.refused(p.init_ix(feed, MAP, &btc), &[&key], "a second Init after a price");

    // Push: a map of somebody else, a second map of Phoenix's, another account of Phoenix's
    let was = p.w.data(feed);
    let other = Address::new_unique();
    p.put(other, PHOENIX, map.clone());
    p.w.refused(p.push_ix(feed, other), &[], "another map");
    p.put(MAP, Address::new_unique(), map.clone());
    p.w.refused(p.push_ix(feed, MAP), &[], "not Phoenix's");
    for at in [0, 7] {
        let mut bad = map.clone();
        bad[at] ^= 1;
        p.map(bad);
        p.w.refused(p.push_ix(feed, MAP), &[], "not a map");
    }
    p.map(map[..map.len() - 1].to_vec());
    p.w.refused(p.push_ix(feed, MAP), &[], "a short map");
    // the market left its place, or another took it
    let at = 48 + 1584 * gold.place as usize;
    for (byte, to) in [(1466, 1), (1583, 1), (920, map[at + 920] ^ 1)] {
        let mut bad = map.clone();
        bad[at + byte] = to;
        p.map(bad);
        p.w.refused(p.push_ix(feed, MAP), &[], "the market is gone");
    }
    // a feed that is not the program's, the same account twice, wrong data
    p.map(map);
    let mut twice = p.push_ix(feed, MAP);
    twice.accounts[1].pubkey = feed;
    p.w.refused(twice, &[], "one account twice");
    for data in [vec![], vec![2], vec![1, 0], vec![255]] {
        let mut ix = p.push_ix(feed, MAP);
        ix.data = data;
        p.w.refused(ix, &[], "wrong data");
    }
    let mut read = p.push_ix(feed, MAP);
    read.accounts[0].is_writable = false;
    p.w.refused(read, &[], "a feed that cannot be written");
    let stranger = Address::new_unique();
    p.put(stranger, Address::new_unique(), was.clone());
    p.w.refused(p.push_ix(stranger, MAP), &[], "a feed of another program");
    assert_eq!(p.w.data(feed), was);
}

/// A price that Phoenix gives in hundredths of a millionth, one with an odd tick, and ticks that no price fits.
#[test]
fn odd_ticks() {
    let mut p = Phoenix::new();
    let map = map_at(FIRST);
    let all = listed(&map);
    for name in ["PUMP", "kBONK", "BTC"] {
        let l = find(&all, name);
        let feed = p.new_feed(&l);
        for (tick, decimals) in [(1u64, 0i8), (10, -2), (7, -2), (123, 3), (1, 6), (3, -6)] {
            let mut odd = map.clone();
            let at = 48 + 1584 * l.place as usize;
            odd[at + 952..at + 960].copy_from_slice(&tick.to_le_bytes());
            odd[at + 962] = decimals as u8;
            p.map(odd.clone());
            let mut now = find(&listed(&odd), name);
            now.units = l.units;
            let e6 = now.expected().0 as f64 * now.tick * now.units as f64;
            if (1.0..=1e12).contains(&e6) {
                p.w.send(p.push_ix(feed, MAP), &[]).unwrap();
                holds(&p, feed, &now);
            } else {
                p.w.refused(p.push_ix(feed, MAP), &[], "no such price");
            }
        }
        for (tick, decimals) in [(0u64, 0i8), (u64::MAX, 0), (u64::MAX, -2), (100, 7), (100, 127), (100, -7), (100, -128)] {
            let mut bad = map.clone();
            let at = 48 + 1584 * l.place as usize;
            bad[at + 952..at + 960].copy_from_slice(&tick.to_le_bytes());
            bad[at + 962] = decimals as u8;
            p.map(bad);
            p.w.refused(p.push_ix(feed, MAP), &[], "no such tick");
        }
    }
}

/// Any words at all: the compiled program and the second reading agree, for prices and slots that differ, repeat and
/// are extreme.
#[test]
fn random_words() {
    let mut p = Phoenix::new();
    let map = map_at(FIRST);
    let gold = find(&listed(&map), "GOLD");
    let mut seed = 0x9E3779B97F4A7C15u64;
    let mut next = move || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    let (mut took, mut no) = (0, 0);
    for _ in 0..3000 {
        let key = create_prog_acc_kp(&mut p.w.svm, &p.feed, FEED_SIZE);
        let feed = key.pubkey();
        let mut any = map.clone();
        let spread = [1, 3, 50, 5000][(next() % 4) as usize];
        let base = [36_002, 1, 90_000_000][(next() % 3) as usize];
        let ages = [1, 3, 20][(next() % 3) as usize];
        for i in 0..5 {
            let at = oracle_at(&gold, i);
            any[at..at + 8].copy_from_slice(&(if next() % 9 == 0 { 0 } else { FIRST - next() % ages }).to_le_bytes());
            let price = if next() % 40 == 0 { next() } else { base + next() % spread };
            any[at + 8..at + 16].copy_from_slice(&price.to_le_bytes());
        }
        p.map(any.clone());
        p.w.send(p.init_ix(feed, MAP, &gold), &[&key]).unwrap();
        let l = find(&listed(&any), "GOLD");
        let (ticks, width, since) = l.expected();
        let price = ticks as u128 * l.tick as u128;
        if since == 0 || price == 0 || price > 1_000_000_000_000 {
            p.w.refused(p.push_ix(feed, MAP), &[], "no price");
            no += 1;
            continue;
        }
        p.w.send(p.push_ix(feed, MAP), &[]).unwrap();
        let (got, conf, slot) = p.read(feed);
        assert_eq!((got as u128, slot), (price, since));
        let wide = width as u128 * l.tick as u128;
        assert_eq!(conf as u128, if wide <= 1_000_000_000_000 { wide + 2 } else { u64::MAX as u128 });
        took += 1;
    }
    println!("{took} prices, {no} refused");
    assert!(took > 1500 && no > 100);
}
