//! Phoenix's `PerpAssetMap`, read a second time in Rust, and the instructions of the feed and of Percolator's adapter.
use super::*;
use crate::new_market::{market_without_price, Terms};
use crate::world::*;

pub(crate) const PHOENIX: Address = Address::from_str_const("EtrnLzgbS7nMMy5fbD42kXiUzGg8XQzJ972Xtk1cjWih");
pub(crate) const MAP: Address = Address::from_str_const("2nHGAaEw3D5dd4hVueaUNoygkQFmoeKqRQWnSPqSMFUC");
/// Mainnet slots of the two copies of the map.
pub(crate) const FIRST: u64 = 486_931_483;
pub(crate) const SECOND: u64 = 486_933_041;
const HEADER: usize = 48;
const STRIDE: usize = 1584;
pub(crate) const FEED_SIZE: usize = 112;

/// The account at that slot. The file leaves out the zeros at its end.
pub(crate) fn map_at(slot: u64) -> Vec<u8> {
    let mut data = fixture(&format!("perp_asset_map_{slot}.bin"));
    data.resize(1_622_064, 0);
    data
}

fn u64_at(data: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(data[at..at + 8].try_into().unwrap())
}

/// One market of Phoenix, as this file reads it.
#[derive(Clone, Debug)]
pub(crate) struct Listed {
    pub symbol: String,
    pub place: u64,
    pub market: Address,
    pub mark: u64,
    /// What each oracle last said: the slot, and the price in ticks.
    pub said: [(u64, u64); 5],
    /// Millionths of a dollar in one tick.
    pub tick: f64,
    /// What the feed prices: one unit of the asset, or 1,000 of them if one costs less than a cent. Percolator's
    /// adapter takes no price below a cent.
    pub units: u64,
}

impl Listed {
    /// Written apart from the Lean code, with a sort: the middle price, its slot and its width in ticks.
    pub fn expected(&self) -> (u64, u64, u64) {
        let mut slots: Vec<u64> = self.said.iter().map(|s| s.0).collect();
        slots.sort();
        let since = slots[2];
        let mut prices: Vec<u64> = self.said.iter().filter(|s| s.0 >= since).map(|s| s.1).collect();
        prices.sort();
        let middle = prices[(prices.len() - 1) / 2];
        let width = prices.iter().chain([&self.mark]).map(|p| p.abs_diff(middle)).max().unwrap();
        (middle, width, since)
    }
}

pub(crate) fn listed(map: &[u8]) -> Vec<Listed> {
    let used = u32::from_le_bytes(map[32..36].try_into().unwrap()) as usize;
    let mut out = vec![];
    for place in 0..used {
        let at = HEADER + place * STRIDE;
        if map[at + 1583] != 0 || map[at + 1466] != 0 {
            continue;
        }
        let name = map[at..at + 16].iter().copied().take_while(|b| *b != 0).collect();
        let (mark, tick) = (u64_at(map, at + 40), u64_at(map, at + 952) as f64 * 10f64.powi(map[at + 962] as i8 as i32));
        out.push(Listed {
            symbol: String::from_utf8(name).unwrap(),
            place: place as u64,
            market: Address::new_from_array(map[at + 920..at + 952].try_into().unwrap()),
            mark,
            said: std::array::from_fn(|i| (u64_at(map, at + 48 + 16 * i), u64_at(map, at + 56 + 16 * i))),
            tick,
            units: if (mark as f64) * tick < 10_000.0 { 1_000 } else { 1 },
        });
    }
    out
}

/// Where the words of one oracle lie in the map.
pub(crate) fn oracle_at(l: &Listed, i: usize) -> usize {
    HEADER + l.place as usize * STRIDE + 48 + 16 * i
}

/// A feed of ours with Percolator's adapter behind it, and the market that takes its price.
#[derive(Clone)]
pub(crate) struct Line {
    pub feed: Address,
    pub adapter: Address,
    pub market: Address,
}

pub(crate) struct Phoenix {
    pub w: World,
    pub feed: Address,
    pub adapter: Address,
}

impl Phoenix {
    /// Mainnet as it was: Core, the adapter, the map and the slot. The feed's program is the only new thing.
    pub fn new() -> Phoenix {
        let mut w = World::new();
        let (feed, adapter) = (Address::new_unique(), Address::new_unique());
        let program = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../build/phoenix_feed.so");
        w.svm.add_program(feed, &std::fs::read(program).expect("run scripts/build.sh first")).unwrap();
        w.svm.add_program(adapter, &fixture("oracle_adapter_9Lcm7g1d.so")).unwrap();
        let mut p = Phoenix { w, feed, adapter };
        p.at(FIRST);
        p
    }

    /// The map as it was at `slot`, and the clock two slots later.
    pub fn at(&mut self, slot: u64) {
        self.map(map_at(slot));
        set_slot(&mut self.w.svm, slot + 2);
    }

    pub fn map(&mut self, data: Vec<u8>) {
        self.put(MAP, PHOENIX, data);
    }

    pub fn put(&mut self, key: Address, owner: Address, data: Vec<u8>) {
        let account = Account { lamports: 11_290_456_351, data, owner, executable: false, rent_epoch: 0 };
        self.w.svm.set_account(key, account).unwrap();
    }

    pub fn init_ix(&self, feed: Address, map: Address, l: &Listed) -> Instruction {
        let mut data = vec![0u8; 8];
        data.extend(l.place.to_le_bytes());
        data.extend(l.market.as_ref());
        data.extend(l.units.to_le_bytes());
        let accounts = vec![AccountMeta::new(feed, true), AccountMeta::new_readonly(map, false)];
        Instruction { program_id: self.feed, accounts, data }
    }

    pub fn push_ix(&self, feed: Address, map: Address) -> Instruction {
        let accounts = vec![AccountMeta::new(feed, false), AccountMeta::new_readonly(map, false)];
        Instruction { program_id: self.feed, accounts, data: vec![1] }
    }

    pub fn new_feed(&mut self, l: &Listed) -> Address {
        let key = create_prog_acc_kp(&mut self.w.svm, &self.feed, FEED_SIZE);
        self.w.send(self.init_ix(key.pubkey(), MAP, l), &[&key]).unwrap();
        key.pubkey()
    }

    /// Percolator's adapter, Op 2 `Record` and Op 1 `Crank`.
    pub fn crank_ixs(&self, line: &Line) -> [Instruction; 2] {
        let authority = self.authority(line.adapter);
        [
            Instruction {
                program_id: self.adapter,
                accounts: vec![AccountMeta::new(line.adapter, false), AccountMeta::new_readonly(line.feed, false)],
                data: vec![2, 0],
            },
            Instruction {
                program_id: self.adapter,
                accounts: vec![
                    AccountMeta::new_readonly(line.adapter, false),
                    AccountMeta::new(line.market, false),
                    AccountMeta::new_readonly(authority, false),
                    AccountMeta::new_readonly(self.w.core, false),
                ],
                data: vec![1],
            },
        ]
    }

    fn authority(&self, adapter: Address) -> Address {
        Address::find_program_address(&[b"orac", adapter.as_ref()], &self.adapter).0
    }

    /// A feed, a new Percolator market whose oracle is an adapter, and that adapter, which takes only this feed.
    pub fn line(&mut self, l: &Listed, terms: &Terms, max_conf_bps: u64) -> Line {
        let feed = self.new_feed(l);
        let adapter = create_prog_acc_kp(&mut self.w.svm, &self.adapter, 464);
        let authority = self.authority(adapter.pubkey());
        let (core, dex, mint) = (self.w.core, self.w.dex, self.w.mint);
        let market = market_without_price(&mut self.w.svm, &self.w.payer, core, dex, mint, authority, terms);
        self.w.markets.push(market);
        let mut data = vec![0u8, 0, 0, 0];
        data.extend(100u64.to_le_bytes()); // the oldest price, in slots
        data.extend(max_conf_bps.to_le_bytes());
        data.extend([0u8; 32 + 32 + 17]);
        let accounts = vec![
            AccountMeta::new(adapter.pubkey(), true),
            AccountMeta::new_readonly(authority, false),
            AccountMeta::new_readonly(core, false),
            AccountMeta::new_readonly(market, false),
            AccountMeta::new_readonly(feed, false),
        ];
        self.w.send(Instruction { program_id: self.adapter, accounts, data }, &[&adapter]).unwrap();
        Line { feed, adapter: adapter.pubkey(), market }
    }

    /// Phoenix's price goes into the market, all in one transaction that only its payer signs.
    pub fn update(&mut self, line: &Line) -> Sent {
        let [record, crank] = self.crank_ixs(line);
        self.w.send_all(&[self.push_ix(line.feed, MAP), record, crank], &[])
    }

    /// The price, the width and the slot in a feed.
    pub fn read(&self, feed: Address) -> (u64, u64, u64) {
        let data = self.w.data(feed);
        (u64_at(&data, 8), u64_at(&data, 16), u64_at(&data, 24))
    }

    pub fn mark(&self, line: &Line) -> u64 {
        self.w.of_market(line.market, "markPrice")
    }
}
