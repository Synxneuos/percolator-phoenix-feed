import LeanSVM.CPI
import PhoenixFeed.Rules

/-!
# The feed, as compiled

One account, the feed, holds a price in the form of Percolator's custom oracle feed. Nobody owns it: there is no key
and no setting to change. Two instructions, both with the accounts feed (writable) and Phoenix's `PerpAssetMap`:

* 0 `Init`  the feed signs. Data, 56 bytes: `[0 × 8]`, the place of the market in the map, the market's
  address, and how many units of the asset the price is for: 1 or 1,000.
* 1 `Push`  nobody signs. Data, 1 byte: `[1]`.

`Init` only writes down where to look. The account becomes a feed with its first `Push`.
-/
set_option autoImplicit false

namespace PhoenixFeed
open LeanSVM LeanSVM.AccountView

namespace E
  def badAccount  : UInt64 := 500
  def badRequest  : UInt64 := 501
  def notPhoenix  : UInt64 := 502
  def notAMap     : UInt64 := 503
  def otherMap    : UInt64 := 504
  def noMarket    : UInt64 := 505
  def otherMarket : UInt64 := 506
  def noQuorum    : UInt64 := 507
  def badPrice    : UInt64 := 508
  def older       : UInt64 := 509
  def badUnits    : UInt64 := 510
end E

/-! ### The feed: 112 bytes. The first 32 are Percolator's custom feed. -/
namespace At
  def price  : UInt64 := 8
  def width  : UInt64 := 16
  def slot   : UInt64 := 24
  def map    : UInt64 := 32
  def market : UInt64 := 64
  def place  : UInt64 := 96
  def units  : UInt64 := 104
end At
def feedSize : UInt64 := 112
/-- `FEED`. -/
def MAGIC_FEED : UInt32 := 0x44454546

/-! ### Phoenix's `PerpAssetMap`

A header of 48 bytes, then 1024 places of 1584 bytes. The offsets are from the start of a place; they are those of
Ellipsis-Labs/rise-public, `rust/accounts/src/perp_asset_map`. -/
namespace Map
  def size         : UInt64 := 1622064
  def discriminant : UInt64 := 0x266cef7cdf73368e
  def used         : UInt64 := 32
  def header       : UInt64 := 48
  def stride       : UInt64 := 1584
  def mark         : UInt64 := 40
  /-- Five times a slot and a price: what each oracle last said of the index. -/
  def oracles      : UInt64 := 48
  def market       : UInt64 := 920
  def tick         : UInt64 := 952
  def decimals     : UInt64 := 962
  def gone         : UInt64 := 1466
  def kind         : UInt64 := 1583
end Map

@[inline] def need (ok : Bool) (e : UInt64) : SolanaM Unit := SolanaM.require ok e

/-- The account belongs to Phoenix, `EtrnLzgbS7nMMy5fbD42kXiUzGg8XQzJ972Xtk1cjWih`. -/
@[noinline] def ofPhoenix (owner : Ptr) : SolanaM Unit := do
  need ((← loadU64 owner 0) == 0xeb438e56fbd670ce) E.notPhoenix
  need ((← loadU64 owner 8) == 0xe93b6c15904a96fc) E.notPhoenix
  need ((← loadU64 owner 16) == 0x69ab7c0617083b56) E.notPhoenix
  need ((← loadU64 owner 24) == 0x867eb3ddef83bc4e) E.notPhoenix

/-- The place of the feed's market in the map that the feed names. -/
@[noinline] def placeOf (feed map : AccountView) : SolanaM Ptr := do
  ofPhoenix (ownerPtr map)
  need ((← dataLen map) == Map.size) E.notAMap
  need ((← readDataU64 map 0) == Map.discriminant) E.notAMap
  need (← pubkeyEq (dataPtr feed + At.map) (keyPtr map)) E.otherMap
  let place ← readDataU64 feed At.place
  need (place < 1024) E.noMarket
  need (place < (← readDataU32 map Map.used).toUInt64) E.noMarket
  let p := dataPtr map + (Map.header + place * Map.stride)
  need ((← loadU8 p Map.kind) == 0) E.noMarket
  need ((← loadU8 p Map.gone) == 0) E.noMarket
  need (← pubkeyEq (dataPtr feed + At.market) (p + Map.market)) E.otherMarket
  return p

/-- An account of this program that is as long as a feed. -/
@[noinline] def ours (feed : AccountView) (pid : Ptr) : SolanaM Unit := do
  AccountView.requireWritable feed E.badAccount
  need (← pubkeyEq (ownerPtr feed) pid) E.badAccount
  need ((← dataLen feed) == feedSize) E.badAccount

@[noinline] def init (feed map : AccountView) (ix : ByteSlice) : SolanaM Unit := do
  need (ix.len == 56) E.badRequest
  AccountView.requireSigner feed
  need ((← readDataU64 feed 0) == 0) E.badAccount
  need ((← readDataU64 feed At.map) == 0) E.badAccount
  pubkeyCopy (dataPtr feed + At.map) (keyPtr map)
  writeDataU64 feed At.place (← loadU64 ix.ptr 8)
  pubkeyCopy (dataPtr feed + At.market) (ix.ptr + 16)
  let units ← loadU64 ix.ptr 48
  need (units == 1 || units == 1000) E.badUnits
  writeDataU64 feed At.units units
  let _ ← placeOf feed map
  return ()

/-- Five words, 16 bytes apart. -/
@[inline] def five (p : Ptr) (off : UInt64) : SolanaM Five := do
  let a ← loadU64 p off
  let b ← loadU64 p (off + 16)
  let c ← loadU64 p (off + 32)
  let d ← loadU64 p (off + 48)
  let e ← loadU64 p (off + 64)
  return ⟨a, b, c, d, e⟩

@[noinline] def sinceAt (p : Ptr) : SolanaM UInt64 := do
  return since (← five p Map.oracles)

@[noinline] def middleAt (p : Ptr) (t : UInt64) : SolanaM UInt64 := do
  let s ← five p Map.oracles
  let q ← five p (Map.oracles + 8)
  return middle s q t

@[noinline] def widthAt (p : Ptr) (t m : UInt64) : SolanaM UInt64 := do
  let mark ← loadU64 p Map.mark
  let s ← five p Map.oracles
  let q ← five p (Map.oracles + 8)
  return width s q t m mark

@[noinline] def push (feed map : AccountView) : SolanaM Unit := do
  let p ← placeOf feed map
  let slot ← sinceAt p
  need (slot != 0) E.noQuorum
  need ((← readDataU64 feed At.slot) ≤ slot) E.older
  let m ← middleAt p slot
  let w ← widthAt p slot m
  let decimals ← loadU8 p Map.decimals
  let u := up (← loadU64 p Map.tick) decimals (← readDataU64 feed At.units)
  let d := down decimals
  need (fits m u d) E.badPrice
  writeDataU32 feed 0 MAGIC_FEED
  writeDataU64 feed At.price (scale m u d)
  writeDataU64 feed At.width (scaleWidth w u d)
  writeDataU64 feed At.slot slot

def entrypoint (input : Ptr) : SolanaM Unit := do
  need ((← Input.numAccounts input) == 2) E.badRequest
  let (feed, map, ix, pid) ← Input.parseStrict2 input
  need (ix.len >= 1) E.badRequest
  ours feed pid
  let op ← loadU8 ix.ptr 0
  if op == 0 then return ← init feed map ix
  need (op == 1) E.badRequest
  need (ix.len == 1) E.badRequest
  push feed map

end PhoenixFeed
