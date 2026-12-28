/-!
# The rules of the feed

Everything the program decides about a price is in this file, as plain functions on 64-bit words. `Program.lean` loads
the words, calls `see`, and writes what it answers. The theorems in `Proofs.lean` are about these functions.

Phoenix keeps, for each market, what five oracles last said (a price and the slot of it) and its own mark price. The
feed takes the middle one of the oracles' prices. Phoenix's mark, which its order book moves, only widens the
confidence.
-/
set_option autoImplicit false

namespace PhoenixFeed

/-- Percolator's largest price, in millionths of a dollar. -/
def MAX_PRICE : UInt64 := 1000000000000
def U64_MAX : UInt64 := 0xFFFFFFFFFFFFFFFF

/-- Five words, one for each oracle. -/
structure Five where
  a : UInt64
  b : UInt64
  c : UInt64
  d : UInt64
  e : UInt64

@[inline] def one (b : Bool) : UInt64 := if b then 1 else 0
@[inline] def least (x y : UInt64) : UInt64 := if x ≤ y then x else y
@[inline] def most (x y : UInt64) : UInt64 := if x ≤ y then y else x
@[inline] def apart (x y : UInt64) : UInt64 := if x ≤ y then y - x else x - y

/-- How many of the five are `x` or more. -/
@[inline] def atLeast (s : Five) (x : UInt64) : UInt64 :=
  one (x ≤ s.a) + one (x ≤ s.b) + one (x ≤ s.c) + one (x ≤ s.d) + one (x ≤ s.e)

/-- `x` if three oracles spoke at slot `x` or later, else 0. -/
@[inline] def majority (s : Five) (x : UInt64) : UInt64 := if 3 ≤ atLeast s x then x else 0

/-- The latest slot since which three oracles have spoken. -/
@[inline] def since (s : Five) : UInt64 :=
  most (majority s s.a) (most (majority s s.b) (most (majority s s.c) (most (majority s s.d) (majority s s.e))))

/-- How many of the oracles that spoke since `t` say `x` or less. -/
@[inline] def below (s p : Five) (t x : UInt64) : UInt64 :=
  one (t ≤ s.a && p.a ≤ x) + one (t ≤ s.b && p.b ≤ x) + one (t ≤ s.c && p.c ≤ x) + one (t ≤ s.d && p.d ≤ x) +
    one (t ≤ s.e && p.e ≤ x)

/-- `x`, the price of an oracle that spoke at `at_`, if it may be the middle one, else the largest word. -/
@[inline] def candidate (s p : Five) (t n at_ x : UInt64) : UInt64 :=
  if t ≤ at_ && n ≤ 2 * below s p t x then x else U64_MAX

/-- The middle price of the oracles that spoke since `t`; the lower one of the two middle prices of four. -/
@[inline] def middle (s p : Five) (t : UInt64) : UInt64 :=
  let n := atLeast s t
  least (candidate s p t n s.a p.a) (least (candidate s p t n s.b p.b) (least (candidate s p t n s.c p.c)
    (least (candidate s p t n s.d p.d) (candidate s p t n s.e p.e))))

/-- How far the price of an oracle that spoke at `at_` is from `m`; 0 if it has not spoken since `t`. -/
@[inline] def off (t m at_ x : UInt64) : UInt64 := if t ≤ at_ then apart m x else 0

/-- The largest distance from `m` to a price of an oracle that spoke since `t`, and to the mark. -/
@[inline] def width (s p : Five) (t m mark : UInt64) : UInt64 :=
  most (apart m mark) (most (off t m s.a p.a) (most (off t m s.b p.b) (most (off t m s.c p.c)
    (most (off t m s.d p.d) (off t m s.e p.e)))))

/-- The price in ticks, its width in ticks, and the slot since which three oracles have spoken. -/
structure Seen where
  price : UInt64
  width : UInt64
  slot  : UInt64

@[inline] def see (s p : Five) (mark : UInt64) : Seen :=
  let t := since s
  let m := middle s p t
  ⟨m, width s p t m mark, t⟩

/-! ### Ticks to millionths of a dollar -/

/-- Ten to the power of a small number, 0 for a larger one. -/
@[inline] def ten (n : UInt64) : UInt64 :=
  if n == 0 then 1 else if n == 1 then 10 else if n == 2 then 100 else if n == 3 then 1000
  else if n == 4 then 10000 else if n == 5 then 100000 else if n == 6 then 1000000 else 0

/-- One tick is `up / down` millionths of a dollar for `units` of the asset. Phoenix gives the tick's size and a signed
power of ten; `units` is 1, or 1,000 for an asset that costs less than a cent. -/
@[inline] def up (tick : UInt64) (decimals : UInt8) (units : UInt64) : UInt64 :=
  if tick ≤ 1000000 && units ≤ 1000 then
    (if decimals < 128 then tick * units * ten decimals.toUInt64 else tick * units)
  else 0
@[inline] def down (decimals : UInt8) : UInt64 := if decimals < 128 then 1 else ten (0 - decimals).toUInt64

/-- `ticks` can be scaled and the result is one of Percolator's prices. -/
@[inline] def fits (ticks up down : UInt64) : Bool :=
  up != 0 && down != 0 && ticks ≤ MAX_PRICE / up && down ≤ ticks * up

/-- Rounded down. -/
@[inline] def scale (ticks up down : UInt64) : UInt64 := ticks * up / down

/-- Rounded up, and one more for the rounding of the price. -/
@[inline] def scaleWidth (ticks up down : UInt64) : UInt64 :=
  if ticks ≤ MAX_PRICE / up then ticks * up / down + 2 else U64_MAX

end PhoenixFeed
