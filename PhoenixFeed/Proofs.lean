import PhoenixFeed.Rules

/-!
# What the rules guarantee

For any five slots `s`, any five prices `p` and any mark, whatever they are:

1. `since_quorum`: at least three oracles have spoken since the slot that the feed publishes, and that slot is one of
   theirs. So the feed never calls a price newer than three oracles are.
2. `since_latest`: no later slot of an oracle has three.
3. `middle_heard`: the price is one that an oracle gave since that slot, not a number made up between them.
4. `middle_low`, `middle_high`: at least half of the oracles that count say that price or less, and at least half say
   that price or more. So a minority of them cannot carry the price past the others, to either side.
5. `width_oracles`, `width_mark`: every price that counts, and Phoenix's own mark, lies within the width.
6. `middle_ignores_mark`: the price does not depend on the mark, which Phoenix's order book moves.
7. `scale_exact`, `scale_covers`: the price in millionths is the ticks times the tick size, rounded down, and never
   above Percolator's largest price; a distance within the width in ticks is within the width in millionths.
8. `up_down`: `up / down` is the tick size that Phoenix gives, times its power of ten, times the units.
-/
set_option autoImplicit false

namespace PhoenixFeed

/-! ### Words as numbers -/

theorem one_nat (b : Bool) : (one b).toNat = if b then 1 else 0 := by cases b <;> rfl

theorem least_nat (x y : UInt64) : (least x y).toNat = min x.toNat y.toNat := by
  unfold least; split
  · rename_i h; have := UInt64.le_iff_toNat_le.mp h; omega
  · rename_i h; have : ¬ x.toNat ≤ y.toNat := fun k => h (UInt64.le_iff_toNat_le.mpr k); omega

theorem most_nat (x y : UInt64) : (most x y).toNat = max x.toNat y.toNat := by
  unfold most; split
  · rename_i h; have := UInt64.le_iff_toNat_le.mp h; omega
  · rename_i h; have : ¬ x.toNat ≤ y.toNat := fun k => h (UInt64.le_iff_toNat_le.mpr k); omega

theorem apart_nat (x y : UInt64) :
    (apart x y).toNat = (x.toNat - y.toNat) + (y.toNat - x.toNat) := by
  unfold apart; split
  · rename_i h; have := UInt64.le_iff_toNat_le.mp h; rw [UInt64.toNat_sub_of_le _ _ h]; omega
  · rename_i h
    have h' : ¬ x.toNat ≤ y.toNat := fun k => h (UInt64.le_iff_toNat_le.mpr k)
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]; omega

theorem sum_nat (a b c d e : Bool) :
    (one a + one b + one c + one d + one e).toNat =
      (one a).toNat + (one b).toNat + (one c).toNat + (one d).toNat + (one e).toNat := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl

/-! ### The five oracles as a list -/

/-- What an oracle said: when, and which price. -/
abbrev Said := UInt64 × UInt64

def said (s p : Five) : List Said := [(s.a, p.a), (s.b, p.b), (s.c, p.c), (s.d, p.d), (s.e, p.e)]

/-- The prices that count: of the oracles that spoke since `t`. -/
def heard (s p : Five) (t : UInt64) : List Nat := ((said s p).filter (fun q => t ≤ q.1)).map (·.2.toNat)

/-- The slots of the oracles. -/
def slots (s : Five) : List UInt64 := [s.a, s.b, s.c, s.d, s.e]

theorem atLeast_nat (s : Five) (x : UInt64) : (atLeast s x).toNat = (slots s).countP (fun y => x ≤ y) := by
  unfold atLeast slots
  rw [sum_nat]
  simp only [one_nat, List.countP_cons, List.countP_nil]
  omega

theorem heard_length (s p : Five) (t : UInt64) : (heard s p t).length = (atLeast s t).toNat := by
  rw [atLeast_nat]
  simp only [heard, said, slots, List.length_map, ← List.countP_eq_length_filter, List.countP_cons, List.countP_nil]

theorem below_nat (s p : Five) (t x : UInt64) :
    (below s p t x).toNat = (heard s p t).countP (fun y => y ≤ x.toNat) := by
  unfold below
  rw [sum_nat]
  simp only [one_nat, heard, said, List.countP_map, List.countP_filter, List.countP_cons, List.countP_nil,
    Function.comp, UInt64.le_iff_toNat_le, Bool.and_comm]
  omega

theorem below_le (s p : Five) (t x : UInt64) : (below s p t x).toNat ≤ 5 := by
  unfold below
  rw [sum_nat]
  simp only [one_nat]
  repeat' split
  all_goals omega

/-! ### The slot -/

theorem majority_cases (s : Five) (x : UInt64) :
    ((majority s x) = x ∧ 3 ≤ (atLeast s x).toNat) ∨ ((majority s x) = 0 ∧ ¬ 3 ≤ (atLeast s x).toNat) := by
  unfold majority; split
  · rename_i h; exact .inl ⟨rfl, UInt64.le_iff_toNat_le.mp h⟩
  · rename_i h; exact .inr ⟨rfl, fun k => h (UInt64.le_iff_toNat_le.mpr k)⟩

theorem most_or (x y : UInt64) : most x y = x ∨ most x y = y := by
  unfold most; split
  · exact .inr rfl
  · exact .inl rfl

/-- 1. -/
theorem since_quorum (s : Five) (h : since s ≠ 0) :
    3 ≤ (slots s).countP (fun y => since s ≤ y) ∧ since s ∈ slots s := by
  have key : ∀ x ∈ slots s, majority s x = since s → since s ≠ 0 →
      3 ≤ (slots s).countP (fun y => since s ≤ y) ∧ since s ∈ slots s := by
    intro x hx e ne
    rcases majority_cases s x with ⟨a, b⟩ | ⟨a, _⟩
    · have : since s = x := by rw [← e, a]
      rw [this, ← atLeast_nat]; exact ⟨b, hx⟩
    · exact absurd (by rw [← e, a]) ne
  have ha : s.a ∈ slots s := by simp [slots]
  have hb : s.b ∈ slots s := by simp [slots]
  have hc : s.c ∈ slots s := by simp [slots]
  have hd : s.d ∈ slots s := by simp [slots]
  have he : s.e ∈ slots s := by simp [slots]
  have e : since s = since s := rfl
  conv at e => rhs; unfold since
  rcases most_or (majority s s.a) (most (majority s s.b) (most (majority s s.c) (most (majority s s.d) (majority s s.e))))
    with r | r <;> rw [r] at e
  · exact key _ ha e.symm h
  rcases most_or (majority s s.b) (most (majority s s.c) (most (majority s s.d) (majority s s.e)))
    with r | r <;> rw [r] at e
  · exact key _ hb e.symm h
  rcases most_or (majority s s.c) (most (majority s s.d) (majority s s.e)) with r | r <;> rw [r] at e
  · exact key _ hc e.symm h
  rcases most_or (majority s s.d) (majority s s.e) with r | r <;> rw [r] at e
  · exact key _ hd e.symm h
  · exact key _ he e.symm h

/-- 2. -/
theorem since_latest (s : Five) (x : UInt64) (hx : x ∈ slots s)
    (q : 3 ≤ (slots s).countP (fun y => x ≤ y)) : x ≤ since s := by
  rw [← atLeast_nat] at q
  have m : majority s x = x := by
    rcases majority_cases s x with ⟨a, _⟩ | ⟨_, b⟩
    · exact a
    · exact absurd q b
  rw [UInt64.le_iff_toNat_le]
  unfold since
  simp only [most_nat]
  simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at hx
  have m' := congrArg UInt64.toNat m
  rcases hx with e | e | e | e | e <;> rw [e] at m' ⊢ <;> omega

/-! ### The price -/

/-- What every candidate may be: a price that counts, with at least half of them at or below it. -/
def May (L : List Nat) (m : Nat) : Prop := m ∈ L ∧ L.length ≤ 2 * L.countP (fun y => y ≤ m)

theorem candidate_cases (s p : Five) (t at_ x : UInt64) (mem : (at_, x) ∈ said s p) :
    (May (heard s p t) x.toNat ∧ candidate s p t (atLeast s t) at_ x = x) ∨
      ((t ≤ at_ → ¬ May (heard s p t) x.toNat) ∧ candidate s p t (atLeast s t) at_ x = U64_MAX) := by
  have two : (2 * below s p t x).toNat = 2 * (below s p t x).toNat := by
    have := below_le s p t x
    rw [UInt64.toNat_mul]
    show 2 * _ % 18446744073709551616 = _
    omega
  have half : (atLeast s t ≤ 2 * below s p t x) ↔
      (heard s p t).length ≤ 2 * (heard s p t).countP (fun y => y ≤ x.toNat) := by
    rw [UInt64.le_iff_toNat_le, two, below_nat, heard_length]
  unfold candidate
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    refine .inl ⟨⟨?_, half.mp h.2⟩, rfl⟩
    exact List.mem_map.mpr ⟨(at_, x), List.mem_filter.mpr ⟨mem, by simpa using h.1⟩, rfl⟩
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact .inr ⟨fun a b => h ⟨a, half.mpr b.2⟩, rfl⟩

/-- The middle price is the smallest one that may be it, or the largest word when there is none. -/
theorem middle_spec (s p : Five) (t : UInt64) :
    (May (heard s p t) (middle s p t).toNat ∨ middle s p t = U64_MAX) ∧
      ∀ m, May (heard s p t) m → (middle s p t).toNat ≤ m := by
  have ma : (s.a, p.a) ∈ said s p := by simp [said]
  have mb : (s.b, p.b) ∈ said s p := by simp [said]
  have mc : (s.c, p.c) ∈ said s p := by simp [said]
  have md : (s.d, p.d) ∈ said s p := by simp [said]
  have me : (s.e, p.e) ∈ said s p := by simp [said]
  have top : ∀ x : UInt64, x.toNat ≤ U64_MAX.toNat := fun x => by
    have := x.toNat_lt
    show x.toNat ≤ 18446744073709551615
    omega
  have or2 : ∀ x y : UInt64, (May (heard s p t) x.toNat ∨ x = U64_MAX) → (May (heard s p t) y.toNat ∨ y = U64_MAX) →
      (May (heard s p t) (least x y).toNat ∨ least x y = U64_MAX) := by
    intro x y a b; unfold least; split
    · exact a
    · exact b
  have good : ∀ at_ x, (at_, x) ∈ said s p →
      (May (heard s p t) (candidate s p t (atLeast s t) at_ x).toNat ∨ candidate s p t (atLeast s t) at_ x = U64_MAX) := by
    intro at_ x mem
    rcases candidate_cases s p t at_ x mem with ⟨a, b⟩ | ⟨_, b⟩
    · rw [b]; exact .inl a
    · exact .inr b
  constructor
  · unfold middle
    exact or2 _ _ (good _ _ ma) (or2 _ _ (good _ _ mb) (or2 _ _ (good _ _ mc) (or2 _ _ (good _ _ md) (good _ _ me))))
  · intro m hm
    obtain ⟨q, hq, e⟩ := List.mem_map.mp hm.1
    obtain ⟨mem, since⟩ := List.mem_filter.mp hq
    have since : t ≤ q.1 := by simpa using since
    have c : candidate s p t (atLeast s t) q.1 q.2 = q.2 := by
      rcases candidate_cases s p t q.1 q.2 mem with ⟨_, b⟩ | ⟨a, _⟩
      · exact b
      · exact absurd (by rw [e]; exact hm) (a since)
    rw [← e]
    unfold middle
    simp only [least_nat]
    simp only [said, List.mem_cons, List.not_mem_nil, or_false] at mem
    have c' := congrArg UInt64.toNat c
    rcases mem with r | r | r | r | r <;> rw [r] at c' ⊢ <;> simp only at c' ⊢ <;> omega

/-- The largest number of a list that is not empty. -/
theorem exists_max : ∀ (L : List Nat), L ≠ [] → ∃ x ∈ L, ∀ y ∈ L, y ≤ x
  | [], h => absurd rfl h
  | [x], _ => ⟨x, by simp, by simp⟩
  | x :: y :: L, _ => by
    obtain ⟨z, hz, all⟩ := exists_max (y :: L) (by simp)
    by_cases c : z ≤ x
    · refine ⟨x, by simp, fun w hw => ?_⟩
      rcases List.mem_cons.mp hw with e | hw
      · omega
      · have := all w hw; omega
    · refine ⟨z, List.mem_cons_of_mem _ hz, fun w hw => ?_⟩
      rcases List.mem_cons.mp hw with e | hw
      · omega
      · exact all w hw

theorem exists_may (L : List Nat) (h : L ≠ []) : ∃ m, May L m := by
  obtain ⟨x, hx, all⟩ := exists_max L h
  refine ⟨x, hx, ?_⟩
  rw [List.countP_eq_length.mpr (fun y hy => by simpa using all y hy)]
  omega

/-- At least half of a list is at or above the smallest number that has half of the list at or below it. -/
theorem half_above (L : List Nat) (m : Nat) (min : ∀ x, May L x → m ≤ x) :
    L.length ≤ 2 * L.countP (fun y => m ≤ y) := by
  have split : L.length = L.countP (fun y => decide (m ≤ y)) + (L.filter (fun y => !decide (m ≤ y))).length := by
    rw [← List.countP_eq_length_filter]
    have k := List.length_eq_countP_add_countP (fun y => decide (m ≤ y)) (l := L)
    have same : (fun y => !decide (m ≤ y)) = (fun a => decide (a < m)) := by
      funext y; by_cases c : m ≤ y <;> simp [c] <;> omega
    rw [same]
    simpa using k
  by_cases none : L.filter (fun y => !decide (m ≤ y)) = []
  · rw [none] at split; simp only [List.length_nil] at split; omega
  · obtain ⟨x, hx, all⟩ := exists_max _ none
    obtain ⟨mem, lt⟩ := List.mem_filter.mp hx
    have lt : ¬ m ≤ x := by simpa using lt
    have few : ¬ L.length ≤ 2 * L.countP (fun y => y ≤ x) := fun k => lt (min x ⟨mem, k⟩)
    have : (L.filter (fun y => !decide (m ≤ y))).length ≤ L.countP (fun y => y ≤ x) := by
      rw [← List.countP_eq_length_filter]
      refine List.countP_mono_left (fun y hy k => ?_)
      simpa using all y (List.mem_filter.mpr ⟨hy, k⟩)
    omega

/-- Three oracles count, so there is a middle price. -/
theorem middle_may (s p : Five) (h : since s ≠ 0) :
    May (heard s p (since s)) (middle s p (since s)).toNat := by
  have q := (since_quorum s h).1
  rw [← atLeast_nat, ← heard_length s p] at q
  obtain ⟨m, hm⟩ := exists_may (heard s p (since s)) (fun e => by rw [e] at q; simp at q)
  have spec := middle_spec s p (since s)
  rcases spec.1 with a | a
  · exact a
  · have le := spec.2 m hm
    obtain ⟨r, _, e⟩ := List.mem_map.mp hm.1
    have lt := r.2.toNat_lt
    rw [a] at le ⊢
    have : U64_MAX.toNat = 18446744073709551615 := rfl
    have eq : m = U64_MAX.toNat := by omega
    rw [← eq]; exact hm

/-- 3. -/
theorem middle_heard (s p : Five) (mark : UInt64) (h : (see s p mark).slot ≠ 0) :
    (see s p mark).price.toNat ∈ heard s p (see s p mark).slot := (middle_may s p h).1

/-- 4, from below. -/
theorem middle_low (s p : Five) (mark : UInt64) (h : (see s p mark).slot ≠ 0) :
    (heard s p (see s p mark).slot).length ≤
      2 * (heard s p (see s p mark).slot).countP (fun y => y ≤ (see s p mark).price.toNat) := (middle_may s p h).2

/-- 4, from above. -/
theorem middle_high (s p : Five) (mark : UInt64) :
    (heard s p (see s p mark).slot).length ≤
      2 * (heard s p (see s p mark).slot).countP (fun y => (see s p mark).price.toNat ≤ y) :=
  half_above _ _ (middle_spec s p (since s)).2

/-- 6. -/
theorem middle_ignores_mark (s p : Five) (mark mark' : UInt64) :
    (see s p mark).price = (see s p mark').price ∧ (see s p mark).slot = (see s p mark').slot := ⟨rfl, rfl⟩

/-! ### The width -/

theorem off_nat (t m at_ x : UInt64) (h : t ≤ at_) : (off t m at_ x).toNat = (apart m x).toNat := by
  unfold off; simp [h]

/-- 5, the mark. -/
theorem width_mark (s p : Five) (mark : UInt64) :
    (apart (see s p mark).price mark).toNat ≤ (see s p mark).width.toNat := by
  simp only [see, width, most_nat]; omega

/-- 5, the oracles that count. -/
theorem width_oracles (s p : Five) (mark : UInt64) (q : Said) (mem : q ∈ said s p)
    (h : (see s p mark).slot ≤ q.1) :
    (apart (see s p mark).price q.2).toNat ≤ (see s p mark).width.toNat := by
  have k := off_nat (see s p mark).slot (see s p mark).price q.1 q.2 h
  simp only [said, List.mem_cons, List.not_mem_nil, or_false] at mem
  rw [← k]
  rcases mem with r | r | r | r | r <;> rw [r] <;> simp only [see, width, most_nat] <;> omega

/-! ### Ticks to millionths -/

theorem fits_nat (ticks up down : UInt64) (h : fits ticks up down = true) :
    up.toNat ≠ 0 ∧ down.toNat ≠ 0 ∧ ticks.toNat * up.toNat ≤ 1000000000000 ∧
      down.toNat ≤ ticks.toNat * up.toNat ∧ (ticks * up).toNat = ticks.toNat * up.toNat := by
  unfold fits at h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := h
  have a' : up.toNat ≠ 0 := fun e => a (UInt64.toNat_inj.mp e)
  have b' : down.toNat ≠ 0 := fun e => b (UInt64.toNat_inj.mp e)
  have c' := UInt64.le_iff_toNat_le.mp c
  rw [UInt64.toNat_div] at c'
  have m : MAX_PRICE.toNat = 1000000000000 := rfl
  rw [m] at c'
  have p : ticks.toNat * up.toNat ≤ 1000000000000 := (Nat.le_div_iff_mul_le (by omega)).mp c'
  have e : (ticks * up).toNat = ticks.toNat * up.toNat := by
    rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (by omega)
  have d' := UInt64.le_iff_toNat_le.mp d
  rw [e] at d'
  exact ⟨a', b', p, d', e⟩

/-- 8. `d` is Phoenix's signed power of ten: 128 and more are the negative ones. -/
theorem up_down (tick units : UInt64) (d : UInt8) (hu : up tick d units ≠ 0) (hd : down d ≠ 0) :
    (up tick d units).toNat = tick.toNat * units.toNat * (if d.toNat < 128 then 10 ^ d.toNat else 1) ∧
      (down d).toNat = (if d.toNat < 128 then 1 else 10 ^ (256 - d.toNat)) := by
  have tens : ∀ n : UInt64, ten n ≠ 0 → (ten n).toNat = 10 ^ n.toNat ∧ n.toNat ≤ 6 := by
    intro n h
    unfold ten at h ⊢
    repeat' split
    all_goals first
      | (rename_i k; have k := eq_of_beq k; subst k; exact ⟨rfl, by decide⟩)
      | skip
    simp_all
  have lt : ∀ {x y : UInt8}, x < y ↔ x.toNat < y.toNat := UInt8.lt_iff_toNat_lt
  unfold up at hu ⊢
  unfold down at hd ⊢
  split at hu
  · rename_i b
    simp only [b, ite_true]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at b
    have b1 := UInt64.le_iff_toNat_le.mp b.1
    have b2 := UInt64.le_iff_toNat_le.mp b.2
    have t : tick.toNat ≤ 1000000 := b1
    have u : units.toNat ≤ 1000 := b2
    have tu : tick.toNat * units.toNat ≤ 1000000 * 1000 := Nat.mul_le_mul t u
    have e : (tick * units).toNat = tick.toNat * units.toNat := by
      rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (by omega)
    by_cases c : d < 128
    · have c' : d.toNat < 128 := lt.mp c
      simp only [c, ite_true, c'] at hu hd ⊢
      have ne : ten d.toUInt64 ≠ 0 := fun z => hu (by rw [z]; exact UInt64.mul_zero)
      obtain ⟨p, q⟩ := tens _ ne
      rw [UInt8.toNat_toUInt64] at p q
      have m : (10 : Nat) ^ d.toNat ≤ 10 ^ 6 := Nat.pow_le_pow_right (by omega) q
      refine ⟨?_, rfl⟩
      rw [UInt64.toNat_mul, e, p]
      refine Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul tu m) (by decide))
    · have c' : ¬ d.toNat < 128 := fun k => c (lt.mpr k)
      simp only [c, ite_false, c'] at hd ⊢
      refine ⟨by rw [e, Nat.mul_one], ?_⟩
      have dl := d.toNat_lt
      obtain ⟨p, _⟩ := tens _ hd
      rw [p, UInt8.toNat_toUInt64]
      have : (0 - d).toNat = 256 - d.toNat := by
        rw [UInt8.toNat_sub]
        show (256 - d.toNat + 0) % 256 = _
        exact Nat.mod_eq_of_lt (by omega)
      rw [this]
  · exact absurd rfl hu

/-- 7, the price: exact, rounded down, not 0, and not above Percolator's largest price. -/
theorem scale_exact (ticks up down : UInt64) (h : fits ticks up down = true) :
    (scale ticks up down).toNat = ticks.toNat * up.toNat / down.toNat ∧
      1 ≤ (scale ticks up down).toNat ∧ (scale ticks up down).toNat ≤ 1000000000000 := by
  obtain ⟨_, b, c, d, e⟩ := fits_nat ticks up down h
  have r : (scale ticks up down).toNat = ticks.toNat * up.toNat / down.toNat := by
    unfold scale; rw [UInt64.toNat_div, e]
  refine ⟨r, ?_, ?_⟩
  · rw [r]; exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  · rw [r]; exact Nat.le_trans (Nat.div_le_self _ _) c

/-- 7, the width: a price `x` no more than `w` ticks away is, in millionths, no more than the scaled width away. The
distances are multiplied by `down`, so nothing is rounded in this sentence. A width that is too large to scale is the
largest word, which no reader takes. -/
theorem scale_covers (ticks w up down x : UInt64) (h : fits ticks up down = true)
    (near : (apart ticks x).toNat ≤ w.toNat) :
    scaleWidth w up down = U64_MAX ∨
      (x.toNat * up.toNat ≤ ((scale ticks up down).toNat + (scaleWidth w up down).toNat) * down.toNat ∧
        (scale ticks up down).toNat * down.toNat ≤
          x.toNat * up.toNat + (scaleWidth w up down).toNat * down.toNat) := by
  obtain ⟨a, b, c, d, e⟩ := fits_nat ticks up down h
  have r := (scale_exact ticks up down h).1
  rw [apart_nat] at near
  have hi := Nat.lt_mul_div_succ (ticks.toNat * up.toNat) (b := down.toNat) (by omega)
  have lo := Nat.div_mul_le_self (ticks.toNat * up.toNat) down.toNat
  rw [Nat.mul_add, Nat.mul_comm down.toNat] at hi
  have dist1 : x.toNat * up.toNat ≤ ticks.toNat * up.toNat + w.toNat * up.toNat := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have dist2 : ticks.toNat * up.toNat ≤ x.toNat * up.toNat + w.toNat * up.toNat := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
  unfold scaleWidth; split
  · rename_i k
    right
    have k' := UInt64.le_iff_toNat_le.mp k
    rw [UInt64.toNat_div] at k'
    have m : MAX_PRICE.toNat = 1000000000000 := rfl
    rw [m] at k'
    have q : w.toNat * up.toNat ≤ 1000000000000 := (Nat.le_div_iff_mul_le (by omega)).mp k'
    have e' : (w * up).toNat = w.toNat * up.toNat := by
      rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (by omega)
    have two : (w * up / down + 2).toNat = w.toNat * up.toNat / down.toNat + 2 := by
      rw [UInt64.toNat_add, UInt64.toNat_div, e']
      have := Nat.div_le_self (w.toNat * up.toNat) down.toNat
      exact Nat.mod_eq_of_lt (by show _ + 2 < _; omega)
    have hw := Nat.lt_mul_div_succ (w.toNat * up.toNat) (b := down.toNat) (by omega)
    rw [Nat.mul_add, Nat.mul_comm down.toNat] at hw
    rw [two, r, Nat.add_mul, Nat.add_mul]
    omega
  · exact .inl rfl

end PhoenixFeed
