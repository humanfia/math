import Mathlib

open Filter Topology

private lemma putnam_1994_b6_order_two :
    orderOf (ZMod.unitOfCoprime 2 (by norm_num : Nat.Coprime 2 101) : (ZMod 101)ˣ) = 100 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 100)]
  constructor
  · native_decide
  · intro m hm hpos
    interval_cases m <;> native_decide

private lemma putnam_1994_b6_exp_eq_of_pow_eq {a b : ℕ} (ha : a < 100) (hb : b < 100)
    (h : (2 : ZMod 101) ^ a = (2 : ZMod 101) ^ b) : a = b := by
  let two : (ZMod 101)ˣ := ZMod.unitOfCoprime 2 (by norm_num : Nat.Coprime 2 101)
  have hunit : two ^ a = two ^ b := by
    ext
    simpa [two, ZMod.coe_unitOfCoprime] using h
  have hmod : a ≡ b [MOD 100] := by
    simpa [two, putnam_1994_b6_order_two] using
      (pow_eq_pow_iff_modEq (x := two) (m := b) (n := a)).1 hunit
  exact hmod.eq_of_lt_of_lt ha hb

private lemma putnam_1994_b6_pair_of_sum_prod {x y u v : ZMod 101}
    (hs : x + y = u + v) (hp : x * y = u * v) :
    (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  haveI : Fact (Nat.Prime 101) := ⟨by norm_num⟩
  have hxzero : (x - u) * (x - v) = 0 := by
    calc
      (x - u) * (x - v) = x * x - x * (u + v) + u * v := by ring
      _ = x * x - x * (x + y) + x * y := by rw [← hs, ← hp]
      _ = 0 := by ring
  rcases mul_eq_zero.mp hxzero with hxu | hxv
  · left
    have hxu : x = u := sub_eq_zero.mp hxu
    refine ⟨hxu, ?_⟩
    simpa [hxu] using hs
  · right
    have hxv : x = v := sub_eq_zero.mp hxv
    refine ⟨hxv, ?_⟩
    simpa [hxv, add_comm, add_left_comm, add_assoc] using hs

/--
For any integer $a$, set $n_a=101a-100 \cdot 2^a$. Show that for $0 \leq a,b,c,d \leq 99$, $n_a+n_b \equiv n_c+n_d \pmod{10100}$ implies $\{a,b\}=\{c,d\}$.
-/
theorem putnam_1994_b6
(n : ℕ → ℤ)
(hn : ∀ a : ℕ, n a = 101 * a - 100 * 2 ^ a)
: ∀ a b c d : Set.Icc 0 99, (n a + n b ≡ n c + n d [ZMOD 10100]) → (({a, b} : Set (Set.Icc 0 99)) = {c, d}) :=
by
  intro a b c d h
  have ha_lt : (a : ℕ) < 100 := Nat.lt_succ_of_le a.property.2
  have hb_lt : (b : ℕ) < 100 := Nat.lt_succ_of_le b.property.2
  have hc_lt : (c : ℕ) < 100 := Nat.lt_succ_of_le c.property.2
  have hd_lt : (d : ℕ) < 100 := Nat.lt_succ_of_le d.property.2
  have hsum : (2 : ZMod 101) ^ (a : ℕ) + (2 : ZMod 101) ^ (b : ℕ)
      = (2 : ZMod 101) ^ (c : ℕ) + (2 : ZMod 101) ^ (d : ℕ) := by
    have h101z : n a + n b ≡ n c + n d [ZMOD (101 : ℤ)] :=
      Int.ModEq.of_dvd (by norm_num : (101 : ℤ) ∣ 10100) h
    have h101 : ((n a + n b : ℤ) : ZMod 101) = ((n c + n d : ℤ) : ZMod 101) :=
      (ZMod.intCast_eq_intCast_iff _ _ 101).2 h101z
    have h101c : (101 : ZMod 101) = 0 := by native_decide
    have h100c : (100 : ZMod 101) = -1 := by native_decide
    rw [hn a, hn b, hn c, hn d] at h101
    push_cast at h101
    simpa [h101c, h100c] using h101
  have hsum_exp : (((a : ℕ) + (b : ℕ) : ℕ) : ZMod 100)
      = (((c : ℕ) + (d : ℕ) : ℕ) : ZMod 100) := by
    have h100z : n a + n b ≡ n c + n d [ZMOD (100 : ℤ)] :=
      Int.ModEq.of_dvd (by norm_num : (100 : ℤ) ∣ 10100) h
    have h100 : ((n a + n b : ℤ) : ZMod 100) = ((n c + n d : ℤ) : ZMod 100) :=
      (ZMod.intCast_eq_intCast_iff _ _ 100).2 h100z
    have h101c : (101 : ZMod 100) = 1 := by native_decide
    have h100c : (100 : ZMod 100) = 0 := by native_decide
    rw [hn a, hn b, hn c, hn d] at h100
    push_cast at h100
    simpa [h101c, h100c] using h100
  have hprod : (2 : ZMod 101) ^ (a : ℕ) * (2 : ZMod 101) ^ (b : ℕ)
      = (2 : ZMod 101) ^ (c : ℕ) * (2 : ZMod 101) ^ (d : ℕ) := by
    let two : (ZMod 101)ˣ := ZMod.unitOfCoprime 2 (by norm_num : Nat.Coprime 2 101)
    have hmod : ((a : ℕ) + (b : ℕ)) ≡ ((c : ℕ) + (d : ℕ)) [MOD 100] :=
      (ZMod.natCast_eq_natCast_iff _ _ 100).1 hsum_exp
    have hunit : two ^ ((a : ℕ) + (b : ℕ)) = two ^ ((c : ℕ) + (d : ℕ)) :=
      (pow_eq_pow_iff_modEq (x := two) (m := ((c : ℕ) + (d : ℕ)))
        (n := ((a : ℕ) + (b : ℕ)))).2
        (by simpa [two, putnam_1994_b6_order_two] using hmod)
    have hval := congrArg (fun u : (ZMod 101)ˣ => (u : ZMod 101)) hunit
    simpa [two, ZMod.coe_unitOfCoprime, pow_add] using hval
  rcases putnam_1994_b6_pair_of_sum_prod hsum hprod with hsame | hswap
  · have hac : (a : ℕ) = (c : ℕ) :=
      putnam_1994_b6_exp_eq_of_pow_eq ha_lt hc_lt hsame.1
    have hbd : (b : ℕ) = (d : ℕ) :=
      putnam_1994_b6_exp_eq_of_pow_eq hb_lt hd_lt hsame.2
    exact (Set.pair_eq_pair_iff).2 (Or.inl ⟨Subtype.ext hac, Subtype.ext hbd⟩)
  · have had : (a : ℕ) = (d : ℕ) :=
      putnam_1994_b6_exp_eq_of_pow_eq ha_lt hd_lt hswap.1
    have hbc : (b : ℕ) = (c : ℕ) :=
      putnam_1994_b6_exp_eq_of_pow_eq hb_lt hc_lt hswap.2
    exact (Set.pair_eq_pair_iff).2 (Or.inr ⟨Subtype.ext had, Subtype.ext hbc⟩)
