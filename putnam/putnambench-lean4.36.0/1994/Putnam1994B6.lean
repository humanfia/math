import Mathlib

open Filter Topology

set_option maxRecDepth 10000

/--
For any integer $a$, set $n_a=101a-100 \cdot 2^a$. Show that for $0 \leq a,b,c,d \leq 99$, $n_a+n_b \equiv n_c+n_d \pmod{10100}$ implies $\{a,b\}=\{c,d\}$.
-/
theorem putnam_1994_b6
(n : ℕ → ℤ)
(hn : ∀ a : ℕ, n a = 101 * a - 100 * 2 ^ a)
: ∀ a b c d : Set.Icc 0 99, (n a + n b ≡ n c + n d [ZMOD 10100]) → (({a, b} : Set (Set.Icc 0 99)) = {c, d}) := by
  intro a b c d h
  haveI : Fact (Nat.Prime 101) := ⟨by norm_num⟩
  have h2order : orderOf (2 : ZMod 101) = 100 := by
    let x : ZMod 101 := 2
    have proper_divisor :
        ∀ {e : ℕ}, 0 < e → e ∣ 100 → e < 100 → e ∣ 50 ∨ e ∣ 20 := by
      intro e hepos hedvd helt
      interval_cases e <;> omega
    have hx100 : x ^ 100 = 1 := by
      have h' : ((2 ^ 100 : ℕ) : ZMod 101) = ((1 : ℕ) : ZMod 101) := by
        rw [ZMod.natCast_eq_natCast_iff']
        norm_num
      rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h'
      exact h'
    have hx50 : x ^ 50 ≠ 1 := by
      intro h
      have h' : ((2 ^ 50 : ℕ) : ZMod 101) = ((1 : ℕ) : ZMod 101) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        exact h
      rw [ZMod.natCast_eq_natCast_iff'] at h'
      norm_num at h'
    have hx20 : x ^ 20 ≠ 1 := by
      intro h
      have h' : ((2 ^ 20 : ℕ) : ZMod 101) = ((1 : ℕ) : ZMod 101) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        exact h
      rw [ZMod.natCast_eq_natCast_iff'] at h'
      norm_num at h'
    have hx_dvd : orderOf x ∣ 100 := orderOf_dvd_of_pow_eq_one hx100
    have hx_le : orderOf x ≤ 100 := Nat.le_of_dvd (by norm_num) hx_dvd
    by_contra hx_ne
    have hx_lt : orderOf x < 100 := lt_of_le_of_ne hx_le hx_ne
    have hx_pos : 0 < orderOf x := by
      apply Nat.pos_of_ne_zero
      intro hx_zero
      have hz : (0 : ℕ) ∣ 100 := hx_zero ▸ hx_dvd
      norm_num at hz
    have hx_small : orderOf x ∣ 50 ∨ orderOf x ∣ 20 :=
      proper_divisor hx_pos hx_dvd hx_lt
    rcases hx_small with hx_small | hx_small
    · exact hx50 ((orderOf_dvd_iff_pow_eq_one).mp hx_small)
    · exact hx20 ((orderOf_dvd_iff_pow_eq_one).mp hx_small)
  have hsum_mod :
      ((((a : ℕ) + (b : ℕ) : ℕ) : ZMod 100) =
        (((c : ℕ) + (d : ℕ) : ℕ) : ZMod 100)) := by
    have h101 : (101 : ZMod 100) = 1 := by
      change (((101 : ℕ) : ZMod 100) = ((1 : ℕ) : ZMod 100))
      rw [ZMod.natCast_eq_natCast_iff']
    have h100 : (100 : ZMod 100) = 0 := CharP.cast_eq_zero (ZMod 100) 100
    have hmod : n a + n b ≡ n c + n d [ZMOD (100 : ℤ)] :=
      Int.ModEq.of_dvd (by norm_num : (100 : ℤ) ∣ 10100) h
    have hz : ((n a + n b : ℤ) : ZMod 100) = ((n c + n d : ℤ) : ZMod 100) :=
      (ZMod.intCast_eq_intCast_iff (n a + n b) (n c + n d) 100).2 hmod
    simpa [hn (a : ℕ), hn (b : ℕ), hn (c : ℕ), hn (d : ℕ), h101, h100,
      Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_pow,
      Nat.cast_add] using hz
  have hpow_sum :
      (2 : ZMod 101) ^ (a : ℕ) + (2 : ZMod 101) ^ (b : ℕ) =
        (2 : ZMod 101) ^ (c : ℕ) + (2 : ZMod 101) ^ (d : ℕ) := by
    have h101 : (101 : ZMod 101) = 0 := CharP.cast_eq_zero (ZMod 101) 101
    have h100 : (100 : ZMod 101) = -1 := by
      change (((100 : ℕ) : ZMod 101) = ((-1 : ℤ) : ZMod 101))
      rw [← Int.cast_natCast]
      rw [ZMod.intCast_eq_intCast_iff']
      norm_num
    have hmod : n a + n b ≡ n c + n d [ZMOD (101 : ℤ)] :=
      Int.ModEq.of_dvd (by norm_num : (101 : ℤ) ∣ 10100) h
    have hz : ((n a + n b : ℤ) : ZMod 101) = ((n c + n d : ℤ) : ZMod 101) :=
      (ZMod.intCast_eq_intCast_iff (n a + n b) (n c + n d) 101).2 hmod
    simpa [hn (a : ℕ), hn (b : ℕ), hn (c : ℕ), hn (d : ℕ), h101, h100,
      Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_pow,
      Nat.cast_add, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hz
  have hprod :
      (2 : ZMod 101) ^ (a : ℕ) * (2 : ZMod 101) ^ (b : ℕ) =
        (2 : ZMod 101) ^ (c : ℕ) * (2 : ZMod 101) ^ (d : ℕ) := by
    let x : ZMod 101 := 2
    have hmod :
        (((a : ℕ) + (b : ℕ)) % 100) = (((c : ℕ) + (d : ℕ)) % 100) :=
      (ZMod.natCast_eq_natCast_iff' ((a : ℕ) + (b : ℕ))
        ((c : ℕ) + (d : ℕ)) 100).1 hsum_mod
    have hpows : x ^ ((a : ℕ) + (b : ℕ)) = x ^ ((c : ℕ) + (d : ℕ)) := by
      calc
        x ^ ((a : ℕ) + (b : ℕ)) =
            x ^ (((a : ℕ) + (b : ℕ)) % orderOf x) :=
          (pow_mod_orderOf x ((a : ℕ) + (b : ℕ))).symm
        _ = x ^ (((c : ℕ) + (d : ℕ)) % orderOf x) := by
          rw [h2order, hmod]
        _ = x ^ ((c : ℕ) + (d : ℕ)) :=
          pow_mod_orderOf x ((c : ℕ) + (d : ℕ))
    simpa [x, pow_add] using hpows
  let α : ZMod 101 := (2 : ZMod 101) ^ (a : ℕ)
  let β : ZMod 101 := (2 : ZMod 101) ^ (b : ℕ)
  let γ : ZMod 101 := (2 : ZMod 101) ^ (c : ℕ)
  let δ : ZMod 101 := (2 : ZMod 101) ^ (d : ℕ)
  have hsum_field : α + β = γ + δ := by
    simpa [α, β, γ, δ] using hpow_sum
  have hprod_field : α * β = γ * δ := by
    simpa [α, β, γ, δ] using hprod
  have pow_inj :
      ∀ {u v : Set.Icc (0 : ℕ) 99},
        (2 : ZMod 101) ^ (u : ℕ) = (2 : ZMod 101) ^ (v : ℕ) → u = v := by
    intro u v huv
    apply Subtype.ext
    exact pow_injOn_Iio_orderOf
      (by rw [h2order]; exact Nat.lt_succ_of_le u.2.2)
      (by rw [h2order]; exact Nat.lt_succ_of_le v.2.2) huv
  have halpha : α = γ ∨ α = δ := by
    have hquad : (α - γ) * (α - δ) = 0 := by
      calc
        (α - γ) * (α - δ) = α * α - α * (γ + δ) + γ * δ := by ring
        _ = α * α - α * (α + β) + α * β := by rw [← hsum_field, ← hprod_field]
        _ = 0 := by ring
    rcases mul_eq_zero.mp hquad with hzero | hzero
    · left
      exact sub_eq_zero.mp hzero
    · right
      exact sub_eq_zero.mp hzero
  rcases halpha with hαγ | hαδ
  · have hβδ : β = δ := by
      have hcancel : α + β = α + δ := by
        simpa only [← hαγ] using hsum_field
      exact add_left_cancel hcancel
    have hac : a = c := by
      apply pow_inj
      change α = γ
      exact hαγ
    have hbd : b = d := by
      apply pow_inj
      change β = δ
      exact hβδ
    subst c
    subst d
    rfl
  · have hβγ : β = γ := by
      have hcancel : α + β = γ + α := by
        simpa only [← hαδ] using hsum_field
      rw [add_comm α β] at hcancel
      exact add_right_cancel hcancel
    have had : a = d := by
      apply pow_inj
      change α = δ
      exact hαδ
    have hbc : b = c := by
      apply pow_inj
      change β = γ
      exact hβγ
    subst d
    subst c
    rw [Set.pair_comm]
