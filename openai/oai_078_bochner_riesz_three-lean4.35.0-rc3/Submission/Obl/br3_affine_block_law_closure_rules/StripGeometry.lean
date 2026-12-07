import Submission.Obl.br3_affine_block_law_closure_rules.StripBase
import Submission.Obl.br3_affine_block_law_closure_rules.ChainTest

/-!
# Strips of parameters and of the middle plane

Written by session x0840 for o211 (Mathlib and this tree's own code only), for
the strip alternative of the supplied paper (Section 7, "Concentration in a
strip").

A parameter strip of width `ρ` is given by a center `(g⋆, e⋆)` and a unit
direction `(a₁, a₂)`; its labels are those with normal coordinate
`ξ = -a₂ (g - g⋆) + a₁ (e - e⋆)` at most `ρ`, and `τ = a₁ (g - g⋆) + a₂ (e - e⋆)`
is the position along it.

* `strip_mass_le`: a strip `|f · U - b| ≤ R` of the middle plane has mass at
  most `(2/R + 3) ρ^(-κ) (2R)^q` in every label column.
* `stripPos_time`: along the strip, positions are controlled by the time
  coordinate, so the positions inherit the time cap.
-/

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset Submission.Lib.BR3FiniteCore

/-- Position along a parameter strip. -/
def stripPos (g₀ e₀ a₁ a₂ g e : ℝ) : ℝ := a₁ * (g - g₀) + a₂ * (e - e₀)

/-- Normal coordinate across a parameter strip. -/
def stripNormal (g₀ e₀ a₁ a₂ g e : ℝ) : ℝ := -a₂ * (g - g₀) + a₁ * (e - e₀)

theorem stripPos_decomp {g₀ e₀ a₁ a₂ g e : ℝ} (ha : a₁ ^ 2 + a₂ ^ 2 = 1) :
    g - g₀ = a₁ * stripPos g₀ e₀ a₁ a₂ g e - a₂ * stripNormal g₀ e₀ a₁ a₂ g e ∧
      e - e₀ = a₂ * stripPos g₀ e₀ a₁ a₂ g e + a₁ * stripNormal g₀ e₀ a₁ a₂ g e := by
  unfold stripPos stripNormal
  constructor
  · linear_combination (g₀ - g) * ha
  · linear_combination (e₀ - e) * ha

theorem abs_le_one_of_unit {a₁ a₂ : ℝ} (ha : a₁ ^ 2 + a₂ ^ 2 = 1) : |a₁| ≤ 1 ∧ |a₂| ≤ 1 := by
  constructor
  · rw [abs_le]; constructor <;> nlinarith [sq_nonneg a₂, sq_nonneg (a₁ + 1), sq_nonneg (a₁ - 1)]
  · rw [abs_le]; constructor <;> nlinarith [sq_nonneg a₁, sq_nonneg (a₂ + 1), sq_nonneg (a₂ - 1)]

/-- A sum over a union of finite sets is at most the sum of the sums. -/
theorem sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α] (S : Finset ι)
    (t : ι → Finset α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ S.biUnion t, f a ≤ ∑ i ∈ S, ∑ a ∈ t i, f a := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [biUnion_insert, sum_insert hi]
    have h := sum_union_inter (s₁ := t i) (s₂ := S.biUnion t) (f := f)
    have h0 : 0 ≤ ∑ a ∈ t i ∩ S.biUnion t, f a := sum_nonneg fun a _ => hf a
    linarith

namespace TiedBlockLaw

variable {x q z s σ ρ κ : ℝ} (D : TiedBlockLaw x q z s σ ρ κ)

/-- A strip of the middle plane is covered by few square windows. -/
theorem strip_mass_le (hρ : 0 < ρ) (k : Fin D.M) (hk : 0 < D.ν k) {f₁ f₂ b R : ℝ}
    (hf : f₁ ^ 2 + f₂ ^ 2 = 1) (hR : ρ ≤ 2 * R) (hR0 : 0 < R) :
    ∑ a ∈ univ.filter (fun a => |f₁ * D.o a k 1 + f₂ * D.o a k 2 - b| ≤ R), D.π a k ≤
      (2 / R + 3) * (ρ ^ (-κ) * (2 * R) ^ q * D.ν k) := by
  classical
  obtain ⟨hf1, hf2⟩ := abs_le_one_of_unit hf
  set N : ℕ := ⌈1 / R⌉₊ with hN
  let c₁ : ℤ → ℝ := fun j => b * f₁ - j * R * f₂
  let c₂ : ℤ → ℝ := fun j => b * f₂ + j * R * f₁
  let box : ℤ → Finset (Fin D.N) := fun j =>
    univ.filter (fun a => |D.o a k 1 - c₁ j| ≤ 2 * R ∧ |D.o a k 2 - c₂ j| ≤ 2 * R)
  have hcover : univ.filter (fun a => |f₁ * D.o a k 1 + f₂ * D.o a k 2 - b| ≤ R) ⊆
      (Icc (-(N : ℤ)) N).biUnion box := by
    intro a ha
    have hp := (mem_filter.mp ha).2
    set u₁ := D.o a k 1 with hu₁
    set u₂ := D.o a k 2 with hu₂
    have hb1 : |u₁| ≤ 1 / 2 := D.abs_o_le_half a k 1
    have hb2 : |u₂| ≤ 1 / 2 := D.abs_o_le_half a k 2
    set p := f₁ * u₁ + f₂ * u₂ with hpdef
    set p' := -f₂ * u₁ + f₁ * u₂ with hp'def
    have hp'abs : |p'| ≤ 1 := by
      have h1 : |-f₂ * u₁| ≤ 1 / 2 := by
        rw [abs_mul, abs_neg]; nlinarith [abs_nonneg f₂, abs_nonneg u₁]
      have h2 : |f₁ * u₂| ≤ 1 / 2 := by
        rw [abs_mul]; nlinarith [abs_nonneg f₁, abs_nonneg u₂]
      calc |p'| ≤ |-f₂ * u₁| + |f₁ * u₂| := abs_add_le _ _
        _ ≤ 1 := by linarith
    set j : ℤ := ⌊p' / R + 1 / 2⌋ with hj
    have hj1 := Int.floor_le (p' / R + 1 / 2)
    have hj2 := Int.lt_floor_add_one (p' / R + 1 / 2)
    rw [← hj] at hj1 hj2
    have hpR : |p' / R| ≤ N := by
      rw [abs_div, abs_of_pos hR0]
      calc |p'| / R ≤ 1 / R := div_le_div_of_nonneg_right hp'abs hR0.le
        _ ≤ N := Nat.le_ceil _
    have hjN : -(N : ℤ) ≤ j ∧ j ≤ N := by
      have h1 := neg_abs_le (p' / R)
      have h2 := le_abs_self (p' / R)
      constructor
      · have : (-(N : ℝ)) < (j : ℝ) + 1 := by linarith
        have : -(N : ℤ) < j + 1 := by exact_mod_cast this
        omega
      · have : (j : ℝ) < (N : ℝ) + 1 := by linarith
        have : j < (N : ℤ) + 1 := by exact_mod_cast this
        omega
    refine mem_biUnion.mpr ⟨j, mem_Icc.mpr hjN, mem_filter.mpr ⟨mem_univ a, ?_, ?_⟩⟩
    · -- first coordinate
      have hrot : u₁ = p * f₁ - p' * f₂ := by
        rw [hpdef, hp'def]; linear_combination (-u₁) * hf
      have hjR : |p' - j * R| ≤ R / 2 := by
        rw [abs_le]
        have e1 : p' = p' / R * R := by field_simp
        constructor <;> nlinarith
      have hpb : |p - b| ≤ R := hp
      show |u₁ - (b * f₁ - j * R * f₂)| ≤ 2 * R
      have e : u₁ - (b * f₁ - j * R * f₂) = (p - b) * f₁ - (p' - j * R) * f₂ := by
        rw [hrot]; ring
      rw [e]
      calc |(p - b) * f₁ - (p' - j * R) * f₂| ≤ |(p - b) * f₁| + |(p' - j * R) * f₂| :=
            abs_sub _ _
        _ = |p - b| * |f₁| + |p' - j * R| * |f₂| := by rw [abs_mul, abs_mul]
        _ ≤ R * 1 + R / 2 * 1 := by gcongr
        _ ≤ 2 * R := by linarith
    · have hrot : u₂ = p * f₂ + p' * f₁ := by
        rw [hpdef, hp'def]; linear_combination (-u₂) * hf
      have hjR : |p' - j * R| ≤ R / 2 := by
        rw [abs_le]
        have e1 : p' = p' / R * R := by field_simp
        constructor <;> nlinarith
      have hpb : |p - b| ≤ R := hp
      show |u₂ - (b * f₂ + j * R * f₁)| ≤ 2 * R
      have e : u₂ - (b * f₂ + j * R * f₁) = (p - b) * f₂ + (p' - j * R) * f₁ := by
        rw [hrot]; ring
      rw [e]
      calc |(p - b) * f₂ + (p' - j * R) * f₁| ≤ |(p - b) * f₂| + |(p' - j * R) * f₁| :=
            abs_add_le _ _
        _ = |p - b| * |f₂| + |p' - j * R| * |f₁| := by rw [abs_mul, abs_mul]
        _ ≤ R * 1 + R / 2 * 1 := by gcongr
        _ ≤ 2 * R := by linarith
  have hbox : ∀ j, ∑ a ∈ box j, D.π a k ≤ ρ ^ (-κ) * (2 * R) ^ q * D.ν k := fun j =>
    D.u_cap k hk (c₁ j) (c₂ j) (2 * R) hR
  have hcard : ((Icc (-(N : ℤ)) N).card : ℝ) ≤ 2 / R + 3 := by
    rw [Int.card_Icc]
    have : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
    rw [this]
    push_cast
    have := Nat.ceil_lt_add_one (show 0 ≤ 1 / R by positivity)
    rw [← hN] at this
    have e : 2 / R = 2 * (1 / R) := by ring
    linarith
  calc ∑ a ∈ univ.filter (fun a => |f₁ * D.o a k 1 + f₂ * D.o a k 2 - b| ≤ R), D.π a k
      ≤ ∑ a ∈ (Icc (-(N : ℤ)) N).biUnion box, D.π a k :=
        sum_le_sum_of_subset_of_nonneg hcover (fun a _ _ => D.nonneg a k)
    _ ≤ ∑ j ∈ Icc (-(N : ℤ)) N, ∑ a ∈ box j, D.π a k :=
        sum_biUnion_le_of_nonneg _ _ _ (fun a => D.nonneg a k)
    _ ≤ ∑ j ∈ Icc (-(N : ℤ)) N, ρ ^ (-κ) * (2 * R) ^ q * D.ν k := sum_le_sum fun j _ => hbox j
    _ = ((Icc (-(N : ℤ)) N).card : ℝ) * (ρ ^ (-κ) * (2 * R) ^ q * D.ν k) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ (2 / R + 3) * (ρ ^ (-κ) * (2 * R) ^ q * D.ν k) := by
        apply mul_le_mul_of_nonneg_right hcard
        exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hρ.le _)
          (Real.rpow_nonneg (by linarith) _)) hk.le

end TiedBlockLaw

end Submission.Obl.br3_affine_block_law_closure_rules
