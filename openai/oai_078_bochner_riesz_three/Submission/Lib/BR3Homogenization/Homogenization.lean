/-
Adapted from: here:o032
Finite conditioning begun by session x0226; arbitrary observations and
countable retained profiles developed by session x0295.
-/

import Submission.Lib.BR3Homogenization.FiniteConditioning

/-!
Finite simultaneous binning and removal of small bins, with an explicit
alphabet bound.  The event to be binned is chosen before the restriction.
-/

namespace Submission.Lib.BR3Homogenization

namespace Homogenization

open Finset

theorem bin_level_bounds {H a : ℝ} (hH : 0 ≤ H) (ha : 0 < a)
    (k : Fin (⌊H / a⌋₊ + 1)) : 0 ≤ a * (k : ℝ) ∧ a * (k : ℝ) ≤ H := by
  have hk : (k : ℝ) ≤ (⌊H / a⌋₊ : ℝ) := Nat.cast_le.mpr (Nat.le_of_lt_succ k.isLt)
  have hf := Nat.floor_le (div_nonneg hH ha.le)
  exact ⟨mul_nonneg ha.le (Nat.cast_nonneg _), by
    have := (le_div_iff₀ ha).mp (hk.trans hf)
    nlinarith⟩

/-- Simultaneously bin a finite list of bounded real profiles and discard
cells of mass below theta divided by the entire bin alphabet. -/
theorem exists_binned_core {Ω ι : Type*} [Fintype ι] (p : Ω → ℝ)
    (good : Finset Ω) (f : ι → Ω → ℝ) (H : ι → ℝ) {a θ : ℝ}
    (_hH : ∀ j, 0 ≤ H j) (ha : 0 < a) (hθ : 0 < θ)
    (hf : ∀ ω ∈ good, ∀ j, 0 ≤ f j ω ∧ f j ω ≤ H j) :
    ∃ tag : Ω → ((j : ι) → Fin (⌊H j / a⌋₊ + 1)),
      ∃ Z : Finset ((j : ι) → Fin (⌊H j / a⌋₊ + 1)),
        (∀ z ∈ Z, θ / (∏ j, (⌊H j / a⌋₊ + 1) : ℕ) ≤
          ∑ ω ∈ good.filter (fun ω => tag ω = z), p ω) ∧
        (∑ ω ∈ good, p ω) - θ ≤
          ∑ z ∈ Z, ∑ ω ∈ good.filter (fun ω => tag ω = z), p ω ∧
        (∀ ω ∈ good, ∀ j,
          a * (tag ω j : ℝ) ≤ f j ω ∧ f j ω < a * (tag ω j : ℝ) + a) := by
  classical
  let Tags := (j : ι) → Fin (⌊H j / a⌋₊ + 1)
  let : Nonempty Tags := ⟨fun _ => 0⟩
  let tag : Ω → Tags := fun ω j =>
    if hω : ω ∈ good then
      ⟨⌊f j ω / a⌋₊, Nat.lt_succ_of_le (Nat.floor_mono
        ((div_le_div_iff_of_pos_right ha).mpr (hf ω hω j).2))⟩
    else 0
  let mass : Tags → ℝ := fun z => ∑ ω ∈ good.filter (fun ω => tag ω = z), p ω
  let J : ℝ := Fintype.card Tags
  have hJ : 0 < J := Nat.cast_pos.mpr Fintype.card_pos
  have hJ_eq : J = (∏ j, (⌊H j / a⌋₊ + 1) : ℕ) := by
    simp [J, Tags, Fintype.card_pi]
  let Z := univ.filter (fun z => θ / J ≤ mass z)
  have hpart : (∑ z, mass z) = ∑ ω ∈ good, p ω := sum_fiberwise _ _ _
  have htail : (∑ z : Tags, if θ / J ≤ mass z then 0 else mass z) ≤ θ := by
    calc
      _ ≤ ∑ _z : Tags, θ / J := sum_le_sum (fun z _ => by
        split_ifs with hz
        · exact div_nonneg hθ.le hJ.le
        · exact (lt_of_not_ge hz).le)
      _ = θ := by simp only [sum_const, card_univ, nsmul_eq_mul]; dsimp [J] at *; field_simp
  have hsplit : (∑ z, mass z) =
      (∑ z ∈ Z, mass z) + ∑ z : Tags, if θ / J ≤ mass z then 0 else mass z := by
    simp only [Z, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro z _
    split_ifs <;> simp
  refine ⟨tag, Z, ?_, ?_, ?_⟩
  · intro z hz
    change θ / _ ≤ mass z
    rw [← hJ_eq]
    exact (mem_filter.mp hz).2
  · change (∑ ω ∈ good, p ω) - θ ≤ ∑ z ∈ Z, mass z
    linarith
  · intro ω hω j
    have hlow := Nat.floor_le (div_nonneg (hf ω hω j).1 ha.le)
    have hhigh := Nat.lt_floor_add_one (f j ω / a)
    dsimp [tag]
    rw [dite_eq_left hω]
    constructor
    · have := (le_div_iff₀ ha).mp hlow
      nlinarith
    · have := (div_lt_iff₀ ha).mp hhigh
      nlinarith

open FiniteConditioning

variable {α β : Type*} [Fintype β]

noncomputable def conditionalSurprise (e : ℝ) (p : α → β → ℝ) (i : α) (j : β) : ℝ :=
  -Real.log (p i j / row p i) / Real.log (1 / e)

theorem conditionalSurprise_nonneg {p : α → β → ℝ} (hp : ∀ i j, 0 ≤ p i j)
    {e : ℝ} (he : 0 < e) (he1 : e < 1) (i : α) (j : β) :
    0 ≤ conditionalSurprise e p i j := by
  rcases eq_or_lt_of_le (hp i j) with hij | hij
  · simp [conditionalSurprise, ← hij]
  · have hr := row_pos hp hij
    have hc : p i j / row p i ≤ 1 := (div_le_one hr).mpr (entry_le_row hp i j)
    have hlog := Real.log_nonpos (div_nonneg (hp i j) hr.le) hc
    exact div_nonneg (neg_nonneg.mpr hlog)
      (Real.log_pos ((one_lt_div he).mpr he1)).le

theorem conditionalSurprise_gt_iff {p : α → β → ℝ} (hp : ∀ i j, 0 ≤ p i j)
    {e H : ℝ} (he : 0 < e) (he1 : e < 1) {i : α} {j : β}
    (hij : 0 < p i j) :
    H < conditionalSurprise e p i j ↔ p i j < e ^ H * row p i := by
  have hr := row_pos hp hij
  have hell : 0 < Real.log (1 / e) := Real.log_pos ((one_lt_div he).mpr he1)
  have hlog : Real.log e = -Real.log (1 / e) := by simp only [one_div, Real.log_inv, neg_neg]
  rw [← div_lt_iff₀ hr, ← Real.log_lt_log_iff (div_pos hij hr)
    (Real.rpow_pos_of_pos he H), Real.log_rpow he, hlog]
  unfold conditionalSurprise
  rw [lt_div_iff₀ hell]
  constructor <;> intro h <;> nlinarith

/-- The large-surprise tail is bounded by e^sigma under a polynomial child
alphabet bound; no parent cardinality or entropy occurs. -/
theorem conditionalSurprise_tail [Fintype α] {p : α → β → ℝ} (hp : ∀ i j, 0 ≤ p i j)
    (hp1 : (∑ i, ∑ j, p i j) = 1) {e A σ : ℝ}
    (he : 0 < e) (he1 : e < 1)
    (hcard : (Fintype.card β : ℝ) ≤ e ^ (-A)) :
    (∑ i, ∑ j, if A + σ < conditionalSurprise e p i j then p i j else 0) ≤
      e ^ σ := by
  have hpoint (i : α) (j : β) :
      (if A + σ < conditionalSurprise e p i j then p i j else 0) ≤
        if p i j < e ^ (A + σ) * row p i then p i j else 0 := by
    rcases eq_or_lt_of_le (hp i j) with hij | hij
    · simp [← hij]
    · simp only [conditionalSurprise_gt_iff hp he he1 hij]
      exact le_rfl
  have h := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => hpoint i j))
  calc
    _ ≤ ∑ i, ∑ j, if p i j < e ^ (A + σ) * row p i then p i j else 0 := h
    _ ≤ (Fintype.card β : ℝ) * e ^ (A + σ) * (∑ i, row p i) :=
      conditional_small_mass hp (Real.rpow_nonneg he.le _)
    _ = (Fintype.card β : ℝ) * e ^ (A + σ) := by simp only [row, hp1, mul_one]
    _ ≤ e ^ (-A) * e ^ (A + σ) :=
      mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg he.le _)
    _ = e ^ σ := by rw [← Real.rpow_add he]; congr 1; ring

end Homogenization

end Submission.Lib.BR3Homogenization
