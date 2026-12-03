-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- WeightedChart/FiberMixture.lean; existing attribution follows.
import Submission.Obl.br3_ren_wang.WeightedChart.AtomLaw

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset
open Submission.Lib.BR3PacketFinite.Information
open scoped Classical

variable {Ω B : Type*} [Fintype Ω]

/-- The original probability of an occupied source fibre. -/
noncomputable def fiberWeight (H : Finset Ω) (Z : Ω → B) (z : B) : ℝ :=
  ((H.filter (fun ω => Z ω = z)).card : ℝ) / H.card

theorem fiberWeight_nonneg (H : Finset Ω) (Z : Ω → B) (z : B) :
    0 ≤ fiberWeight H Z z := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem fiberWeight_pos (H : Finset Ω) (hH : H.Nonempty) (Z : Ω → B)
    {z : B} (hz : z ∈ H.image Z) : 0 < fiberWeight H Z z := by
  obtain ⟨ω, hω, hZω⟩ := mem_image.mp hz
  apply div_pos _ (Nat.cast_pos.mpr hH.card_pos)
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨ω, mem_filter.mpr ⟨hω, hZω⟩⟩)

theorem sum_fiberWeight (H : Finset Ω) (hH : H.Nonempty) (Z : Ω → B) :
    ∑ z ∈ H.image Z, fiberWeight H Z z = 1 := by
  unfold fiberWeight
  rw [← sum_div]
  have hc : (∑ z ∈ H.image Z, ((H.filter (fun ω => Z ω = z)).card : ℝ)) = H.card := by
    exact_mod_cast (card_eq_sum_card_image Z H).symm
  rw [hc, div_self (Nat.cast_pos.mpr hH.card_pos : (0 : ℝ) < H.card).ne']

/-- Exact disintegration of the old uniform atom law over its actual
occupied fibres; no lower bound on the fibre probabilities is needed. -/
theorem atomLaw_disintegration (H : Finset Ω) (hH : H.Nonempty) (Z : Ω → B) (ω : Ω) :
    (∑ z ∈ H.image Z, fiberWeight H Z z * atomLaw (H.filter (fun v => Z v = z)) ω) =
      atomLaw H ω := by
  have hterm (z : B) : fiberWeight H Z z * atomLaw (H.filter (fun v => Z v = z)) ω =
      if ω ∈ H ∧ Z ω = z then 1 / (H.card : ℝ) else 0 := by
    by_cases hh : ω ∈ H ∧ Z ω = z
    · have hf : (0 : ℝ) < (H.filter (fun v => Z v = z)).card :=
        Nat.cast_pos.mpr (card_pos.mpr ⟨ω, mem_filter.mpr hh⟩)
      simp only [fiberWeight, atomLaw, mem_filter, hh.1, hh.2, and_self, ite_true]
      field_simp [hf.ne', (Nat.cast_pos.mpr hH.card_pos : (0 : ℝ) < H.card).ne']
    · have hf : ω ∉ H.filter (fun v => Z v = z) := by simpa only [mem_filter] using hh
      simp only [atomLaw, hf, ite_false, mul_zero, hh]
  simp_rw [hterm]
  by_cases hω : ω ∈ H
  · have hz : Z ω ∈ H.image Z := mem_image_of_mem Z hω
    rw [sum_eq_single (Z ω)]
    · simp [atomLaw, hω]
    · intro z hz' hne
      simp only [hω, true_and, if_neg (Ne.symm hne)]
    · exact fun h => False.elim (h hz)
  · simp only [hω, false_and, ite_false, sum_const_zero, atomLaw]

/-- Independently regularized tube laws can be assembled on the SAME
original atom space, preserving every old tube probability. Power
bounds on each normalized fibre give the SAME power bound globally. -/
theorem assemble_dominated_fiber_laws (H : Finset Ω) (hH : H.Nonempty)
    (Z : Ω → B) (qz : B → Ω → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hq0 : ∀ z ∈ H.image Z, ∀ ω, 0 ≤ qz z ω)
    (hq1 : ∀ z ∈ H.image Z, ∑ ω, qz z ω = 1)
    (hdom : ∀ z ∈ H.image Z, ∀ ω,
      qz z ω ≤ K * atomLaw (H.filter (fun v => Z v = z)) ω) :
    ∃ q : Ω → ℝ, (∀ ω, 0 ≤ q ω) ∧ (∑ ω, q ω = 1) ∧
      (∀ ω, q ω ≤ K * atomLaw H ω) ∧
      (∀ z ∈ H.image Z, fiberMass q Z z = fiberWeight H Z z) ∧
      (∀ z ∈ H.image Z, ∀ ω,
        (if Z ω = z then q ω else 0) = fiberWeight H Z z * qz z ω) := by
  let q := fun ω => ∑ z ∈ H.image Z, fiberWeight H Z z * qz z ω
  have hsupport (z : B) (hz : z ∈ H.image Z) (ω : Ω) (hω : Z ω ≠ z) : qz z ω = 0 := by
    have hf : ω ∉ H.filter (fun v => Z v = z) := by simp [hω]
    have hh := hdom z hz ω
    rw [atomLaw, if_neg hf, mul_zero] at hh
    exact le_antisymm hh (hq0 z hz ω)
  have hpoint (z : B) (hz : z ∈ H.image Z) (ω : Ω) :
      (if Z ω = z then q ω else 0) = fiberWeight H Z z * qz z ω := by
    by_cases hω : Z ω = z
    · rw [if_pos hω]
      apply sum_eq_single z
      · intro z' hz' hne
        rw [hsupport z' hz' ω (by rw [hω]; exact Ne.symm hne), mul_zero]
      · exact fun h => False.elim (h hz)
    · rw [if_neg hω, hsupport z hz ω hω, mul_zero]
  have hq : ∀ ω, 0 ≤ q ω := fun ω =>
    sum_nonneg (fun z hz => mul_nonneg (fiberWeight_nonneg H Z z) (hq0 z hz ω))
  have hsum : ∑ ω, q ω = 1 := by
    dsimp only [q]
    rw [sum_comm]
    calc
      _ = ∑ z ∈ H.image Z, fiberWeight H Z z * (∑ ω, qz z ω) := by
        apply sum_congr rfl
        intro z hz
        rw [mul_sum]
      _ = ∑ z ∈ H.image Z, fiberWeight H Z z :=
        sum_congr rfl (fun z hz => by rw [hq1 z hz, mul_one])
      _ = 1 := sum_fiberWeight H hH Z
  refine ⟨q, hq, hsum, ?_, ?_, hpoint⟩
  · intro ω
    calc
      _ ≤ ∑ z ∈ H.image Z, fiberWeight H Z z *
          (K * atomLaw (H.filter (fun v => Z v = z)) ω) :=
        sum_le_sum (fun z hz => mul_le_mul_of_nonneg_left (hdom z hz ω) (fiberWeight_nonneg H Z z))
      _ = K * (∑ z ∈ H.image Z,
          fiberWeight H Z z * atomLaw (H.filter (fun v => Z v = z)) ω) := by
        rw [mul_sum]
        exact sum_congr rfl (fun z hz => by ring)
      _ = K * atomLaw H ω := by rw [atomLaw_disintegration H hH Z]
  · intro z hz
    unfold fiberMass
    simp_rw [hpoint z hz]
    rw [← mul_sum, hq1 z hz, mul_one]

end Submission.Obl.br3_ren_wang.WeightedChart
