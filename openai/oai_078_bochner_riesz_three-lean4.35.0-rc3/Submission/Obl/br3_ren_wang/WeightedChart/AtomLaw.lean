-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- WeightedChart/AtomLaw.lean; existing attribution follows.
import Submission.Obl.br3_ren_wang.PointReweighting
import Submission.Obl.br3_ren_wang.WeightedChart.CountTransfer

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset
open Submission.Lib.BR3PacketFinite.Information
open scoped Classical

variable {Ω B : Type*} [Fintype Ω]

/-- The original uniform atom law, extended by zero off the source event. -/
noncomputable def atomLaw (H : Finset Ω) (ω : Ω) : ℝ :=
  if ω ∈ H then 1 / (H.card : ℝ) else 0

theorem atomLaw_nonneg (H : Finset Ω) (ω : Ω) : 0 ≤ atomLaw H ω := by
  unfold atomLaw
  split_ifs <;> positivity

theorem atomLaw_sum (H : Finset Ω) (hH : H.Nonempty) : ∑ ω, atomLaw H ω = 1 := by
  unfold atomLaw
  rw [← sum_filter]
  have he : (univ : Finset Ω).filter (fun ω => ω ∈ H) = H := by ext ω; simp
  rw [he, sum_const, nsmul_eq_mul, mul_one_div, div_self]
  exact (Nat.cast_pos.mpr hH.card_pos : (0 : ℝ) < H.card).ne'

/-- Restricting to an actual source subset increases its uniform atom
law by at most the reciprocal retained fraction. -/
theorem atomLaw_le_of_retention (H A : Finset Ω) (hH : H.Nonempty) (hA : A.Nonempty)
    (hAH : A ⊆ H) {L : ℝ} (hL : 0 ≤ L) (hret : (H.card : ℝ) ≤ L * A.card)
    (ω : Ω) : atomLaw A ω ≤ L * atomLaw H ω := by
  by_cases hω : ω ∈ A
  · simp only [atomLaw, hω, hAH hω, ite_true]
    rw [mul_one_div]
    apply (div_le_div_iff₀ (Nat.cast_pos.mpr hA.card_pos) (Nat.cast_pos.mpr hH.card_pos)).mpr
    simpa only [one_mul] using hret
  · rw [atomLaw, if_neg hω]
    exact mul_nonneg hL (atomLaw_nonneg H ω)

/-- The original mass of an observed label is its actual multiplicity
among the old atoms divided by the original source cardinality. -/
theorem fiberMass_atomLaw (H : Finset Ω) (f : Ω → B) (b : B) :
    fiberMass (atomLaw H) f b = ((H.filter (fun ω => f ω = b)).card : ℝ) / H.card := by
  unfold fiberMass
  rw [← sum_filter]
  unfold atomLaw
  rw [← sum_filter]
  have he : (((univ : Finset Ω).filter (fun ω => f ω = b)).filter (fun ω => ω ∈ H)) =
      H.filter (fun ω => f ω = b) := by ext ω; simp [and_comm]
  rw [he]
  simp [div_eq_mul_inv]

/-- Lift the uniform selected geometric label law over its ENTIRE old
fibres. A multiplicity floor and retained mass give power domination on
the original atom space, including its zero atoms. -/
theorem exists_dominated_uniform_image_law
    (H : Finset Ω) (f : Ω → B) (E : Finset B) (K : ℕ) {δ τ : ℝ}
    (hδ : 0 < δ) (hH : H.Nonempty) (hE : E.Nonempty) (hK : 0 < K)
    (hmin : ∀ b ∈ E, K ≤ (H.filter (fun ω => f ω = b)).card)
    (hret : δ ^ τ * H.card ≤ K * (E.card : ℝ)) :
    ∃ q : Ω → ℝ, (∀ ω, 0 ≤ q ω) ∧ (∑ ω, q ω = 1) ∧
      (∀ ω, q ω ≤ δ ^ (-τ) * atomLaw H ω) ∧
      (∀ b : B, fiberMass q f b = if b ∈ E then 1 / (E.card : ℝ) else 0) := by
  let q := PointReweighting.lift (atomLaw H) f E
  have hH' : (0 : ℝ) < H.card := Nat.cast_pos.mpr hH.card_pos
  have hE' : (0 : ℝ) < E.card := Nat.cast_pos.mpr hE.card_pos
  have hpos : ∀ b ∈ E, 0 < fiberMass (atomLaw H) f b := by
    intro b hb
    rw [fiberMass_atomLaw]
    apply div_pos _ hH'
    exact Nat.cast_pos.mpr (lt_of_lt_of_le hK (hmin b hb))
  have himage : E ⊆ univ.image f := by
    intro b hb
    obtain ⟨ω, hω⟩ := card_pos.mp (lt_of_lt_of_le hK (hmin b hb))
    exact mem_image.mpr ⟨ω, mem_univ _, (mem_filter.mp hω).2⟩
  have hdom : ∀ b ∈ E, 1 / (E.card : ℝ) ≤ δ ^ (-τ) * fiberMass (atomLaw H) f b := by
    intro b hb
    rw [fiberMass_atomLaw]
    have hcount : δ ^ τ * H.card ≤
        ((H.filter (fun ω => f ω = b)).card : ℝ) * E.card :=
      hret.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hmin b hb)) (Nat.cast_nonneg _))
    have hh : (H.card : ℝ) ≤ δ ^ (-τ) *
        (((H.filter (fun ω => f ω = b)).card : ℝ) * E.card) := by
      have hh := mul_le_mul_of_nonneg_left hcount (Real.rpow_nonneg hδ.le (-τ))
      rw [← mul_assoc, ← Real.rpow_add hδ] at hh
      simpa only [neg_add_cancel, Real.rpow_zero, one_mul] using hh
    apply (div_le_iff₀ hE').mpr
    calc
      1 ≤ δ ^ (-τ) * (((H.filter (fun ω => f ω = b)).card : ℝ) * E.card) / H.card :=
        (le_div_iff₀ hH').mpr (by simpa only [one_mul] using hh)
      _ = _ := by ring
  refine ⟨q, PointReweighting.lift_nonneg _ (atomLaw_nonneg H) _ _,
    PointReweighting.sum_lift _ _ _ hE hpos himage,
    PointReweighting.lift_le _ (atomLaw_nonneg H) _ _ hE
      (Real.rpow_pos_of_pos hδ (-τ)) hdom, ?_⟩
  intro b
  have hh := PointReweighting.fiberMass_lift_point (atomLaw H) f E hE hpos b
  by_cases hb : b ∈ E <;> simpa only [q, hb, ite_true, ite_false] using hh

end Submission.Obl.br3_ren_wang.WeightedChart
