/-
Adapted from this LOT tree, o162, branch x0587, commit b6738e8.
Source: Submission/Obl/br3_rw_small_slope_preprojection_extraction/Cells.lean.
Module paths and namespaces changed for the frozen o171 child.
-/
/-
Adapted from this LOT tree, o078, branch x0283, commit e5a984a1ffda6387b6e6e3e57df93349c0aca726.
Source: Submission/Obl/br3_rw_subcritical_step/AhlforsCells.lean.
The namespace and internal centered-partition import have been changed.
-/
import Submission.Obl.br3_rw_folded_pencil_angle_preparation.Longitudinal.CenteredCells
import Submission.Obl.br3_isotropic_grid_projections.Counting
import Submission.Lib.BR3FiniteCore.Floor

namespace Submission.Obl.br3_rw_folded_pencil_angle_preparation.PointCells

open scoped BigOperators
open Submission.Obl.br3_rw_folded_pencil_angle_preparation.Longitudinal (exists_centered_partition)

/-- A bounded number of labels on each radius-r ball, combined with
centered lower masses, controls the total number of occupied labels. -/
theorem weighted_image_count_of_centered_lower
    {Ω E A : Type*} [DecidableEq Ω] [MetricSpace E] [DecidableEq E] [DecidableEq A]
    (I : Finset Ω) (v : Ω → E) (p : Ω → ℝ) (label : Ω → A)
    {r L K : ℝ} (hI : I.Nonempty) (hr : 0 < r) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hp : ∀ ω, 0 ≤ p ω) (hmass : 0 < ∑ ω ∈ I, p ω)
    (hlower : ∀ ω ∈ I, L * (∑ ν ∈ I, p ν) ≤
      ∑ ν ∈ I.filter (fun ν => dist (v ν) (v ω) ≤ r / 3), p ν)
    (hlocal : ∀ z : E, ((I.filter (fun ω => dist (v ω) z ≤ r)).image label).card ≤ K) :
    L * ((I.image label).card : ℝ) ≤ K := by
  classical
  let P := I.image v
  obtain ⟨S, cell, hSP, _, _, hcell, houter, hinner, _⟩ :=
    exists_centered_partition P (hI.image v) hr
  have hlowerCell : ∀ q ∈ S, L * (∑ ν ∈ I, p ν) ≤
      ∑ ν ∈ I.filter (fun ν => cell (v ν) = q), p ν := by
    intro q hq
    obtain ⟨ω, hω, hωq⟩ := Finset.mem_image.mp (hSP hq)
    apply (hlower ω hω).trans
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun ν _ _ => hp ν)
    intro ν hν
    obtain ⟨hνI, hνclose⟩ := Finset.mem_filter.mp hν
    exact Finset.mem_filter.mpr ⟨hνI,
      hinner q hq (v ν) (Finset.mem_image.mpr ⟨ν, hνI, rfl⟩) (hωq ▸ hνclose)⟩
  have hsumCells : (∑ q ∈ S, ∑ ν ∈ I.filter (fun ν => cell (v ν) = q), p ν) =
      ∑ ν ∈ I, p ν := by
    rw [Finset.sum_fiberwise_eq_sum_filter]
    congr 1
    exact Finset.filter_true_of_mem (fun ν _ => hcell (v ν))
  have hsum := Finset.sum_le_sum hlowerCell
  rw [hsumCells] at hsum
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  have hcenterCount : L * (S.card : ℝ) ≤ 1 := by nlinarith
  have hlabelCount := Submission.Obl.br3_isotropic_grid_projections.image_card_le_of_fibers
    I label (fun ω => cell (v ω)) (K := K) (by
      intro q
      have hsub : I.filter (fun ω => cell (v ω) = q) ⊆
          I.filter (fun ω => dist (v ω) q ≤ r) := by
        intro ω hω
        obtain ⟨hωI, hωq⟩ := Finset.mem_filter.mp hω
        exact Finset.mem_filter.mpr ⟨hωI, hωq ▸
          houter (v ω) (Finset.mem_image.mpr ⟨ω, hωI, rfl⟩)⟩
      exact (show (((I.filter (fun ω => cell (v ω) = q)).image label).card : ℝ) ≤
        ((I.filter (fun ω => dist (v ω) q ≤ r)).image label).card by
          exact_mod_cast Finset.card_le_card (Finset.image_subset_image hsub)).trans (hlocal q))
  have hsub : I.image (fun ω => cell (v ω)) ⊆ S := by
    intro q hq
    obtain ⟨ω, _, rfl⟩ := Finset.mem_image.mp hq
    exact hcell (v ω)
  have hcard : ((I.image (fun ω => cell (v ω))).card : ℝ) ≤ S.card := by
    exact_mod_cast Finset.card_le_card hsub
  have hlabelCount' := hlabelCount.trans (mul_le_mul_of_nonneg_left hcard hK)
  have hh := mul_le_mul_of_nonneg_left hlabelCount' hL
  have hh' := mul_le_mul_of_nonneg_left hcenterCount hK
  nlinarith

/-- The reference law uses the original population, even after an
earlier arbitrary deletion. The new loss is charged to that original
population and the output stays inside the previously allowed set. -/
theorem exists_label_mass_floor_within {Ω A : Type*} [DecidableEq Ω] [DecidableEq A]
    (I U : Finset Ω) (label : Ω → A) (p : Ω → ℝ) {L ε : ℝ}
    (hUI : U ⊆ I)
    (hp : ∀ ω, 0 ≤ p ω) (hL : 0 < L) (hε : 0 < ε)
    (hcover : L * ((I.image label).card : ℝ) ≤ 1) :
    ∃ V ⊆ U, (∑ ω ∈ U, p ω) - ε * (∑ ω ∈ I, p ω) ≤ ∑ ω ∈ V, p ω ∧
      ∀ a : A, (∑ ω ∈ V.filter (fun ω => label ω = a), p ω) = 0 ∨
        (ε * ∑ ω ∈ I, p ω) * L ≤ ∑ ω ∈ V.filter (fun ω => label ω = a), p ω := by
  classical
  let B := I.image label
  let F : Unit → Ω → A := fun _ => label
  let w : Unit → A → ℝ := fun _ a => if a ∈ B then L else 0
  have hw : ∀ u a, 0 ≤ w u a := by
    intro u a
    dsimp [w]
    split_ifs <;> positivity
  have hw1 : ∀ u (S : Finset A), ∑ a ∈ S, w u a ≤ 1 := by
    intro u S
    have hsub : S.filter (fun a => a ∈ B) ⊆ B := by
      intro a ha
      exact (Finset.mem_filter.mp ha).2
    have hcard : ((S.filter (fun a => a ∈ B)).card : ℝ) ≤ B.card := by
      exact_mod_cast Finset.card_le_card hsub
    dsimp [w]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hcard hL.le).trans (by simpa only [B, mul_comm] using hcover)
  obtain ⟨V, hVI, hfloors, hmass⟩ :=
    Submission.Lib.BR3FiniteCore.exists_floor_restriction p hp F w hw hw1
      (mul_nonneg hε.le (Finset.sum_nonneg (fun ω _ => hp ω))) U
  simp only [Submission.Lib.BR3FiniteCore.setMass, Fintype.card_unit, Nat.cast_one, mul_one] at hmass
  refine ⟨V, hVI, by nlinarith, ?_⟩
  intro a
  by_cases haB : a ∈ B
  · simpa only [Submission.Lib.BR3FiniteCore.fiberIn, F, w, ite_eq_left haB] using hfloors () a
  · left
    apply Finset.sum_eq_zero
    intro ω hω
    obtain ⟨hωV, hωa⟩ := Finset.mem_filter.mp hω
    exact False.elim (haB (Finset.mem_image.mpr ⟨ω, hUI (hVI hωV), hωa⟩))


/-- The one-observation specialization of the accepted finite floor
restriction, with its reference law supported on the original labels. -/
theorem exists_label_mass_floor {Ω A : Type*} [DecidableEq Ω] [DecidableEq A]
    (I : Finset Ω) (label : Ω → A) (p : Ω → ℝ) {L ε : ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hL : 0 < L) (hε : 0 < ε)
    (hcover : L * ((I.image label).card : ℝ) ≤ 1) :
    ∃ V ⊆ I, (1 - ε) * (∑ ω ∈ I, p ω) ≤ ∑ ω ∈ V, p ω ∧
      ∀ a : A, (∑ ω ∈ V.filter (fun ω => label ω = a), p ω) = 0 ∨
        (ε * ∑ ω ∈ I, p ω) * L ≤ ∑ ω ∈ V.filter (fun ω => label ω = a), p ω := by
  obtain ⟨V, hVI, hmass, hfloors⟩ :=
    exists_label_mass_floor_within I I label p (Finset.Subset.refl _) hp hL hε hcover
  exact ⟨V, hVI, by nlinarith, hfloors⟩

end Submission.Obl.br3_rw_folded_pencil_angle_preparation.PointCells
