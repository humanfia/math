-- Adapted from: here:o223
-- Shared geometry helpers by sessions x0803, x0870, x0961, x1010 and x1009.
-- Namespace and local module imports changed for the independent library.
import Submission.Lib.HS304CylindricalGeometry.ClosedBands
import Submission.Lib.HS304CylindricalGeometry.StaircaseBoundary

set_option autoImplicit false

namespace Submission.Lib.HS304CylindricalGeometry

open Convexity
open Submission.Lib.HS304SimplicialLocalProducts

noncomputable section

/-- The active barycentric coordinates give the standard continuous height
above a finite coefficient polyhedron. -/
def coefficientBandHeight {n : ℕ} (K : PreAbstractSimplicialComplex (Fin n))
    (A : Finset (Fin n)) : C(realization K, ℝ) :=
  ⟨fun w => StaircaseBand.height A w.val,
    (StaircaseBand.continuous_height A).comp continuous_subtype_val⟩

/-- Arbitrary continuous interval endpoints over a finite polyhedron have an
exact finite coefficient model whenever their collision locus is the full
subcomplex on a fixed set of inactive labels. Empty bases are included. -/
theorem coefficient_model_closedBand_of_full_collision {n : ℕ}
    (K : PreAbstractSimplicialComplex (Fin n)) (A : Finset (Fin n))
    (l u : C(realization K, ℝ)) (hlu : ∀ w, l w ≤ u w)
    (hzero : ∀ w, l w = u w ↔ ∀ i ∈ A, w.val.weights i = 0) :
    ∃ (m : ℕ) (L : PreAbstractSimplicialComplex (Fin m)),
      Nonempty (closedBand l u ≃ₜ realization L) := by
  have : T2Space (StdSimplex ℝ (Fin n)) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin n)).t2Space
  let h : C(realization K, ℝ) := coefficientBandHeight K A
  have hh : ∀ w, 0 ≤ h w := fun w =>
    Finset.sum_nonneg (fun i _ => w.val.weights_nonneg i)
  have hc : ∀ w, l w = u w ↔ (ContinuousMap.const (realization K) 0) w = h w := by
    intro w
    change l w = u w ↔ 0 = ∑ i ∈ A, w.val.weights i
    rw [eq_comm (a := (0 : ℝ)), Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => w.val.weights_nonneg i)]
    exact hzero w
  let e : closedBand l u ≃ₜ StaircaseBand.band K A :=
    closedBandHomeomorph l u (ContinuousMap.const _ 0) h hlu hh hc
  obtain ⟨m, L, ⟨g⟩⟩ := StaircaseBand.exists_band_coefficient_model K A
  exact ⟨m, L, ⟨e.trans g⟩⟩

/-- The collision condition may equivalently be specified by membership in
the inactive full subcomplex. -/
theorem coefficient_model_closedBand_of_zero_subcomplex {n : ℕ}
    (K : PreAbstractSimplicialComplex (Fin n)) (A : Finset (Fin n))
    (l u : C(realization K, ℝ)) (hlu : ∀ w, l w ≤ u w)
    (hzero : ∀ w, l w = u w ↔
      w.val ∈ realization (StaircaseBand.zeroHeightComplex K A)) :
    ∃ (m : ℕ) (L : PreAbstractSimplicialComplex (Fin m)),
      Nonempty (closedBand l u ≃ₜ realization L) := by
  apply coefficient_model_closedBand_of_full_collision K A l u hlu
  intro w
  rw [hzero, ← StaircaseBand.zero_height_realization]
  change (w.val ∈ realization K ∧ StaircaseBand.height A w.val = 0) ↔ _
  rw [and_iff_right w.property]
  exact Finset.sum_eq_zero_iff_of_nonneg (fun i _ => w.val.weights_nonneg i)

end

end Submission.Lib.HS304CylindricalGeometry
