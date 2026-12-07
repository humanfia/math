-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/Dimension/CompactConvex.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.ConvexAcyclic
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.ClosedSubsetCohomology

/-! Positive constant-sheaf cohomology vanishes on compact convex sets. -/

set_option autoImplicit false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SheafCharacters

noncomputable section

variable {N : ℕ}

/-- A compact Euclidean subset lies in a coordinate cube. -/
theorem compact_subset_cube {S : Set (Fin N → ℝ)} (hS : IsCompact S) :
    ∃ R : ℝ, S ⊆ cubeSet N R := by
  obtain ⟨r, hr⟩ := hS.isBounded.subset_closedBall 0
  refine ⟨max r 0, ?_⟩
  intro x hx i hi
  have hx' : dist x 0 ≤ r := hr hx
  have hi' : |x i| ≤ max r 0 := by
    simpa only [Real.dist_eq, Pi.zero_apply, sub_zero] using
      (dist_le_pi_dist x (0 : Fin N → ℝ) i).trans (hx'.trans (le_max_left r 0))
  exact abs_le.mp hi'

/-- Regard a subset of a cube as a closed-subspace model in that cube. -/
def cubeSubset (S : Set (Fin N → ℝ)) (R : ℝ) : Set (Cube N R) := Subtype.val ⁻¹' S

theorem cubeSubset_image (S : Set (Fin N → ℝ)) (R : ℝ) (hS : S ⊆ cubeSet N R) :
    Subtype.val '' cubeSubset S R = S := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩; exact hy
  · intro hx; exact ⟨⟨x, hS hx⟩, hx, rfl⟩

/-- The closed-subspace model has the original topology on the subset. -/
def cubeSubsetHomeomorph (S : Set (Fin N → ℝ)) (R : ℝ) (hS : S ⊆ cubeSet N R) :
    S ≃ₜ cubeSubset S R where
  toFun s := ⟨⟨s.val, hS s.property⟩, s.property⟩
  invFun w := ⟨w.val.val, w.property⟩
  left_inv s := rfl
  right_inv w := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Ordinary constant-sheaf cohomology of any compact convex subset of
a finite-dimensional real coordinate space vanishes in positive degrees. -/
theorem compact_convex_cohomology_isZero (S : Set (Fin N → ℝ)) (hS : IsCompact S)
    (hcS : Convex ℝ S) (q : ℤ) (hq : 0 < q) :
    IsZero ((H q (TopCat.of S)).obj (locallyConstantModuleSheaf ℝ (TopCat.of S))) := by
  obtain ⟨R, hSR⟩ := compact_subset_cube hS
  have hW : IsClosed (cubeSubset S R) := hS.isClosed.preimage continuous_subtype_val
  have hz := convex_cube_vanish (cubeSubset S R) hW
    (by rw [cubeSubset_image S R hSR]; exact hcS) q hq
  have hz' := (closedSubsetCohomologyIso (cubeSubset S R) hW q).isZero_iff.mp hz
  exact (locallyConstantCohomologyHomeoIso (X := TopCat.of S)
    (Y := TopCat.of (cubeSubset S R)) (cubeSubsetHomeomorph S R hSR) q).isZero_iff.mp hz'

/-- A choice of linear coordinates transports the same acyclicity result
to a finite-dimensional real normed space. -/
theorem compact_convex_cohomology_isZero_of_equiv
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E ≃L[ℝ] (Fin N → ℝ)) (S : Set E) (hS : IsCompact S) (hcS : Convex ℝ S)
    (q : ℤ) (hq : 0 < q) :
    IsZero ((H q (TopCat.of S)).obj (locallyConstantModuleSheaf ℝ (TopCat.of S))) := by
  have hz := compact_convex_cohomology_isZero (e '' S) (hS.image e.continuous)
    (hcS.linear_image e.toLinearMap) q hq
  exact (locallyConstantCohomologyHomeoIso (X := TopCat.of S)
    (Y := TopCat.of (e '' S)) (e.toHomeomorph.image S) q).isZero_iff.mp hz

/-- In particular the actual closed Euclidean ball has no positive
constant-sheaf cohomology. -/
theorem closedBall_cohomology_isZero (n : ℕ) (c : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (q : ℤ) (hq : 0 < q) :
    IsZero ((H q (TopCat.of (Metric.closedBall c r))).obj
      (locallyConstantModuleSheaf ℝ (TopCat.of (Metric.closedBall c r)))) :=
  compact_convex_cohomology_isZero_of_equiv (EuclideanSpace.equiv (Fin n) ℝ)
    (Metric.closedBall c r) (isCompact_closedBall c r) (convex_closedBall c r) q hq

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension
