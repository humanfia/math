-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/Dimension/BallBoundary.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.Hemispheres
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.ClosedSubsetCohomology
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.SphereCohomology

/-! The actual open unit ball and closed boundary inside the compact unit ball. -/

set_option autoImplicit false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

open CategoryTheory CategoryTheory.Limits TopologicalSpace Metric
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SheafCharacters

noncomputable section

abbrev unitBallTop (n : ℕ) : TopCat.{0} := TopCat.of (Hemisphere.Ball n)

local instance unitBallCompact (n : ℕ) : CompactSpace (unitBallTop n) :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Hemisphere.E n) 1)

/-- The literal open interior in the actual compact closed unit ball. -/
def ballInteriorOpen (n : ℕ) : Opens (unitBallTop n) :=
  ⟨Subtype.val ⁻¹' Metric.ball (0 : Hemisphere.E n) 1,
    isOpen_ball.preimage continuous_subtype_val⟩

theorem ballInteriorOpen_zero : ballInteriorOpen 0 = ⊤ := by
  ext x
  change x.val ∈ Metric.ball (0 : Hemisphere.E 0) 1 ↔ True
  have hx : x.val = 0 := Subsingleton.elim _ _
  simp [hx]

/-- The actual closed complement of the open interior is the Euclidean sphere. -/
def ballBoundaryHomeomorph (n : ℕ) :
    Metric.sphere (0 : Hemisphere.E n) 1 ≃ₜ ↥((ballInteriorOpen n : Set (unitBallTop n))ᶜ) where
  toFun x := ⟨⟨x.val, sphere_subset_closedBall x.property⟩, by
    change x.val ∉ Metric.ball (0 : Hemisphere.E n) 1
    rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp x.property]
    exact lt_irrefl 1⟩
  invFun y := ⟨y.val.val, by
    rw [mem_sphere_zero_iff_norm]
    have hb := mem_closedBall_zero_iff.mp y.val.property
    have hnb : y.val.val ∉ Metric.ball (0 : Hemisphere.E n) 1 := y.property
    rw [mem_ball_zero_iff] at hnb
    exact le_antisymm hb (le_of_not_gt hnb)⟩
  left_inv x := rfl
  right_inv y := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-- Actual cohomology of the boundary direct image is cohomology of the sphere. -/
def ballBoundaryCohomologyIso (n : ℕ) (q : ℤ) :
    (H q (unitBallTop (n + 1))).obj
        (L (ballInteriorOpen (n + 1) : Set (unitBallTop (n + 1)))ᶜ) ≅
      (H q (sphereTop n)).obj (locallyConstantModuleSheaf ℝ (sphereTop n)) :=
  closedSubsetCohomologyIso _ (ballInteriorOpen (n + 1)).isOpen.isClosed_compl q ≪≫
    locallyConstantCohomologyHomeoIso (X := sphereTop n)
      (Y := TopCat.of ↥((ballInteriorOpen (n + 1) : Set (unitBallTop (n + 1)))ᶜ))
      (ballBoundaryHomeomorph (n + 1)) q

theorem unitBall_preconnected (n : ℕ) : _root_.IsPreconnected (Set.univ : Set (unitBallTop n)) := by
  letI : PreconnectedSpace (unitBallTop n) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_closedBall (0 : Hemisphere.E n) 1).isPreconnected
  exact isPreconnected_univ

/-- A concrete boundary point in every positive dimension. -/
def ballBoundaryPoint (n : ℕ) : ↥((ballInteriorOpen (n + 1) : Set (unitBallTop (n + 1)))ᶜ) :=
  ballBoundaryHomeomorph (n + 1) (Hemisphere.point true (Hemisphere.center n))

/-- One of the two endpoints of the one-dimensional compact interval. -/
def intervalBoundaryPoint (b : Bool) : ↥((ballInteriorOpen 1 : Set (unitBallTop 1))ᶜ) :=
  ballBoundaryHomeomorph 1 (Hemisphere.point b (Hemisphere.center 0))

theorem intervalBoundaryPoint_ne : intervalBoundaryPoint true ≠ intervalBoundaryPoint false := by
  intro h
  exact Hemisphere.point_center_ne 0 ((ballBoundaryHomeomorph 1).injective h)

theorem intervalBoundary_cases (z : ↥((ballInteriorOpen 1 : Set (unitBallTop 1))ᶜ)) :
    z = intervalBoundaryPoint true ∨ z = intervalBoundaryPoint false := by
  have hf (b : Bool)
      (h : (ballBoundaryHomeomorph 1).symm z = Hemisphere.point b (Hemisphere.center 0)) :
      z = intervalBoundaryPoint b := by
    rw [intervalBoundaryPoint, ← h, Homeomorph.apply_symm_apply]
  exact (Hemisphere.zeroSphere_cases ((ballBoundaryHomeomorph 1).symm z)).imp (hf true) (hf false)

/-- The closed boundary is preconnected in dimension at least two. -/
theorem ballBoundary_preconnected (n : ℕ) :
    _root_.IsPreconnected (ballInteriorOpen (n + 2) : Set (unitBallTop (n + 2)))ᶜ := by
  letI : ConnectedSpace (Hemisphere.Sphere (n + 1)) :=
    Submission.Obl.hs304_local_sphere_pairing_symmetry.sphere_connectedSpace (n + 1) (by omega)
  letI : ConnectedSpace ↥((ballInteriorOpen (n + 2) : Set (unitBallTop (n + 2)))ᶜ) :=
    (ballBoundaryHomeomorph (n + 2)).surjective.connectedSpace (ballBoundaryHomeomorph (n + 2)).continuous
  exact isPreconnected_iff_preconnectedSpace.mpr inferInstance

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension
