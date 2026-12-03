-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/CompactDual/BallStalks.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactDual.EuclideanConstant
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.ConvexComplementCompact
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.BoundaryCaps
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.ConstantCompactComparison

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SheafCharacters
open Dimension

noncomputable section

local instance ballStalksDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X

variable [HasDerivedCategory (ModuleCat.{0} ℝ)]

/-- The actual native compact dual of the constant closed-ball complex has
zero cohomology stalk in EVERY degree at EVERY boundary point. This is
proved before constructing a strong local duality theory. -/
theorem rawDerivedBallConstantBoundaryStalk_isZero (n : ℕ) (x : unitBallTop n)
    (hx : ‖x.val‖ = 1) (r : ℤ) :
    IsZero (TopCat.Presheaf.stalk
      ((DerivedCategory.homologyFunctor (RealSheaf (unitBallTop n)) r).obj
        (rawDerivedCompactDual.obj (op (locallyConstantComplex (unitBallTop n))))).obj x) := by
  apply rawDerivedCompactDualHomologyStalk_isZero
  intro V hxV
  obtain ⟨ε, hε, hε1, hxU, hUV⟩ := boundaryCap_basis x hx V hxV
  let U : Opens (unitBallTop n) := boundaryCap x.val ε
  have he : (Subtype.val : unitBallTop n → Hemisphere.E n) ''
      (U : Set (unitBallTop n))ᶜ = boundaryCapComplement x.val ε := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨z.property, ?_⟩
      change inner ℝ z.val x.val ≤ 1 - ε
      change ¬1 - ε < inner ℝ z.val x.val at hz
      exact le_of_not_gt hz
    · rintro ⟨hy, hz⟩
      refine ⟨⟨y, hy⟩, ?_, rfl⟩
      change ¬1 - ε < inner ℝ y x.val
      exact not_lt_of_ge (show inner ℝ y x.val ≤ 1 - ε from hz)
  have hne : ((U : Set (unitBallTop n))ᶜ).Nonempty := by
    have h0 := boundaryCapComplement_zero x.val ε hε1
    refine ⟨⟨0, h0.1⟩, ?_⟩
    change ¬1 - ε < inner ℝ (0 : Hemisphere.E n) x.val
    exact not_lt_of_ge (show inner ℝ (0 : Hemisphere.E n) x.val ≤ 1 - ε from h0.2)
  refine ⟨U, hxU, hUV, ?_⟩
  exact ambientBallConstantCompactCohomology_isZero_of_convex_complement n U
    (by rw [he]; exact boundaryCapComplement_convex x.val ε) hne (-r)

/-- At every interior point, arbitrarily small round neighborhoods compute
the actual constant compact cohomology of an ordinary Euclidean n-ball. -/
theorem ballConstantCompactLocalVanishing_of_mem_interior (n : ℕ) (x : unitBallTop n)
    (hx : ‖x.val‖ < 1) (q : ℤ) (hq : q ≠ (n : ℤ)) :
    ∀ V : Opens (unitBallTop n), x ∈ V → ∃ U : Opens (unitBallTop n),
      x ∈ U ∧ U ≤ V ∧ IsZero (compactDerivedSectionCohomology U
        (locallyConstantComplex (unitBallTop n)) q) := by
  intro V hxV
  obtain ⟨W, hW, hWV⟩ := isOpen_induced_iff.mp V.isOpen
  have hxW : x.val ∈ W := by
    change x ∈ Subtype.val ⁻¹' W
    rw [hWV]
    exact hxV
  have hxB : x.val ∈ Metric.ball (0 : Hemisphere.E n) 1 :=
    by simpa only [Metric.mem_ball, dist_zero_right] using hx
  obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.mp (hW.inter Metric.isOpen_ball) x.val ⟨hxW, hxB⟩
  let U : Opens (unitBallTop n) :=
    ⟨Subtype.val ⁻¹' Metric.ball x.val ε, Metric.isOpen_ball.preimage continuous_subtype_val⟩
  have hUV : U ≤ V := by
    intro y hy
    change y ∈ (V : Set (unitBallTop n))
    rw [← hWV]
    exact (hεW hy).1
  let e : TopCat.of U ≃ₜ TopCat.of (Metric.ball x.val ε) :=
    { toFun y := ⟨y.val.val, y.property⟩
      invFun y := ⟨⟨y.val, Metric.ball_subset_closedBall (hεW y.property).2⟩, y.property⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  refine ⟨U, Metric.mem_ball_self hε, hUV, ?_⟩
  exact (euclideanBallCompactCohomology_isZero n x.val ε hε q hq).of_iso
    (ambientConstantCompactCohomologyOpenIso U q ≪≫
      (compactConstantCohomologyHomeoIso e q).symm)

/-- The actual compact dual of the constant closed n-ball is concentrated
in degree -n. Both the interior and boundary calculations are unconditional. -/
theorem rawDerivedBallConstantHomology_isZero (n : ℕ) (r : ℤ) (hr : r ≠ -(n : ℤ)) :
    IsZero ((DerivedCategory.homologyFunctor (RealSheaf (unitBallTop n)) r).obj
      (rawDerivedCompactDual.obj (op (locallyConstantComplex (unitBallTop n))))) := by
  rw [TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero]
  intro x
  by_cases hx : ‖x.val‖ < 1
  · exact rawDerivedCompactDualHomologyStalk_isZero _ x r
      (ballConstantCompactLocalVanishing_of_mem_interior n x hx (-r) (by omega))
  · apply rawDerivedBallConstantBoundaryStalk_isZero n x _ r
    have hle : ‖x.val‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using x.property
    exact le_antisymm hle (le_of_not_gt hx)

/-- The boundary result for the literal sheafification-defined constant
complex in the frozen geometric theory. -/
theorem rawDerivedRealBallConstantBoundaryStalk_isZero (n : ℕ) (x : unitBallTop n)
    (hx : ‖x.val‖ = 1) (r : ℤ) :
    IsZero (TopCat.Presheaf.stalk
      ((DerivedCategory.homologyFunctor (RealSheaf (unitBallTop n)) r).obj
        (rawDerivedCompactDual.obj (op (realConstantComplex (unitBallTop n))))).obj x) := by
  let e := realConstantComplexLocallyConstantIso (unitBallTop n)
  exact (rawDerivedBallConstantBoundaryStalk_isZero n x hx r).of_iso
    ((TopCat.Sheaf.forget (ModuleCat.{0} ℝ) (unitBallTop n) ⋙
      TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℝ) x).mapIso
      ((DerivedCategory.homologyFunctor (RealSheaf (unitBallTop n)) r).mapIso
        (rawDerivedCompactDual.mapIso e.op).symm))

/-- The actual native compact dual of the frozen real constant closed-ball
complex is concentrated in degree -n. -/
theorem rawDerivedRealBallConstantHomology_isZero (n : ℕ) (r : ℤ) (hr : r ≠ -(n : ℤ)) :
    IsZero ((DerivedCategory.homologyFunctor (RealSheaf (unitBallTop n)) r).obj
      (rawDerivedCompactDual.obj (op (realConstantComplex (unitBallTop n))))) := by
  let e := realConstantComplexLocallyConstantIso (unitBallTop n)
  exact (rawDerivedBallConstantHomology_isZero n r hr).of_iso
    ((DerivedCategory.homologyFunctor (RealSheaf (unitBallTop n)) r).mapIso
      (rawDerivedCompactDual.mapIso e.op).symm)

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
