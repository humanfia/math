-- Adapted from LOT tree oai_304_hilbert_smith, obligation o165 (hs304_concrete_sphere_lattice),
-- session x0610, commit 231100d, file Submission/Obl/hs304_concrete_sphere_lattice/CutoffSupport.lean;
-- only the namespace was moved to Submission.Obl.hs304_compact_source_germ_calculus.Poly.
import Submission.Obl.hs304_compact_source_germ_calculus.Poly.CutoffKernel
import Submission.Lib.HS304CoefficientSheaf.FiberStalk
import Mathlib.Topology.Sheaves.Abelian

set_option autoImplicit false

namespace Submission.Obl.hs304_compact_source_germ_calculus.Poly

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304CoefficientSheaf Submission.Lib.HS304SheafWitt

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

local instance cutoffSupportDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X

/-- The actual direct-image constant sheaf has zero stalks off a closed
subspace, via the accepted fiber-stalk comparison. -/
theorem subsetCoefficientSheaf_stalk_isZero (X : TopCat.{0}) [T2Space X]
    (A : Set X) (hA : IsClosed A) (x : X) (hx : x ∉ A) :
    IsZero (sheafStalk X (subsetCoefficientSheaf ℝ X A) x) := by
  let q : TopCat.of A ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  have hs : (q ⁻¹' {x}).Subsingleton := by
    intro a ha b hb
    exact Subtype.ext (ha.trans hb.symm)
  let e := fiberStalkIso ℝ ℝ q hA.isClosedMap_subtype_val x hs.isCompact
  have hz : IsZero (ModuleCat.of ℝ (LocallyConstant (q ⁻¹' {x}) ℝ)) := by
    rw [ModuleCat.isZero_iff_subsingleton]
    refine ⟨fun f g => LocallyConstant.ext fun y => ?_⟩
    have hy : (y.1.1 : X) = x := y.2
    exact False.elim (hx (hy ▸ y.1.2))
  exact hz.of_iso e

/-- A cutoff kernel has zero ordinary stalks off its closed support piece. -/
theorem cutoffCoefficientSheaf_stalk_isZero (X : TopCat.{0}) [T2Space X]
    (C U : Set X) (hC : IsClosed C) (x : X) (hx : x ∉ C) :
    IsZero (sheafStalk X (cutoffCoefficientSheaf X C U) x) := by
  let E := TopCat.Sheaf.forget (ModuleCat.{0} ℝ) X ⋙ TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℝ) x
  let r := subsetCoefficientRestriction ℝ X C (C \ U) Set.sdiff_subset
  have : Mono (E.map (kernel.ι r)) := inferInstance
  exact IsZero.of_mono (E.map (kernel.ι r)) (subsetCoefficientSheaf_stalk_isZero X C hC x hx)

/-- The single cutoff complex is supported in the same closed piece in
every cohomological degree, with one common support set. -/
theorem cutoffCoefficientComplex_stalk_isZero (X : TopCat.{0}) [T2Space X]
    (C U : Set X) (hC : IsClosed C) (x : X) (hx : x ∉ C) (r : ℤ) :
    IsZero (sheafStalk X (cohomologySheaf X (cutoffCoefficientComplex X C U) r) x) := by
  let E := TopCat.Sheaf.forget (ModuleCat.{0} ℝ) X ⋙ TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℝ) x
  have : DerivedCategory.Plus.IsGE (cutoffCoefficientComplex X C U) 0 := by
    dsimp [cutoffCoefficientComplex]
    infer_instance
  have : DerivedCategory.Plus.IsLE (cutoffCoefficientComplex X C U) 0 := by
    dsimp [cutoffCoefficientComplex]
    infer_instance
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · exact E.map_isZero (DerivedCategory.Plus.isZero_homology_of_isGE
      (cutoffCoefficientComplex X C U) 0 r hr)
  · let e : cohomologySheaf X (cutoffCoefficientComplex X C U) 0 ≅
        cutoffCoefficientSheaf X C U :=
      (DerivedCategory.homologyFunctor (RealSheaf X) 0).mapIso
        ((DerivedCategory.Plus.singleFunctorιIso (RealSheaf X) 0).app (cutoffCoefficientSheaf X C U)) ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso (RealSheaf X) 0).app
        (cutoffCoefficientSheaf X C U)
    exact (cutoffCoefficientSheaf_stalk_isZero X C U hC x hx).of_iso (E.mapIso e)
  · exact E.map_isZero (DerivedCategory.Plus.isZero_homology_of_isLE
      (cutoffCoefficientComplex X C U) 0 r hr)

end

end Submission.Obl.hs304_compact_source_germ_calculus.Poly
