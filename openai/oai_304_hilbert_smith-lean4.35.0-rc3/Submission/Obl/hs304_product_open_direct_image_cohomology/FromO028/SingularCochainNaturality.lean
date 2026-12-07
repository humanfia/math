-- Adapted from this LOT tree, obligation o028, session x0078,
-- commit 348055ded2c6bb7dd9cdf11a725c021de8f7047a.
-- Original file: Submission/Obl/hs304_fixed_lattice_characters/SingularCochainNaturality.lean.
-- Original provenance comments are retained below.
import Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028.SingularCochainPresheaf
import Submission.Lib.HS304Transgression.CochainComparison
import Submission.Obl.hs304_relative_dress_fiber_model.HomologyTools

/-! Naturality of the accepted literal cochain/chain dual comparison. -/

namespace Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

namespace SingularCochainSheaf

open Submission.Lib.HS304Transgression
open Submission.Lib.HS304Transgression.CupProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section

variable (K : Type) [Field K]

/-- The accepted evaluation comparison respects the actual induced maps,
as follows by evaluating the native chain map on each basis simplex. -/
theorem cochainComplexIso_naturality {X Y : SSet.{0}} (f : X ⟶ Y) :
    FieldCohomology.dualComplexMap K (SSet.chainComplexMap f (ModuleCat.of K K)) ≫
        (cochainComplexIso K X).hom =
      (cochainComplexIso K Y).hom ≫ (SingularSheaf.cochainFunctor K).map f.op := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  change Module.Dual K (Chains K Y n) at φ
  funext σ
  change φ (((SSet.chainComplexMap f (ModuleCat.of K K)).f n).hom (basisChain K X σ)) =
    φ (basisChain K Y (f.app (op ⦋n⦌) σ))
  exact congrArg φ (ConcreteCategory.congr_hom
    (SSet.ι_chainComplexMap_f X Y f (ModuleCat.of K K) σ) 1)

/-- Literal cochain pullback is a quasi-isomorphism exactly when the
corresponding native chain map is one. -/
theorem cochainPullback_quasiIso_iff {X Y : SSet.{0}} (f : X ⟶ Y) :
    QuasiIso ((SingularSheaf.cochainFunctor K).map f.op) ↔
      QuasiIso (SSet.chainComplexMap f (ModuleCat.of K K)) := by
  let e : Arrow.mk (FieldCohomology.dualComplexMap K
        (SSet.chainComplexMap f (ModuleCat.of K K))) ≅
      Arrow.mk ((SingularSheaf.cochainFunctor K).map f.op) :=
    Arrow.isoMk (cochainComplexIso K Y) (cochainComplexIso K X)
      (cochainComplexIso_naturality K f).symm
  rw [← quasiIso_iff_of_arrow_mk_iso _ _ e]
  simp only [quasiIso_iff]
  exact forall_congr' (fun n => FieldCohomology.dualComplexMap_quasiIsoAt_iff K _ n)

/-- The actual native cochain pullback of a continuous map. -/
abbrev nativeCochainPullback {X Y : TopCat.{0}} (f : X ⟶ Y) :
    cochainComplex K (TopCat.toSSet.obj Y) ⟶ cochainComplex K (TopCat.toSSet.obj X) :=
  (SingularSheaf.cochainFunctor K).map (TopCat.toSSet.map f).op

/-- A homotopy equivalence acts by a quasi-isomorphism on literal
cochains. The homology input is imported from accepted o094. -/
theorem nativeCochainPullback_quasiIso_of_homotopyEquiv
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) :
    QuasiIso (nativeCochainPullback K (TopCat.ofHom e.toFun)) := by
  apply (cochainPullback_quasiIso_iff K _).mpr
  constructor
  intro n
  apply (quasiIsoAt_iff_isIso_homologyMap _ _).mpr
  exact Submission.Obl.hs304_relative_dress_fiber_model.singularHomology_isIso_of_homotopyEquiv
    (ModuleCat.of K K) n e

end

end SingularCochainSheaf

end Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028
