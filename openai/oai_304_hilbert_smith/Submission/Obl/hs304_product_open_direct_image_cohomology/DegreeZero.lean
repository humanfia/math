import Submission.Obl.hs304_product_open_direct_image_cohomology.DerivedZero
import Submission.Obl.hs304_product_open_direct_image_cohomology.SingularZero
import Submission.Obl.hs304_product_open_direct_image_cohomology.ConstantCoefficients
import Submission.Lib.HS304SheafWitt
import Submission.Lib.HS304TestTopology.CompactProductSheaf
import Submission.Lib.HS304SimplicialFibreGeometry.ContractibleBasis
import Submission.Lib.HS304SimplicialFibreGeometry.FibreFiniteHomology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_product_open_direct_image_cohomology

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CoefficientSheaf
open Submission.Lib.HS304TestTopology Submission.Lib.HS304Transgression
open Submission.Lib.HS304SimplicialLocalProducts

noncomputable section

/-- The product projection, with the base as the first coordinate. -/
def productProjection (V F : TopCat.{0}) : TopCat.of (V × F) ⟶ V :=
  TopCat.ofHom ⟨Prod.fst, continuous_fst⟩

/-- The preimage of a base open set, with the fibre written first. -/
def firstProjectionSectionHomeomorph (V F : TopCat.{0}) (O : Opens V) :
    {p : V × F | p.1 ∈ O} ≃ₜ F × O where
  toFun p := (p.1.2, ⟨p.1.1, p.2⟩)
  invFun p := ⟨(p.2.1, p.1), p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The ordinary direct image of constant functions under a compact product projection. -/
def productProjectionLocallyConstantIso (V F : TopCat.{0}) [CompactSpace F] :
    locallyConstantPushforward ℝ ℝ (productProjection V F) ≅
      locallyConstantModuleSheaf ℝ (LocallyConstant F ℝ) V := by
  let e (O : Opens V) : LocallyConstant {p : V × F | p.1 ∈ O} ℝ ≃ₗ[ℝ]
      LocallyConstant O (LocallyConstant F ℝ) :=
    (locallyConstantComapLinearEquiv ℝ ℝ
      (firstProjectionSectionHomeomorph V F O).symm).trans
        (compactProductCurryLinearEquiv ℝ)
  let eta : (locallyConstantPushforward ℝ ℝ (productProjection V F)).obj ≅
      (locallyConstantModuleSheaf ℝ (LocallyConstant F ℝ) V).obj :=
    NatIso.ofComponents (fun O => (e O.unop).toModuleIso) (by
      intro O P i
      ext f
      rfl)
  exact (fullyFaithfulSheafToPresheaf
    (Opens.grothendieckTopology V) (ModuleCat.{0} ℝ)).preimageIso eta

local instance degreeZeroDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X

local instance degreeZeroPushforwardAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f).Additive where
  map_add := by intros; rfl

/-- The degree-zero product comparison with the exact singular cohomology
coefficient occurring in the frozen obligation. -/
def productProjectionDegreeZeroIso (V F : TopCat.{0})
    [CompactSpace F] [LocallyPathConnectedSpace F] :
    cohomologySheaf V ((derivedPush (productProjection V F)).obj
      (realConstantComplex (TopCat.of (V × F)))) 0 ≅
      (constantSheaf (Opens.grothendieckTopology V) (ModuleCat.{0} ℝ)).obj
        ((CupProduct.cochainComplex ℝ (TopCat.toSSet.obj F)).homology 0) :=
  derivedSingleZeroIso (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ)
      (productProjection V F)) (realConstant (TopCat.of (V × F))) ≪≫
    (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) (productProjection V F)).mapIso
      (constantCoefficientsIso ℝ (ModuleCat.of ℝ ℝ) (TopCat.of (V × F))) ≪≫
    productProjectionLocallyConstantIso V F ≪≫
    (constantCoefficientsIso ℝ (ModuleCat.of ℝ (LocallyConstant F ℝ)) V).symm ≪≫
    (constantSheaf (Opens.grothendieckTopology V) (ModuleCat.{0} ℝ)).mapIso
      (singularCochainHomologyZeroIso ℝ F).symm

/-- Finite coefficient realizations inherit local path-connectedness from the
already established contractible neighbourhood basis of a constant-map fibre. -/
theorem realizationLocallyPathConnected (m : ℕ) (L : PreAbstractSimplicialComplex (Fin m)) :
    LocallyPathConnectedSpace (realization L) := by
  letI := Submission.Lib.HS304SimplicialFibreGeometry.FibreNerve.stronglyLocallyContractible_fibre
    (fun _ : Fin m => ()) L
    Submission.Lib.HS304SimplicialFibreGeometry.FibreNerve.pointFaceInterior
  exact (Submission.Lib.HS304SimplicialFibreGeometry.FibreNerve.realizationConstantFibreHomeomorph
    L).symm.locallyPathConnectedSpace

/-- Degree zero of a finite-simplicial product projection is constant. -/
def finiteProductProjectionDegreeZeroIso (V : TopCat.{0}) (m : ℕ)
    (L : PreAbstractSimplicialComplex (Fin m)) :
    cohomologySheaf V ((derivedPush
      (productProjection V (TopCat.of (realization L)))).obj
        (realConstantComplex (TopCat.of (V × realization L)))) 0 ≅
      (constantSheaf (Opens.grothendieckTopology V) (ModuleCat.{0} ℝ)).obj
        ((CupProduct.cochainComplex ℝ
          (TopCat.toSSet.obj (TopCat.of (realization L)))).homology 0) := by
  letI : CompactSpace (realization L) := isCompact_iff_compactSpace.mp (isClosed_realization L).isCompact
  letI := realizationLocallyPathConnected m L
  exact productProjectionDegreeZeroIso V (TopCat.of (realization L))

end

end Submission.Obl.hs304_product_open_direct_image_cohomology
