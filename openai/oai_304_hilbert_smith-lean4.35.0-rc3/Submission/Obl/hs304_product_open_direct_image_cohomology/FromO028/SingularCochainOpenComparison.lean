-- Adapted from this LOT tree, obligation o028, session x0078,
-- commit 348055ded2c6bb7dd9cdf11a725c021de8f7047a.
-- Original file: Submission/Obl/hs304_fixed_lattice_characters/SingularCochainOpenComparison.lean.
-- Original provenance comments are retained below.
import Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028.SingularCochainGlobalComparison
import Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028.PresheafLocalQuasiIso
import Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028.SingularCochainNaturality

/-! The actual ambient sheafification unit computes singular cochains on every open. -/

namespace Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028

namespace SingularCochainSheaf

open Submission.Lib.HS304Transgression.CupProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section

variable (R : Type) [CommRing R] (X : TopCat.{0}) (U : Opens X)

def openGlobalPresheafComplex : CochainComplex (ModuleCat.{0} R) ℕ :=
  ((presheafSectionsFunctor R X U).mapHomologicalComplex (.up ℕ)).obj (presheafComplex R X)

def openGlobalSheafComplex : CochainComplex (ModuleCat.{0} R) ℕ :=
  ((moduleSheafification R X ⋙ TopCat.Sheaf.forget (ModuleCat.{0} R) X ⋙
      presheafSectionsFunctor R X U).mapHomologicalComplex (.up ℕ)).obj (presheafComplex R X)

/-- This uses the ambient sheafification unit evaluated on exactly `U`. -/
def openGlobalComparisonMap :
    openGlobalPresheafComplex R X U ⟶ openGlobalSheafComplex R X U where
  f n := (CategoryTheory.toSheafify (Opens.grothendieckTopology X)
    ((presheafComplex R X).X n)).app (op U)
  comm' i j _ := congrArg (fun η => η.app (op U))
    ((moduleSheafificationUnit R X).naturality ((presheafComplex R X).d i j)).symm

theorem openGlobalPresheafComplex_d_apply (n : ℕ)
    (c : (openGlobalPresheafComplex R X U).X n) :
    (openGlobalPresheafComplex R X U).d n (n + 1) c =
      Submission.Lib.HS304Transgression.CupProduct.differential R
        (TopCat.toSSet.obj (TopCat.of U)) c := by
  have hd : (presheafComplex R X).d n (n + 1) = differential R X n :=
    CochainComplex.of_d (presheaf R X) (differential R X) n
  change (((presheafComplex R X).d n (n + 1)).app (op U)) c = _
  calc
    _ = ((differential R X n).app (op U)) c :=
      congrArg (fun f : presheaf R X n ⟶ presheaf R X (n + 1) => f.app (op U) c) hd
    _ = _ := (differential_eq_objD R _ c).symm

/-- The ambient sheafification-unit comparison is a quasi-isomorphism on
every open of a metrizable space. -/
theorem openGlobalComparisonMap_quasiIso
    [TopologicalSpace.MetrizableSpace X] [DivisibleBy R ℤ] :
    QuasiIso (openGlobalComparisonMap R X U) := by
  letI := TopologicalSpace.metrizableSpaceMetric X
  apply quasiIso_of_surjective_of_kernel_primitives (openGlobalComparisonMap R X U)
  · intro n
    exact sheafification_unit_open_surjective R X U n
  · intro c hc hdc
    exact locallyZero_zero_cocycle_eq_zero R (TopCat.of U) c
      ((sheafification_unit_open_eq_zero_iff R X U 0 c).mp hc)
      ((openGlobalPresheafComplex_d_apply R X U 0 c).symm.trans hdc)
  · intro n c hc hdc
    obtain ⟨b, hdb, hb⟩ := locallyZero_cocycle_has_locallyZero_primitive R (TopCat.of U) n c
      ((sheafification_unit_open_eq_zero_iff R X U (n + 1) c).mp hc)
      ((openGlobalPresheafComplex_d_apply R X U (n + 1) c).symm.trans hdc)
    exact ⟨b, (sheafification_unit_open_eq_zero_iff R X U n b).mpr hb,
      (openGlobalPresheafComplex_d_apply R X U n b).trans hdb⟩

variable (K : Type) [Field K]

/-- Evaluation on `U` already has the literal singular-cochain modules
of `U` as its terms; the specified differentials agree as well. -/
def openGlobalPresheafComplexIso : cochainComplex K (TopCat.toSSet.obj (TopCat.of U)) ≅
    openGlobalPresheafComplex K X U := by
  refine HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) ?_
  intro i j hij
  change i + 1 = j at hij
  subst j
  change (𝟙 _) ≫ (openGlobalPresheafComplex K X U).d i (i + 1) =
    (cochainComplex K (TopCat.toSSet.obj (TopCat.of U))).d i (i + 1) ≫ 𝟙 _
  simp only [Category.id_comp, Category.comp_id]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  have hd : (cochainComplex K (TopCat.toSSet.obj (TopCat.of U))).d i (i + 1) =
      AlgebraicTopology.AlternatingCofaceMapComplex.objD
        (cosimplicialCochains K (TopCat.toSSet.obj (TopCat.of U))) i := by
    dsimp only [cochainComplex, AlgebraicTopology.AlternatingCofaceMapComplex.obj]
    exact CochainComplex.of_d _ _ i
  exact (openGlobalPresheafComplex_d_apply K X U i c).trans
    ((differential_eq_objD K _ c).trans (congrArg (fun f => f c) hd).symm)

def openNativeGlobalComparisonMap :
    cochainComplex K (TopCat.toSSet.obj (TopCat.of U)) ⟶ openGlobalSheafComplex K X U :=
  (openGlobalPresheafComplexIso X U K).hom ≫ openGlobalComparisonMap K X U

theorem openNativeGlobalComparisonMap_f (n : ℕ) :
    (openNativeGlobalComparisonMap X U K).f n =
      (CategoryTheory.toSheafify (Opens.grothendieckTopology X) (presheaf K X n)).app (op U) := by
  change (𝟙 _) ≫ (CategoryTheory.toSheafify (Opens.grothendieckTopology X)
    (presheaf K X n)).app (op U) = _
  exact Category.id_comp _

theorem openNativeGlobalComparisonMap_quasiIso
    [TopologicalSpace.MetrizableSpace X] [DivisibleBy K ℤ] :
    QuasiIso (openNativeGlobalComparisonMap X U K) := by
  have := openGlobalComparisonMap_quasiIso K X U
  exact inferInstanceAs (QuasiIso (_ ≫ openGlobalComparisonMap K X U))

end

end SingularCochainSheaf

end Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028
