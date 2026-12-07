-- Adapted from this LOT tree, obligation o028, session x0078,
-- commit 348055ded2c6bb7dd9cdf11a725c021de8f7047a.
-- Original file: Submission/Obl/hs304_fixed_lattice_characters/SingularCochainGlobalComparison.lean.
-- Original provenance comments are retained below.
import Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028.SingularCochainKernel
import Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028.SingularCochainFlasque
import Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028.EpiKernelQuasiIso

/-! The actual global singular-cochain sheafification map is a quasi-isomorphism. -/

namespace Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028

namespace SingularCochainSheaf

open Submission.Lib.HS304Transgression.CupProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section

variable (R : Type) [CommRing R] (X : TopCat.{0})

abbrev presheafGlobalSections : TopCat.Presheaf (ModuleCat.{0} R) X ⥤ ModuleCat.{0} R :=
  (evaluation (Opens X)ᵒᵖ (ModuleCat.{0} R)).obj (op ⊤)

scoped instance presheafGlobalSections_additive : (presheafGlobalSections R X).Additive where
  map_add := rfl

/-- Ordinary global singular cochains, obtained from the actual complex of presheaves. -/
def globalPresheafComplex : CochainComplex (ModuleCat.{0} R) ℕ :=
  ((presheafGlobalSections R X).mapHomologicalComplex (.up ℕ)).obj (presheafComplex R X)

/-- Global sections of the actual degreewise sheafification of singular cochains. -/
def globalSheafComplex : CochainComplex (ModuleCat.{0} R) ℕ :=
  ((moduleSheafification R X ⋙ TopCat.Sheaf.forget (ModuleCat.{0} R) X ⋙
      presheafGlobalSections R X).mapHomologicalComplex (.up ℕ)).obj (presheafComplex R X)

/-- The actual chosen sheafification unit on global cochains, as a cochain map. -/
def globalComparisonMap : globalPresheafComplex R X ⟶ globalSheafComplex R X where
  f n := (CategoryTheory.toSheafify (Opens.grothendieckTopology X)
    ((presheafComplex R X).X n)).app (op ⊤)
  comm' i j _ := by
    exact congrArg (fun η => η.app (op ⊤))
      ((moduleSheafificationUnit R X).naturality ((presheafComplex R X).d i j)).symm

theorem globalComparisonMap_f (n : ℕ) :
    (globalComparisonMap R X).f n =
      (CategoryTheory.toSheafify (Opens.grothendieckTopology X) (presheaf R X n)).app (op ⊤) := rfl

theorem globalPresheafComplex_d_apply (n : ℕ)
    (c : (globalPresheafComplex R X).X n) :
    (globalPresheafComplex R X).d n (n + 1) c =
      Submission.Lib.HS304Transgression.CupProduct.differential R
        (TopCat.toSSet.obj (TopCat.of (⊤ : Opens X))) c := by
  have hd : (presheafComplex R X).d n (n + 1) = differential R X n :=
    CochainComplex.of_d (presheaf R X) (differential R X) n
  change (((presheafComplex R X).d n (n + 1)).app (op ⊤)) c = _
  calc
    _ = ((differential R X n).app (op ⊤)) c :=
      congrArg (fun η : presheaf R X n ⟶ presheaf R X (n + 1) => η.app (op ⊤) c) hd
    _ = _ := (differential_eq_objD R _ c).symm

/-- The global sheafification comparison computes the same cohomology as
ordinary singular cochains. Its kernel primitives retain local vanishing. -/
theorem globalComparisonMap_quasiIso [RegularSpace X] [ParacompactSpace X]
    [DivisibleBy R ℤ] : QuasiIso (globalComparisonMap R X) := by
  apply quasiIso_of_surjective_of_kernel_primitives (globalComparisonMap R X)
  · intro n
    exact sheafification_unit_global_surjective R X n
  · intro c hc hdc
    exact locallyZero_zero_cocycle_eq_zero R (TopCat.of (⊤ : Opens X)) c
      ((sheafification_unit_global_eq_zero_iff R X 0 c).mp hc)
      ((globalPresheafComplex_d_apply R X 0 c).symm.trans hdc)
  · intro n c hc hdc
    obtain ⟨b, hdb, hb⟩ := locallyZero_cocycle_has_locallyZero_primitive R
      (TopCat.of (⊤ : Opens X)) n c
      ((sheafification_unit_global_eq_zero_iff R X (n + 1) c).mp hc)
      ((globalPresheafComplex_d_apply R X (n + 1) c).symm.trans hdc)
    exact ⟨b, (sheafification_unit_global_eq_zero_iff R X n b).mpr hb,
      (globalPresheafComplex_d_apply R X n b).trans hdb⟩

theorem globalComparisonMap_quasiIso_of_metrizable
    [TopologicalSpace.MetrizableSpace X] [DivisibleBy R ℤ] :
    QuasiIso (globalComparisonMap R X) := by
  letI := TopologicalSpace.metrizableSpaceMetric X
  exact globalComparisonMap_quasiIso R X

variable (K : Type) [Field K]

/-- Evaluation of the presheaf complex is the accepted literal singular
cochain complex of the top open subspace. -/
def globalPresheafComplexIso :
    cochainComplex K (TopCat.toSSet.obj (TopCat.of (⊤ : Opens X))) ≅
      globalPresheafComplex K X := by
  refine HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) ?_
  intro i j hij
  change i + 1 = j at hij
  subst j
  change (𝟙 _) ≫ (globalPresheafComplex K X).d i (i + 1) =
    (cochainComplex K (TopCat.toSSet.obj (TopCat.of (⊤ : Opens X)))).d i (i + 1) ≫ 𝟙 _
  simp only [Category.id_comp, Category.comp_id]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  have hd : (cochainComplex K (TopCat.toSSet.obj (TopCat.of (⊤ : Opens X)))).d i (i + 1) =
      AlgebraicTopology.AlternatingCofaceMapComplex.objD
        (cosimplicialCochains K (TopCat.toSSet.obj (TopCat.of (⊤ : Opens X)))) i := by
    dsimp only [cochainComplex, AlgebraicTopology.AlternatingCofaceMapComplex.obj]
    exact CochainComplex.of_d _ _ i
  exact (globalPresheafComplex_d_apply K X i c).trans
    ((differential_eq_objD K _ c).trans
      (congrArg (fun f => f c) hd).symm)

/-- The comparison starts from the accepted literal singular cochains of
the space itself, using the canonical top-open homeomorphism. -/
def nativeGlobalComparisonMap : cochainComplex K (TopCat.toSSet.obj X) ⟶ globalSheafComplex K X :=
  ((SingularSheaf.cochainFunctor K).mapIso
      (TopCat.toSSet.mapIso (Opens.inclusionTopIso X)).op).hom ≫
    (globalPresheafComplexIso X K).hom ≫ globalComparisonMap K X

theorem nativeGlobalComparisonMap_quasiIso [TopologicalSpace.MetrizableSpace X]
    [DivisibleBy K ℤ] : QuasiIso (nativeGlobalComparisonMap X K) := by
  have := globalComparisonMap_quasiIso_of_metrizable K X
  exact inferInstanceAs (QuasiIso (_ ≫ _ ≫ globalComparisonMap K X))

end

end SingularCochainSheaf

end Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028
