import Submission.Obl.Mazur__normalized_finite_j_open_smooth.ProjectiveCoordinates
namespace Submission.Obl.Mazur__normalized_finite_j_open_smooth
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
open Submission.Lib.ModularCuspChart Submission.Lib.PrimeChartNormalization
open Submission.Lib.PrimeChartCompactification Submission.Lib.PrimeChartCompactification.ProjectiveLine
open Submission.Lib.FiniteProjectiveLineFiber
open scoped Polynomial
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] MvPolynomial.gradedAlgebra
abbrev polyToChart (p : ℕ) : BaseRing[X] →ₐ[BaseRing] chartAlgebra p :=
  (lineToChart p).comp reciprocalLineEquiv.toAlgHom
theorem polyToChart_X (p : ℕ) : polyToChart p Polynomial.X = parameter p :=
  congrArg (lineToChart p) (Polynomial.algEquivOfTranscendental_apply_X invJ invJ_transcendental)
theorem toLine_factor (p : ℕ) : ChartModel.toProjectiveLine p =
    Spec.map (CommRingCat.ofHom (polyToChart p).toRingHom) ≫ affineChart BaseRing := by
  change (Spec.map _ ≫ Spec.map _) ≫ _ = Spec.map _ ≫ _
  rw [← Spec.map_comp]
  rfl
theorem toLine_over_base (p : ℕ) :
    ChartModel.toProjectiveLine p ≫ structureMap BaseRing = (chart p).hom := by
  rw [toLine_factor, Category.assoc, affineChart_structureMap, ← Spec.map_comp]
  exact congrArg Spec.map <| CommRingCat.hom_ext <| RingHom.ext <| (polyToChart p).commutes
abbrev overlapOpen (p : ℕ) := ChartModel.toProjectiveLine p ⁻¹ᵁ coordOpen BaseRing 0
abbrev overlapAlgebra (p : ℕ) := Γ((chart p).left, overlapOpen p)
scoped instance chartOpenScalars (p : ℕ) (W : (chart p).left.Opens) :
    Algebra (chartAlgebra p) Γ((chart p).left,W) :=
  StructureSheaf.openAlgebra (chartAlgebra p) (.op W)
private theorem spec_preimage_basic {A B : CommRingCat} (g : A ⟶ B) (a : A) :
    Spec.map g ⁻¹ᵁ PrimeSpectrum.basicOpen a = PrimeSpectrum.basicOpen (g a) :=
  PrimeSpectrum.comap_basicOpen g.hom a
theorem overlapOpen_eq (p : ℕ) :
    overlapOpen p = PrimeSpectrum.basicOpen (parameter p) := by
  delta overlapOpen
  rw [toLine_factor, Scheme.Hom.comp_preimage]
  change Spec.map _ ⁻¹ᵁ ((Spec.map _ ≫ Proj.awayι _ _ _ _) ⁻¹ᵁ _) = _
  rw [Scheme.Hom.comp_preimage, Proj.awayι_preimage_basicOpen _ (coordMem BaseRing 1)
    zero_lt_one (coordMem BaseRing 0) zero_lt_one]
  rw [spec_preimage_basic, spec_preimage_basic]
  exact congrArg PrimeSpectrum.basicOpen <| (congrArg (polyToChart p)
    (reciprocalLineEquiv_ratio BaseRing)).trans (polyToChart_X p)
theorem localization_overlap (p : ℕ) : IsLocalization.Away (parameter p) (overlapAlgebra p) := by
  delta overlapAlgebra
  rw [overlapOpen_eq]
  exact StructureSheaf.IsLocalization.to_basicOpen (chartAlgebra p) (parameter p)
private abbrev tSectionMap (p : ℕ) :=
  (polyToChart p).toRingHom.comp (coordSectionsEquiv BaseRing (affineEquiv BaseRing)).toRingHom
private theorem tSectionMap_factor (p : ℕ) :
    ChartModel.toProjectiveLine p =
      Spec.map (CommRingCat.ofHom (tSectionMap p)) ≫ (coordAffine BaseRing 1).fromSpec := by
  rw [toLine_factor]
  change _ = Spec.map (CommRingCat.ofHom (coordSectionsEquiv BaseRing (affineEquiv BaseRing)).toRingHom ≫
    CommRingCat.ofHom (polyToChart p).toRingHom) ≫ _
  rw [Spec.map_comp, Category.assoc, coordSectionsEquiv_fromSpec]
  rfl
private theorem pull_from_affine {Y : Scheme} {U : Y.Opens} (hU : IsAffineOpen U)
    {A : CommRingCat} (g : Γ(Y,U) ⟶ A) (W : (Spec A).Opens)
    (e : W ≤ (Spec.map g ≫ hU.fromSpec) ⁻¹ᵁ U) :
    (Spec.map g ≫ hU.fromSpec).appLE U W e =
      g ≫ CommRingCat.ofHom (algebraMap A Γ(Spec A, W)) := by
  rw [Scheme.Hom.comp_appLE, hU.fromSpec_app_self, Category.assoc, Scheme.Hom.map_appLE]
  delta Scheme.Hom.appLE
  rw [← Category.assoc]
  change ((Scheme.ΓSpecIso _).inv ≫ (Spec.map g).appTop) ≫ _ = _
  rw [← Scheme.ΓSpecIso_inv_naturality, Category.assoc]
  rfl
private theorem image_in_reciprocal (p : ℕ) :
    ChartModel.toProjectiveLine p ⁻¹ᵁ coordOpen BaseRing 1 = ⊤ := by
  rw [tSectionMap_factor, Scheme.Hom.comp_preimage, IsAffineOpen.fromSpec_preimage_self,
    Scheme.Hom.preimage_top]
private theorem tSection_pull (p : ℕ) (W : (chart p).left.Opens)
    (e : W ≤ ChartModel.toProjectiveLine p ⁻¹ᵁ coordOpen BaseRing 1) :
    (ChartModel.toProjectiveLine p).appLE _ W e (coordSection BaseRing 1 0) =
      algebraMap (chartAlgebra p) Γ((chart p).left, W) (parameter p) := by
  revert e
  rw [tSectionMap_factor]
  intro e
  rw [pull_from_affine]
  change algebraMap _ _ (polyToChart p (coordSectionsEquiv _ _ _)) = _
  rw [coordSectionsEquiv_apply, reciprocalLineEquiv_ratio, polyToChart_X]
theorem jSection_mul_parameter (p : ℕ) :
    (ChartModel.toProjectiveLine p).app (coordOpen BaseRing 0) (coordSection BaseRing 0 1) *
      algebraMap (chartAlgebra p) (overlapAlgebra p) (parameter p) = 1 := by
  let f := ChartModel.toProjectiveLine p
  let U := coordOpen BaseRing 0
  let V := coordOpen BaseRing 1
  have e : overlapOpen p ≤ f ⁻¹ᵁ V := by rw [show f ⁻¹ᵁ V = ⊤ from image_in_reciprocal p]; exact le_top
  have ei : overlapOpen p ≤ f ⁻¹ᵁ (U ⊓ V) := by rw [f.preimage_inf]; exact le_inf le_rfl e
  have hr := congrArg (f.appLE _ _ ei)
    (reciprocal_ratioSections (coordMem BaseRing 0) (coordMem BaseRing 1))
  rw [map_mul, map_one] at hr
  convert hr using 1
  congr 1
  · exact congrArg (fun u : Γ(Proj (grading BaseRing),U) ⟶ _ => u (coordSection BaseRing 0 1))
      ((f.map_appLE ei (homOfLE (inf_le_left : U ⊓ V ≤ U)).op).trans f.app_eq_appLE.symm).symm
  · rw [← tSection_pull p _ e]
    exact congrArg (fun u : Γ(Proj (grading BaseRing),V) ⟶ _ => u (coordSection BaseRing 1 0))
      (f.map_appLE ei (homOfLE (inf_le_right : U ⊓ V ≤ V)).op).symm
end
end Submission.Obl.Mazur__normalized_finite_j_open_smooth
