import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.ChartSections
import Mathlib.Algebra.Category.Ring.Constructions
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FrameSections
open AlgebraicGeometry CategoryTheory Limits Opposite
open Submission.Lib.FiniteProjectiveLineFiber
open scoped TensorProduct
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {X Y : Scheme.{u}} (p : X ⟶ Spec (.of R)) (q : Y ⟶ Spec (.of S)) (f : Y ⟶ X)
abbrev baseMap (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :=
  Spec.map (CommRingCat.ofHom (algebraMap R S))
theorem scalar_square (w : f ≫ p = q ≫ baseMap R S) (U : X.Opens) :
    letI := openScalars p U
    letI := openScalars q (f ⁻¹ᵁ U)
    (f.app U).hom.comp (algebraMap R Γ(X,U)) =
      (algebraMap S Γ(Y,f ⁻¹ᵁ U)).comp (algebraMap R S) := by
  suffices h : (Scheme.ΓSpecIso (.of R)).inv ≫ p.appTop ≫ X.presheaf.map (homOfLE le_top).op ≫ f.app U =
    CommRingCat.ofHom (algebraMap R S) ≫ (Scheme.ΓSpecIso (.of S)).inv ≫ q.appTop ≫
      Y.presheaf.map (homOfLE le_top).op from congrArg CommRingCat.Hom.hom h
  rw [f.naturality, ← Category.assoc p.appTop, ← Scheme.Hom.comp_appTop, w,
    Scheme.Hom.comp_appTop, Category.assoc, Scheme.ΓSpecIso_inv_naturality_assoc]
  rfl
theorem preimage_affine_of_square (H : IsPullback f q p (baseMap R S)) {U : X.Opens}
    (hU : IsAffineOpen U) : IsAffineOpen (f ⁻¹ᵁ U) := by
  have : IsAffineHom f := MorphismProperty.of_isPullback H.flip inferInstance
  exact hU.preimage f
theorem ringSquare (H : IsPullback f q p (baseMap R S)) {U : X.Opens} (hU : IsAffineOpen U) :
    letI := openScalars p U
    letI := openScalars q (f ⁻¹ᵁ U)
    IsPushout (CommRingCat.ofHom (algebraMap R S)) (CommRingCat.ofHom (algebraMap R Γ(X,U)))
      (CommRingCat.ofHom (algebraMap S Γ(Y,f ⁻¹ᵁ U))) (f.app U) := by
  let := openScalars p U
  let := openScalars q (f ⁻¹ᵁ U)
  let hV := preimage_affine_of_square p q f H hU
  have hs : IsPullback (Spec.map (f.app U)) hV.fromSpec hU.fromSpec f := by
    apply IsOpenImmersion.isPullback
    · simpa only [Scheme.Hom.app_eq_appLE] using (IsAffineOpen.SpecMap_appLE_fromSpec f hU hV le_rfl).symm
    · simp
  have hb := hs.paste_vert H
  rw [fromSpec_over_base q hV,fromSpec_over_base p hU] at hb
  apply IsPullback.unop
  exact IsPullback.of_map_of_faithful Scheme.Spec hb
abbrev pullSectionScalars (e : Frames X) (U : X.Opens) :
    Module R (sections (pullFrames f e) (f ⁻¹ᵁ U)) :=
  letI := sectionScalars q (pullFrames f e) (f ⁻¹ᵁ U)
  Module.compHom _ (algebraMap R S)
def sectionMapOver (w : f ≫ p = q ≫ baseMap R S) (e : Frames X) (U : X.Opens) :
    letI := sectionScalars p e U
    letI := pullSectionScalars (R := R) q f e U
    sections e U →ₗ[R] sections (pullFrames f e) (f ⁻¹ᵁ U) := by
  let := openScalars p U
  let := openScalars q (f ⁻¹ᵁ U)
  let := sectionScalars p e U
  let := pullSectionScalars (R := R) q f e U
  refine { (pullSections f e U).toAddHom with map_smul' := fun r x => ?_ }
  exact ((pullSections f e U).map_smulₛₗ (algebraMap R Γ(X,U) r) x).trans
    (congrArg (· • (pullSections f e U x)) (DFunLike.congr_fun (scalar_square p q f w U) r))
/-- Actual pullback on a relative affine chart, as scalar extension over
the coefficient ring of the family. -/
theorem isBaseChange_sectionMapOver (H : IsPullback f q p (baseMap R S)) (e : Frames X)
    {U : X.Opens} (hU : IsAffineOpen U) :
    letI := sectionScalars p e U
    letI := sectionScalars q (pullFrames f e) (f ⁻¹ᵁ U)
    letI := pullSectionScalars (R := R) q f e U
    letI : IsScalarTower R S (sections (pullFrames f e) (f ⁻¹ᵁ U)) := IsScalarTower.of_compHom ..
    IsBaseChange S (sectionMapOver p q f H.w e U) := by
  let A := Γ(X,U)
  let B := Γ(Y,f ⁻¹ᵁ U)
  let M := sections e U
  let N := sections (pullFrames f e) (f ⁻¹ᵁ U)
  let := openScalars p U
  let := openScalars q (f ⁻¹ᵁ U)
  let : Algebra A B := (f.app U).hom.toAlgebra
  let : Algebra R B := ((algebraMap S B).comp (algebraMap R S)).toAlgebra
  have : IsScalarTower R S B := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' (scalar_square p q f H.w U).symm
  have : Algebra.IsPushout R S A B := CommRingCat.isPushout_iff_isPushout.mp (ringSquare p q f H hU)
  let := sectionScalars p e U
  let := sectionScalars q (pullFrames f e) (f ⁻¹ᵁ U)
  let := pullSectionScalars (R := R) q f e U
  let : Module A N := Module.compHom N (f.app U).hom
  have : IsScalarTower R S N := IsScalarTower.of_compHom ..
  have : IsScalarTower S B N := IsScalarTower.of_compHom ..
  have : IsScalarTower A B N := IsScalarTower.of_compHom ..
  have : IsScalarTower R A M := IsScalarTower.of_compHom ..
  have hM := isBaseChange_affine_open f e hU (preimage_affine_of_square p q f H hU)
  let b := (Algebra.IsPushout.cancelBaseChange R S A B M).symm.trans (hM.equiv.restrictScalars S)
  apply IsBaseChange.of_equiv b
  intro x
  change hM.equiv ((Algebra.IsPushout.cancelBaseChange R S A B M).symm (1 ⊗ₜ x)) = _
  rw [Algebra.IsPushout.cancelBaseChange_symm_tmul, map_one, hM.equiv_tmul, one_smul]
  rfl
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FrameSections
