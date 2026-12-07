import Submission.Lib.HeckeChartTrace.Descent
import Submission.Lib.PointedAlbanese
/-! Adapted from the merged o035 branch x0178, ConstantKummer.lean.
defects of two lifts detects equality of rational cokernel classes. -/
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ConstantDescent
open AlgebraicGeometry CategoryTheory MonObj GrpObj
open Submission.Lib.HeckeChartTrace
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {S : Scheme.{u}} {K L : Type u} [Field K] [Field L] [Algebra K L]
variable (s : Spec (.of K) ⟶ S) {A B : Grp (Over S)} (f : A ⟶ B)
theorem conjugation_extension (σ : Gal(L/K)) :
    conjugation s σ ≫ extensionMap s L = extensionMap s L := by
  apply Over.OverMorphism.ext
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp, Spec.map_inj]
  exact CommRingCat.hom_ext (RingHom.ext σ.commutes)
private theorem conjugation_mul (σ τ : Gal(L/K)) :
    conjugation s (σ*τ) = conjugation s σ ≫ conjugation s τ := by
  apply Over.OverMorphism.ext
  change Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp]
  rfl
theorem field_base_epi (K L : Type u) [Field K] [Field L] [Algebra K L] :
    Epi (Spec.map (CommRingCat.ofHom (algebraMap K L))) := by
  have hf := (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap K L))).mpr
    (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
  have := hf.1
  have := hf.2
  exact Flat.epi_of_flat_of_surjective _
/-- The kernel on points over a chosen extension. -/
abbrev pointKernel (L : Type u) [Field L] [Algebra K L] := (IsMonHom.monoidHom f.hom.hom (geometricDomain s L)).ker
variable [IsCommMonObj A.X] [IsCommMonObj B.X]
private def pointDefect {y : Over.mk s ⟶ B.X} (x : geometricDomain s L ⟶ A.X)
    (h : x ≫ f.hom.hom = extensionMap s L ≫ y) (σ : Gal(L/K)) : pointKernel s f L :=
  ⟨(conjugation s σ ≫ x) / x, by
    change ((conjugation s σ ≫ x) / x) ≫ f.hom.hom = 1
    rw [div_comp, Category.assoc, h, ← Category.assoc, conjugation_extension, div_self']⟩
/-- In a constant kernel the Kummer cocycle is a group homomorphism. -/
def constantKummerCharacter
    (hfix : ∀ (σ : Gal(L/K)) (z : pointKernel s f L), conjugation s σ ≫ z.val = z.val)
    {y : Over.mk s ⟶ B.X} (x : geometricDomain s L ⟶ A.X) (hx : x ≫ f.hom.hom = extensionMap s L ≫ y) :
    Gal(L/K) →* pointKernel s f L where
  toFun := pointDefect s f x hx
  map_one' := by
    apply Subtype.ext
    have h1 : conjugation s (1 : Gal(L/K)) = 𝟙 _ := Over.OverMorphism.ext (Spec.map_id _)
    change (conjugation s 1 ≫ x) / x = 1
    rw [h1, Category.id_comp, div_self']
  map_mul' σ τ := by
    apply Subtype.ext
    have h := hfix σ (pointDefect s f x hx τ)
    change conjugation s σ ≫ ((conjugation s τ ≫ x) / x) = (conjugation s τ ≫ x) / x at h
    rw [comp_div, ← Category.assoc, ← conjugation_mul] at h
    change (conjugation s (σ*τ) ≫ x) / x = ((conjugation s σ ≫ x) / x) * ((conjugation s τ ≫ x) / x)
    rw [← h]
    exact (div_mul_div_cancel' ..).symm
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ConstantDescent
