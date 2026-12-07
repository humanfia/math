-- Adapted from: here:o035
import Mathlib.FieldTheory.Galois.GaloisClosure
import Submission.Lib.GeometricDivisors
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ResidualFlag
open AlgebraicGeometry CategoryTheory Submission.Lib.GeometricDivisors
noncomputable section
universe u
variable {K : Type u} [Field K]
private theorem coordinate_field {L : Type u} [Field L] [Algebra K L] [IsGalois K L]
    {A : Type u} [CommRing A] [Algebra K A] [Algebra.FiniteType K A] (c : A →ₐ[K] L) :
    ∃ E : FiniteGaloisIntermediateField K L, ∀ a, c a ∈ E.toIntermediateField := by
  classical
  obtain ⟨s,hs⟩ := (inferInstance : Algebra.FiniteType K A).out
  let d := s.image c
  let E := FiniteGaloisIntermediateField.adjoin K (d : Set L)
  refine ⟨E,fun a ↦ ?_⟩
  have h : Algebra.adjoin K (s : Set A) ≤ E.toIntermediateField.toSubalgebra.comap c := by
    apply Algebra.adjoin_le
    intro x hx
    change c x ∈ E.toIntermediateField
    apply FiniteGaloisIntermediateField.subset_adjoin K (d : Set L)
    exact Finset.mem_image_of_mem c hx
  have ha : a ∈ Algebra.adjoin K (s : Set A) := by rw [hs]; trivial
  exact h ha
private abbrev sp {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) :
    Spec (.of B) ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom f)
variable [IsGalois K (AlgebraicClosure K)]
/-- A point on a scheme locally of finite type is rational over some finite
Galois subextension of the algebraic closure. -/
theorem geometric_point_field (X : Over (Spec (.of K))) [LocallyOfFiniteType X.hom]
    (x : Points X) : ∃ (E : FiniteGaloisIntermediateField K (AlgebraicClosure K))
    (z : Spec (.of E) ⟶ X.left), sp (algebraMap E (AlgebraicClosure K)) ≫ z = x.left ∧
      z ≫ X.hom = sp (algebraMap K E) := by
  classical
  let L := AlgebraicClosure K
  let y := x.left (IsLocalRing.closedPoint L)
  obtain ⟨A,j,inst,hy⟩ : ∃ (A : CommRingCat.{u}) (j : Spec A ⟶ X.left),
      IsOpenImmersion j ∧ y ∈ Set.range j :=
    ⟨_,X.left.affineCover.f (X.left.affineCover.idx y),X.left.affineCover.map_prop _,X.left.affineCover.covers y⟩
  have hxj : Set.range x.left ⊆ Set.range j := by
    rintro _ ⟨q,rfl⟩
    change Spec (.of L) at q
    rw [Subsingleton.elim q (IsLocalRing.closedPoint L)]
    exact hy
  let b := Spec.preimage (j ≫ X.hom)
  let v := Spec.preimage (IsOpenImmersion.lift j x.left hxj)
  have hb : Spec.map b = j ≫ X.hom := Spec.map_preimage _
  have hv : Spec.map v ≫ j = x.left := (congrArg (· ≫ j) (Spec.map_preimage _)).trans
    (IsOpenImmersion.lift_fac ..)
  let : Algebra K A := b.hom.toAlgebra
  have : Algebra.FiniteType K A := by
    change b.hom.FiniteType
    apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp
    rw [hb]
    infer_instance
  have hvb : b ≫ v = CommRingCat.ofHom (algebraMap K L) := by
    apply Spec.map_injective
    rw [Spec.map_comp,hb,← Category.assoc,hv]
    exact x.w
  let c : A →ₐ[K] L := ⟨v.hom,fun t ↦ ConcreteCategory.congr_hom hvb t⟩
  obtain ⟨E,hE⟩ := coordinate_field c
  let d := c.codRestrict E.toIntermediateField.toSubalgebra hE
  refine ⟨E,sp d.toRingHom ≫ j,?_,?_⟩
  · rw [← Category.assoc,← Spec.map_comp]
    exact hv
  · rw [Category.assoc,← hb,← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext d.commutes)
/-- A finite family of geometric points descends simultaneously; one may
require the splitting field to contain any specified finite Galois field. -/
theorem geometric_points_field (X : Over (Spec (.of K))) [LocallyOfFiniteType X.hom]
    {ι : Type*} [Finite ι] (x : ι → Points X) (D : FiniteGaloisIntermediateField K (AlgebraicClosure K)) :
    ∃ E : FiniteGaloisIntermediateField K (AlgebraicClosure K), D ≤ E ∧ ∀ i,
      ∃ z : Spec (.of E) ⟶ X.left, sp (algebraMap E (AlgebraicClosure K)) ≫ z = (x i).left ∧
        z ≫ X.hom = sp (algebraMap K E) := by
  classical
  let := Fintype.ofFinite ι
  choose F z hz hw using fun i ↦ geometric_point_field X (x i)
  let E := D ⊔ Finset.univ.sup F
  refine ⟨E,le_sup_left,fun i ↦ ?_⟩
  have hi : F i ≤ E := (Finset.le_sup (f := F) (Finset.mem_univ i)).trans le_sup_right
  let j := IntermediateField.inclusion hi
  refine ⟨sp j.toRingHom ≫ z i,?_,?_⟩
  · rw [← Category.assoc,← Spec.map_comp]
    exact hz i
  · rw [Category.assoc,hw,← Spec.map_comp]
    congr 1
omit [IsGalois K (AlgebraicClosure K)] in
/-- Fixing the field of definition fixes its points by precomposition. -/
theorem fixes_point_over_field {E : FiniteGaloisIntermediateField K (AlgebraicClosure K)}
    {X : Scheme.{u}} (z : Spec (.of E) ⟶ X) (σ : Gal(AlgebraicClosure K/K))
    (hσ : AlgEquiv.restrictNormalHom E σ = 1) :
    sp σ.toRingHom ≫ sp (algebraMap E (AlgebraicClosure K)) ≫ z =
      sp (algebraMap E (AlgebraicClosure K)) ≫ z := by
  rw [← Category.assoc,← Spec.map_comp]
  congr 2
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact (σ.restrictNormal_commutes E a).symm.trans <|
    congrArg (algebraMap E (AlgebraicClosure K)) (DFunLike.congr_fun hσ a)
end
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ResidualFlag
