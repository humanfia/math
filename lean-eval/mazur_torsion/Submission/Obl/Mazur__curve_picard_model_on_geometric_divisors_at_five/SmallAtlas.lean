import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.ChartDescent
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
namespace OpenChart
open AlgebraicGeometry CategoryTheory Opposite Limits TotalPresheaf
universe u
noncomputable section
variable {S : Scheme.{u}} (F : (Over S)ᵒᵖ ⥤ Type u)
abbrev polynomialBase (S : Scheme.{u}) (n : ℕ) := MvPolynomial (Fin n) Γ(S,⊤)
structure Label where
  n : ℕ
  ideal : Ideal (polynomialBase S n)
  point : Element F (Spec (.of (polynomialBase S n ⧸ ideal)))
variable {F}
def Label.realizes (l : Label F) (H : OpenChart F) : Prop :=
  Smooth H.space.hom ∧ ∃ e : H.space.left ≅ Spec (.of (polynomialBase S l.n ⧸ l.ideal)),
    restrict F e.inv H.universal = l.point
theorem label_exists [IsAffine S] (H : OpenChart F) [IsAffine H.space.left] [Smooth H.space.hom] :
    ∃ l : Label F, l.realizes H := by
  let R := Γ(S,⊤)
  let D := Γ(H.space.left,⊤)
  let := H.space.hom.appTop.hom.toAlgebra
  have ft : Algebra.FiniteType R D := HasRingHomProperty.appTop (@LocallyOfFiniteType) H.space.hom
    (inferInstanceAs (LocallyOfFiniteType H.space.hom))
  obtain ⟨n,f,surj⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp ft
  let I := RingHom.ker f.toRingHom
  let E := Ideal.quotientKerAlgEquivOfSurjective surj
  let e : H.space.left ≅ Spec (.of (polynomialBase S n ⧸ I)) :=
    H.space.left.isoSpec ≪≫ Scheme.Spec.mapIso E.toCommRingCatIso.op
  exact ⟨⟨n,I,restrict F e.inv H.universal⟩,inferInstance,e,rfl⟩
theorem Label.transfer {l : Label F} {H P : OpenChart F} (h : l.realizes H) (p : l.realizes P)
    {X : Scheme.{u}} (f : X ⟶ H.space.left) :
    ∃ g : X ⟶ P.space.left, restrict F g P.universal = restrict F f H.universal := by
  obtain ⟨-,e,he⟩ := h
  obtain ⟨-,i,hi⟩ := p
  refine ⟨f ≫ e.hom ≫ i.inv, ?_⟩
  rw [← restrict_comp, ← restrict_comp, hi, ← he, restrict_comp, restrict_comp, Category.assoc, e.hom_inv_id, Category.comp_id]
variable (F)
def GeometricAtlas : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] (a : Element F (Spec (.of K))),
    ∃ H : OpenChart F, IsAffine H.space.left ∧ Smooth H.space.hom ∧
      ∃ f : Spec (.of K) ⟶ H.space.left, restrict F f H.universal = a
variable {F}
theorem small_atlas [IsAffine S] (cover : GeometricAtlas F) :
    ∃ (ι : Type u) (H : ι → OpenChart F), (∀ i, Smooth (H i).space.hom) ∧
      ∀ (T : Over S) (a : F.obj (op T)) (x : T.left), ∃ i, x ∈ (H i).locus a := by
  let ι := {l : Label F // ∃ H, l.realizes H}
  let H : ι → OpenChart F := fun i => i.property.choose
  refine ⟨ι,H,fun i => i.property.choose_spec.1,?_⟩
  intro T a x
  let k := T.left.residueField x
  let K := AlgebraicClosure k
  let j : Spec (.of K) ⟶ T.left := Spec.algebraMap k K ≫ T.left.fromSpecResidueField x
  obtain ⟨P,hP,sP,f,hf⟩ := cover K (restrict F j (element F T a))
  obtain ⟨l,hl⟩ := label_exists P
  let i : ι := ⟨l,⟨P,hl⟩⟩
  obtain ⟨g,hg⟩ := Label.transfer hl i.property.choose_spec f
  have mem := ((H i).restrict_factors j (element F T a)).mp ⟨g,hg.trans hf⟩
  have hj : j (IsLocalRing.closedPoint K) = x :=
    T.left.fromSpecResidueField_apply x ((Spec.algebraMap k K) (IsLocalRing.closedPoint K))
  exact ⟨i,mem ⟨_,hj⟩⟩
end
end OpenChart
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
