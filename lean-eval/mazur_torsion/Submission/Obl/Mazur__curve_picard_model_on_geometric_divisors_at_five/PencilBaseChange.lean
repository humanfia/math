import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.ReciprocalSections
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.SectionSquare
import Mathlib.RingTheory.PolynomialAlgebra
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FrameSections
open AlgebraicGeometry CategoryTheory Limits Polynomial
open Submission.Lib.FiniteProjectiveLineFiber
open scoped Polynomial TensorProduct
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
private theorem transfer {P Q A B : Type u} [CommRing P] [CommRing Q] [CommRing A] [CommRing B]
    [Algebra P Q] [Algebra P A] [Algebra A B] [Algebra Q B] [Algebra P B]
    [IsScalarTower P A B] [IsScalarTower P Q B] [Algebra.IsPushout P Q A B]
    [Module.Finite P A] [Module.Projective P A] : Module.Finite Q B ∧ Module.Projective Q B := by
  let e := (Algebra.IsPushout.equiv P Q A B).toLinearEquiv
  exact ⟨Module.Finite.equiv e, Module.Projective.of_equiv e⟩
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {X Y : Scheme.{u}} {p : X ⟶ Spec (.of R)} {q : Y ⟶ Spec (.of S)} {f : Y ⟶ X}
  (H : IsPullback f q p (baseMap R S))
include H
theorem parameter_square (c : PencilChart p) :
    letI := openScalars p c.U
    letI := openScalars q (f ⁻¹ᵁ c.U)
    (f.app c.U).hom.comp (Polynomial.aeval (R := R) c.a).toRingHom =
      (Polynomial.aeval (R := S) (f.app c.U c.a)).toRingHom.comp (Polynomial.mapRingHom (algebraMap R S)) := by
  let := openScalars p c.U
  let := openScalars q (f ⁻¹ᵁ c.U)
  apply Polynomial.ringHom_ext
  · intro r
    change f.app c.U (Polynomial.aeval c.a (Polynomial.C r)) =
      Polynomial.aeval (f.app c.U c.a) ((Polynomial.C r).map (algebraMap R S))
    rw [map_C, aeval_C, aeval_C]
    exact DFunLike.congr_fun (scalar_square p q f H.w c.U) r
  · change f.app c.U (Polynomial.aeval c.a Polynomial.X) = Polynomial.aeval (f.app c.U c.a) (Polynomial.X.map (algebraMap R S))
    rw [map_X,aeval_X,aeval_X]
def PencilChart.baseChange (c : PencilChart p) : PencilChart q := by
  let := Polynomial.algebra R S
  let A := Γ(X,c.U)
  let B := Γ(Y,f ⁻¹ᵁ c.U)
  let := openScalars p c.U
  let := openScalars q (f ⁻¹ᵁ c.U)
  let := parameterAlgebra p c.a
  let := parameterAlgebra q (f.app c.U c.a)
  let : Algebra A B := (f.app c.U).hom.toAlgebra
  let : Algebra R[X] B := ((algebraMap S[X] B).comp (algebraMap R[X] S[X])).toAlgebra
  have : IsScalarTower R[X] S[X] B := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R[X] A B := IsScalarTower.of_algebraMap_eq' (parameter_square H c).symm
  let a : CommRingCat.of R[X] ⟶ A := CommRingCat.ofHom (algebraMap R[X] A)
  let b : CommRingCat.of S[X] ⟶ B := CommRingCat.ofHom (algebraMap S[X] B)
  have hC : CommRingCat.ofHom (algebraMap R R[X]) ≫ a = CommRingCat.ofHom (algebraMap R A) :=
    CommRingCat.hom_ext (RingHom.ext fun r => Polynomial.aeval_C (x := c.a) r)
  have hC' : CommRingCat.ofHom (algebraMap S S[X]) ≫ b = CommRingCat.ofHom (algebraMap S B) :=
    CommRingCat.hom_ext (RingHom.ext fun r => Polynomial.aeval_C (x := f.app c.U c.a) r)
  have outer := (ringSquare p q f H c.affine).flip
  rw [← hC, ← hC'] at outer
  have hpoly := CommRingCat.isPushout_of_isPushout R R[X] S S[X]
  have hp := outer.of_left (CommRingCat.hom_ext (parameter_square H c)) hpoly
  have : Algebra.IsPushout R[X] S[X] A B := CommRingCat.isPushout_iff_isPushout.mp hp.flip
  have := c.projective
  have := c.finite
  have ht := transfer (P := R[X]) (Q := S[X]) (A := A) (B := B)
  exact ⟨f ⁻¹ᵁ c.U,preimage_affine_of_square p q f H c.affine,f.app c.U c.a, ht.1, ht.2⟩
def PencilCover.baseChange (C : PencilCover p) : PencilCover q where
  l := C.l.baseChange H
  r := C.r.baseChange H
  cover := by
    change f ⁻¹ᵁ C.l.U ⊔ f ⁻¹ᵁ C.r.U = ⊤
    rw [← f.preimage_sup,C.cover,f.preimage_top]
  left_basic := by
    change f ⁻¹ᵁ C.l.U ⊓ f ⁻¹ᵁ C.r.U = Y.basicOpen (f.app C.l.U C.l.a)
    rw [← f.preimage_inf,C.left_basic,Scheme.preimage_basicOpen]
  right_basic := by
    change f ⁻¹ᵁ C.l.U ⊓ f ⁻¹ᵁ C.r.U = Y.basicOpen (f.app C.r.U C.r.a)
    rw [← f.preimage_inf,C.right_basic,Scheme.preimage_basicOpen]
  reciprocal := by
    have h := congrArg (f.app (C.l.U ⊓ C.r.U)) C.reciprocal
    rw [map_mul,map_one] at h
    refine Eq.trans (congrArg₂ (· * ·) ?_ ?_) h
    · exact (congrArg (fun v : Γ(X,C.l.U) ⟶ Γ(Y,f ⁻¹ᵁ (C.l.U ⊓ C.r.U)) => v C.l.a)
        (f.naturality (homOfLE (inf_le_left : C.l.U ⊓ C.r.U ≤ C.l.U)).op)).symm
    · exact (congrArg (fun v : Γ(X,C.r.U) ⟶ Γ(Y,f ⁻¹ᵁ (C.l.U ⊓ C.r.U)) => v C.r.a)
        (f.naturality (homOfLE (inf_le_right : C.l.U ⊓ C.r.U ≤ C.r.U)).op)).symm
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FrameSections
