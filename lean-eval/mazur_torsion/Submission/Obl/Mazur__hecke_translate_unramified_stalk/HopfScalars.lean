import Mathlib
namespace Submission.Obl.Mazur__hecke_translate_unramified_stalk.HopfScalars
open Bialgebra Coalgebra TensorProduct
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable (R S L B : Type*) [CommRing R] [CommRing S] [CommRing L] [CommRing B]
  [Algebra R S] [Algebra S L] [Algebra R L] [IsScalarTower R S L] [Bialgebra R B]
/-- Extending scalars in one step or two gives canonically isomorphic bialgebras. -/
def insertBase : L ⊗[R] B ≃ₐc[L] L ⊗[S] (S ⊗[R] B) := by
  let e := (Algebra.TensorProduct.cancelBaseChange R S L L B).symm
  apply BialgEquiv.ofAlgEquiv e
  · apply Algebra.TensorProduct.ext
    · ext
    · ext x
      change counit (R := L) (e (1 ⊗ₜ[R] x)) = counit (R := L) ((1 : L) ⊗ₜ[R] x)
      simp [e, Algebra.smul_def, ← IsScalarTower.algebraMap_apply R S L]
  · apply Algebra.TensorProduct.ext
    · ext
    · ext x
      change (Algebra.TensorProduct.map e.toAlgHom e.toAlgHom) (comul (R := L) (1 ⊗ₜ[R] x)) =
        comul (R := L) (e (1 ⊗ₜ[R] x))
      simp only [e, Algebra.TensorProduct.cancelBaseChange_symm_tmul, TensorProduct.comul_tmul,
        comul_one, ← (ℛ R x).eq, TensorProduct.tmul_sum, map_sum]
      rfl
/-- The algebra map on coordinates after extending scalars. -/
abbrev extendMap {R : Type*} [CommRing R] (S : Type*) [CommRing S] [Algebra R S]
    {B D : Type*} [CommRing B] [CommRing D] [Algebra R B] [Algebra R D] (f : B →ₐ[R] D) :
    S ⊗[R] B →ₐ[S] S ⊗[R] D := Algebra.TensorProduct.map (AlgHom.id S S) f
section Comparison
variable {R : Type*} [CommRing R] (P Q L : Type*) [CommRing P] [CommRing Q] [CommRing L]
  [Algebra R P] [Algebra R Q] [Algebra R L] [Algebra P L] [Algebra Q L]
  [IsScalarTower R P L] [IsScalarTower R Q L]
/-- The two routes into the same residue field agree on scalar-extended algebras. -/
def via (B : Type*) [CommRing B] [Algebra R B] :
    L ⊗[P] (P ⊗[R] B) ≃ₐ[L] L ⊗[Q] (Q ⊗[R] B) :=
  (Algebra.TensorProduct.cancelBaseChange R P L L B).trans
    (Algebra.TensorProduct.cancelBaseChange R Q L L B).symm
/-- The same comparison preserves the Hopf comultiplication. -/
def viaBialg (B : Type*) [CommRing B] [Bialgebra R B] :
    L ⊗[P] (P ⊗[R] B) ≃ₐc[L] L ⊗[Q] (Q ⊗[R] B) :=
  (insertBase R P L B).symm.trans (insertBase R Q L B)
theorem via_natural {B D : Type*} [CommRing B] [CommRing D] [Algebra R B] [Algebra R D]
    (f : B →ₐ[R] D) (x : L ⊗[P] (P ⊗[R] B)) :
    extendMap L (extendMap Q f) (via P Q L B x) =
      via P Q L D (extendMap L (extendMap P f) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    induction b using TensorProduct.inductionOn with
    | tmul s b => simp [via, extendMap]
    | add _ _ h₁ h₂ => simp only [tmul_add, map_add, h₁, h₂]
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
end Comparison
end
end Submission.Obl.Mazur__hecke_translate_unramified_stalk.HopfScalars
