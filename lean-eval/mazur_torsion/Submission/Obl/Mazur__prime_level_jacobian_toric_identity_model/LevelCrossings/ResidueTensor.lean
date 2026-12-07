-- From o098/x0227 at 2d2e165.
-- Adapted from o035/x0177, ResidueTensor.lean at 1ce2afd.
import Mathlib
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
open TensorProduct
open scoped TensorProduct
noncomputable section
/-- A presentation of A/p by the surjection f gives the indicated
presentation of every residue-field extension of its special fiber. -/
def residueTensorEquiv (p : ℕ) (l : Type*) [Field l] [CharP l p] [Algebra (ZMod p) l]
    {A B : Type*} [CommRing A] [CommRing B] [Algebra (ZMod p) B]
    (f : A →+* B) (hf : Function.Surjective f) (hk : RingHom.ker f = Ideal.span {(p:A)}) :
    l ⊗[ℤ] A ≃ₐ[l] l ⊗[ZMod p] B := by
  let Y := l ⊗[ℤ] A
  let Z := l ⊗[ZMod p] B
  let i : A →ₐ[ℤ] Y := Algebra.TensorProduct.includeRight
  let j : B →ₐ[ZMod p] Z := Algebra.TensorProduct.includeRight
  have hπ : i (p:A) = 0 := by
    rw [map_natCast,← map_natCast (algebraMap l Y),CharP.cast_eq_zero l p,map_zero]
  have hle : RingHom.ker f.toIntAlgHom.toRingHom ≤ RingHom.ker i.toRingHom := by
    change RingHom.ker f ≤ _
    rw [hk,Ideal.span_le,Set.singleton_subset_iff]
    exact hπ
  let b := AlgHom.liftOfSurjective f.toIntAlgHom hf i hle
  let b' : B →ₐ[ZMod p] Y :=
    { b.toRingHom with
      commutes' := fun t => DFunLike.congr_fun
        (Subsingleton.elim (b.toRingHom.comp (algebraMap (ZMod p) B)) (algebraMap (ZMod p) Y)) t }
  have hb (x : A) : b' (f x) = i x := AlgHom.liftOfSurjective_apply f.toIntAlgHom hf i hle x
  let h := AlgHom.liftEquiv ℤ l A Z (j.toRingHom.comp f).toIntAlgHom
  let g := AlgHom.liftEquiv (ZMod p) l B Y b'
  have H (c : l) (a : A) : h (c ⊗ₜ[ℤ] a) = c • j (f a) := AlgHom.liftEquiv_tmul ..
  have G (c : l) (z : B) : g (c ⊗ₜ[ZMod p] z) = c • b' z := AlgHom.liftEquiv_tmul ..
  refine AlgEquiv.ofAlgHom h g (Algebra.TensorProduct.ext' ?_) (Algebra.TensorProduct.ext' ?_)
  · intro c a
    obtain ⟨t,rfl⟩ := hf a
    change h (g (c ⊗ₜ[ZMod p] f t)) = c ⊗ₜ[ZMod p] f t
    rw [G,map_smul,hb,show i t = 1 ⊗ₜ[ℤ] t from rfl,H,one_smul]
    change c • ((1:l) ⊗ₜ[ZMod p] f t) = _
    rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
  · intro c a
    change g (h (c ⊗ₜ[ℤ] a)) = c ⊗ₜ[ℤ] a
    rw [H,map_smul,show j (f a) = 1 ⊗ₜ[ZMod p] f a from rfl,G,one_smul,hb]
    change c • ((1:l) ⊗ₜ[ℤ] a) = _
    rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
theorem residueTensorEquiv_one_tmul (p : ℕ) (l : Type*) [Field l] [CharP l p] [Algebra (ZMod p) l]
    {A B : Type*} [CommRing A] [CommRing B] [Algebra (ZMod p) B]
    (f : A →+* B) (hf : Function.Surjective f) (hk : RingHom.ker f = Ideal.span {(p:A)}) (a : A) :
    residueTensorEquiv p l f hf hk (1 ⊗ₜ[ℤ] a) = 1 ⊗ₜ[ZMod p] f a := by
  let Z := l ⊗[ZMod p] B
  let j : B →ₐ[ZMod p] Z := Algebra.TensorProduct.includeRight
  let h := AlgHom.liftEquiv ℤ l A Z (j.toRingHom.comp f).toIntAlgHom
  have H : h (1 ⊗ₜ[ℤ] a) = (1:l) • j (f a) := AlgHom.liftEquiv_tmul ..
  exact H.trans (one_smul l _)
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
