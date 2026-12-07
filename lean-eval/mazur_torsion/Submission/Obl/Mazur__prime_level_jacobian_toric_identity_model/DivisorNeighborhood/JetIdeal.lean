import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertSmooth
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.DivisorNeighborhood
open Module Polynomial
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertChart
open scoped TensorProduct
noncomputable section
variable {k : Type*} [Field k]
abbrev jetPolynomial (t : k) (n : ℕ) : k[X] := (X-C t)^n
theorem jet_unit (t : k) (n : ℕ) {f : k[X]} (h : f.eval t ≠ 0) :
    IsUnit (AdjoinRoot.mk (jetPolynomial t n) f) := by
  have hf : IsCoprime (X-C t) f :=
    (irreducible_X_sub_C t).coprime_iff_not_dvd.mpr (fun hd ↦ h (dvd_iff_isRoot.mp hd))
  have he := (hf.pow_left (m := n)).map (AdjoinRoot.mk (jetPolynomial t n))
  rw [show AdjoinRoot.mk (jetPolynomial t n) ((X-C t)^n) = 0 from AdjoinRoot.mk_self] at he
  exact isCoprime_zero_left.mp he
theorem jet_basis (t : k) (n : ℕ) :
    ∃ b : Basis (Fin n) k (AdjoinRoot (jetPolynomial t n)), ∀ i, b i = AdjoinRoot.root (jetPolynomial t n) ^ i.val := by
  let f := jetPolynomial t n
  have hf : f ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero t)
  let B := AdjoinRoot.powerBasis hf
  have hn : B.dim = n := by simp [B,AdjoinRoot.powerBasis_dim,f,jetPolynomial,natDegree_pow]
  refine ⟨B.basis.reindex (finCongr hn),fun i ↦ ?_⟩
  rw [Basis.reindex_apply,B.basis_eq_pow]
  rfl
/-- The vanishing ideal of the nth jet on a component is the nth power
of the point ideal if the other component is absent at this point. -/
theorem jet_kernel {A : Type*} [CommRing A] (l : A →+* k[X]) (hl : Function.Surjective l)
    (t : k) (u : A) (hu : (l u).eval t = 1) (hk : ∀ z, l z = 0 → u*z = 0) (n : ℕ) :
    RingHom.ker ((AdjoinRoot.mk (jetPolynomial t n)).comp l) =
      (RingHom.ker ((evalRingHom t).comp l)) ^ n := by
  let J := RingHom.ker (evalRingHom t)
  let I := J.comap l
  have hI : RingHom.ker ((evalRingHom t).comp l) = I := rfl
  have hker : RingHom.ker l ≤ I^n := by
    intro z hz
    have hm : 1-u ∈ I := by
      change eval t (l (1-u)) = 0
      rw [map_sub,map_one,eval_sub,eval_one,hu,sub_self]
    have hz' : (1-u)*z = z := by rw [sub_mul,one_mul,hk z hz,sub_zero]
    have he (m : ℕ) : (1-u)^m*z = z := by
      induction m with
      | zero => rw [pow_zero,one_mul]
      | succ m h => rw [pow_succ,mul_assoc,hz',h]
    exact (he n) ▸ (I^n).mul_mem_right z (Ideal.pow_mem_pow hm n)
  have hJ : RingHom.ker (AdjoinRoot.mk (jetPolynomial t n)) = J^n := by
    rw [show J = _ from ker_evalRingHom t,Ideal.span_singleton_pow]
    exact Ideal.mk_ker
  rw [hI,← RingHom.comap_ker,hJ]
  rw [← show I.map l = J from Ideal.map_comap_of_surjective l hl J,← Ideal.map_pow,
    Ideal.comap_map_of_surjective l hl]
  exact sup_eq_left.mpr hker
/-- A marked power basis determines a point of the Hilbert chart together
with its complete defining ideal. -/
theorem hilbert_jet {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [Algebra R k]
    (a : A) (t : k) (n : ℕ) (v : k ⊗[R] A →ₐ[k] AdjoinRoot (jetPolynomial t n))
    (hv : v ((1:k) ⊗ₜ[R] a) = AdjoinRoot.root (jetPolynomial t n)) :
    ∃ h : Point R (powers a n) k, h.ideal = RingHom.ker v.toRingHom := by
  classical
  let B := k ⊗[R] A
  let f := jetPolynomial t n
  let y : B := (1:k) ⊗ₜ[R] a
  have hs : Function.Surjective v := by
    intro z
    obtain ⟨g,rfl⟩ := AdjoinRoot.mk_surjective z
    refine ⟨aeval y g,?_⟩
    rw [← aeval_algHom_apply v,hv,AdjoinRoot.aeval_eq]
  obtain ⟨b,hb⟩ := jet_basis t n
  let I := RingHom.ker v.toRingHom
  let e := Ideal.quotientKerAlgEquivOfSurjective hs
  let J : BasedIdeal R k (powers a n) := ⟨I,e.toLinearEquiv.trans b.equivFun,fun j i ↦ by
    change b.repr (e (Ideal.Quotient.mk I (1 ⊗ₜ[R] (a^j.val)))) i = _
    have hj : (1:k) ⊗ₜ[R] (a^j.val) = y^j.val := map_pow (Algebra.TensorProduct.includeRight (R := R) (A := k)) a _
    rw [hj]
    change b.repr (v (y^j.val)) i = _
    rw [map_pow,hv,← hb j,b.repr_self]
    simp [Finsupp.single_apply]⟩
  exact ⟨J.point,congrArg Subtype.val J.basedIdeal_point⟩
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.DivisorNeighborhood
