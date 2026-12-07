import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.DivisorNeighborhood.ModularJet
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.DivisorNeighborhood
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertChart
open scoped TensorProduct
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra AddCommGroup.toIntModule
attribute [local instance 2100] Algebra.toModule
private theorem tensor_scalar {R k A : Type} [CommRing R] [Field k] [CommRing A] [Algebra R k] [Algebra R A]
    (r : R) : (1:k) ⊗ₜ[R] (algebraMap R A r) = (algebraMap R k r) ⊗ₜ[R] (1:A) := by
  rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,TensorProduct.smul_tmul]
variable (p : ℕ) [Fact p.Prime] {R k : Type} [CommRing R] [Field k] [Algebra R k]
abbrev integralQuotientMap (s : finiteOrder p R) {n : ℕ}
    (h : Point R (powers (localizedParameter p R s) n) k) : finiteOrder p R →+* h.Quot :=
  h.quotientMap.toRingHom.comp (algebraMap (finiteOrder p R) (Localization.Away s))
set_option maxHeartbeats 600000 in
theorem special_quotient_factor (hc : Function.Surjective (algebraMap R k)) (s : finiteOrder p R)
    {n : ℕ} (h : Point R (powers (localizedParameter p R s) n) k) (J : Ideal (finiteOrder p k))
    (hJ : ∀ z, (1:k) ⊗ₜ[R] (algebraMap (finiteOrder p R) (Localization.Away s) z) ∈ h.ideal ↔
      orderReduction p (algebraMap R k) z ∈ J) :
    ∃ v : finiteOrder p k →ₐ[k] h.Quot,
      v.toRingHom.comp (orderReduction p (algebraMap R k)).toRingHom = integralQuotientMap p s h ∧
      RingHom.ker v.toRingHom = J := by
  let red := (orderReduction p (algebraMap R k)).toRingHom
  let g := integralQuotientMap p s h
  have hg (z : finiteOrder p R) : g z = 0 ↔ red z ∈ J :=
    Ideal.Quotient.eq_zero_iff_mem.trans (hJ z)
  have hs : Function.Surjective red := Algebra.TensorProduct.map_surjective _ _ hc Function.surjective_id
  have hk : RingHom.ker red ≤ RingHom.ker g := fun z hz ↦ (hg z).mpr ((show red z = 0 from hz) ▸ J.zero_mem)
  let f := red.liftOfSurjective hs ⟨g,hk⟩
  have hf (z) : f (red z) = g z := RingHom.liftOfSurjective_comp_apply .. 
  have hcomm (t : k) : f (algebraMap k (finiteOrder p k) t) = algebraMap k h.Quot t := by
    obtain ⟨r,rfl⟩ := hc t
    rw [← show red (algebraMap R (finiteOrder p R) r) = algebraMap k (finiteOrder p k) (algebraMap R k r) from rfl,hf]
    change h.quotientMap (algebraMap R (Localization.Away s) r) = _
    change Ideal.Quotient.mk h.ideal ((1:k) ⊗ₜ[R] (algebraMap R (Localization.Away s) r)) =
      Ideal.Quotient.mk h.ideal ((algebraMap R k r) ⊗ₜ[R] (1 : Localization.Away s))
    apply congrArg (Ideal.Quotient.mk h.ideal)
    exact tensor_scalar r
  let v : finiteOrder p k →ₐ[k] h.Quot := { f with commutes' := hcomm }
  refine ⟨v,RingHom.ext hf,?_⟩
  ext z
  obtain ⟨z,rfl⟩ := hs z
  change f (red z) = 0 ↔ _
  rw [hf]
  exact hg z
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.DivisorNeighborhood
