import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.DivisorNeighborhood.ModularEtale
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.DivisorNeighborhood.JetIdeal
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.DivisorNeighborhood
open Polynomial
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertChart
open NodeEuler LevelCrossings
open scoped TensorProduct
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra AddCommGroup.toIntModule
attribute [local instance 2100] Algebra.toModule
variable {R k B : Type} [CommRing R] [Field k] [CommRing B] [Algebra R k] [Algebra R B]
theorem localized_jet (l : B →+* k[X]) (hl : ∀ z, l (algebraMap R B z) = C (algebraMap R k z))
    (a : B) (ha : l a = X) (t : k) (n : ℕ) (s : B) (hs : (l s).eval t ≠ 0) :
    ∃ h : Point R (powers (algebraMap B (Localization.Away s) a) n) k,
      ∀ z : B, (1 : k) ⊗ₜ[R] (algebraMap B (Localization.Away s) z) ∈ h.ideal ↔
        AdjoinRoot.mk (jetPolynomial t n) (l z) = 0 := by
  let D := AdjoinRoot (jetPolynomial t n)
  let j : B →ₐ[R] D := { (AdjoinRoot.mk (jetPolynomial t n)).comp l with
    commutes' := fun z ↦ by
      change AdjoinRoot.mk _ (l (algebraMap R B z)) = _
      rw [hl]
      rfl }
  have hj : IsUnit (j s) := jet_unit t n hs
  let A := Localization.Away s
  let loc : A →ₐ[R] D := IsLocalization.Away.liftAlgHom s (f := j) hj
  let V : k ⊗[R] A →ₐ[k] D := Algebra.TensorProduct.lift (Algebra.ofId k D) loc (fun _ _ ↦ .all ..)
  have hv (z : B) : V ((1:k) ⊗ₜ[R] (algebraMap B A z)) = AdjoinRoot.mk (jetPolynomial t n) (l z) := by
    change algebraMap k D 1 * loc (algebraMap B A z) = _
    rw [map_one,one_mul]
    exact IsLocalization.Away.lift_eq s hj z
  obtain ⟨h, hh⟩ := hilbert_jet (algebraMap B A a) t n V ((hv a).trans (by rw [ha]; rfl))
  exact ⟨h,fun z ↦ by rw [hh]; exact (congrArg (· = 0) (hv z)).to_iff⟩
variable (p : ℕ) [Fact p.Prime]
omit [Fact p.Prime] in
theorem marked_jet_kernel {Q : k[X]} (e : finiteOrder p k ≃ₐ[k] polynomialGluing p Q)
    (t : k) (u : finiteOrder p k) (hu : branchValue p e t u = 1) (hu₂ : (e u).val.2 = 0)
    (n : ℕ) :
    RingHom.ker ((AdjoinRoot.mk (jetPolynomial t n)).comp ((componentMap p Q false).comp e.toAlgHom).toRingHom)
      = (RingHom.ker (branchValue p e t))^n := by
  let l := (componentMap p Q false).comp e.toAlgHom
  apply jet_kernel l.toRingHom _ t u hu _ n
  · intro f
    exact ⟨e.symm ⟨(f,f.comp (X^p)),(mem_polynomialGluing p Q _).mpr (by simp)⟩,
      by dsimp [l]; rw [e.apply_symm_apply]; rfl⟩
  · intro z hz
    apply e.injective
    rw [map_mul,map_zero]
    exact Subtype.ext (Prod.ext
      (show (e u).val.1*(e z).val.1=0 by rw [show (e z).val.1=0 from hz, mul_zero])
      (show (e u).val.2*(e z).val.2=0 by rw [hu₂,zero_mul]))
abbrev parameterEtale (R : Type) [CommRing R] (s : finiteOrder p R) : Prop :=
  letI := (aeval (R := R) (jParameter p R)).toRingHom.toAlgebra
  Algebra.Etale R[X] (Localization.Away s)
abbrev localizedParameter (R : Type) [CommRing R] (s : finiteOrder p R) : Localization.Away s :=
  algebraMap (finiteOrder p R) _ (jParameter p R)
omit [Fact p.Prime] in
theorem localized_parameter_etale (s : finiteOrder p R) (hs : parameterEtale p R s) :
    (aeval (R := R) (localizedParameter p R s)).toRingHom.Etale := by
  let B := finiteOrder p R
  let A := Localization.Away s
  let f := (aeval (R := R) (jParameter p R)).toRingHom
  let := f.toAlgebra
  have h : ((algebraMap B A).comp f).Etale :=
    (RingHom.etale_algebraMap (R := R[X]) (S := A)).mpr hs
  have eq : (aeval (R := R) (localizedParameter p R s)).toRingHom = (algebraMap B A).comp f := by
    apply RingHom.ext
    intro z
    exact aeval_algHom_apply (IsScalarTower.toAlgHom R B A) (jParameter p R) z
  exact eq ▸ h
omit [Fact p.Prime] in
theorem smooth_localized_parameter (s : finiteOrder p R) (hs : parameterEtale p R s) :
    Algebra.Smooth R (Localization.Away s) := by
  let A := Localization.Away s
  let a := localizedParameter p R s
  let f := (aeval (R := R) a).toRingHom
  have h : f.Smooth := ((RingHom.etale_iff_formallyUnramified_and_smooth f).mp (localized_parameter_etale p s hs)).2
  have g : (algebraMap R R[X]).Smooth := RingHom.smooth_algebraMap.mpr ⟨inferInstance,inferInstance⟩
  have e : f.comp (algebraMap R R[X]) = algebraMap R A := (aeval (R := R) a).comp_algebraMap
  exact RingHom.smooth_algebraMap.mp (e ▸ g.comp h)
set_option maxHeartbeats 600000 in
theorem modular_hilbert_jet [IsNoetherianRing R] (hc : Function.Surjective (algebraMap R k))
    (π : R) (hπ : RingHom.ker (algebraMap R k) = Ideal.span {π}) {Q : k[X]}
    (e : finiteOrder p k ≃ₐ[k] polynomialGluing p Q) (he : (e (jParameter p k)).val.1 = X)
    (t : k) (u : finiteOrder p k) (hu : branchValue p e t u = 1) (hu₂ : (e u).val.2 = 0) (n : ℕ) :
    ∃ s : finiteOrder p R, branchValue p e t (orderReduction p (algebraMap R k) s) ≠ 0 ∧
      parameterEtale p R s ∧
      ∃ h : Point R (powers (algebraMap (finiteOrder p R) (Localization.Away s) (jParameter p R)) n) k,
        ∀ z, (1:k) ⊗ₜ[R] (algebraMap (finiteOrder p R) (Localization.Away s) z) ∈ h.ideal ↔
          orderReduction p (algebraMap R k) z ∈ (RingHom.ker (branchValue p e t))^n := by
  let c := algebraMap R k
  let red := orderReduction p c
  let q := (componentMap p Q false).comp e.toAlgHom
  obtain ⟨s,hs,het⟩ := modular_branch_etale p c hc π hπ e he t u hu hu₂
  refine ⟨s,hs,show parameterEtale p R s from het,?_⟩
  let l := q.toRingHom.comp red.toRingHom
  have hmark : red (jParameter p R) = jParameter p k := by
    change c 1 ⊗ₜ[ℤ] rawFiniteParameter p = _
    rw [map_one]
  obtain ⟨h,hh⟩ := localized_jet (R := R) l (fun z ↦ q.commutes (c z)) (jParameter p R)
    (show q (red (jParameter p R)) = X by rw [hmark]; exact he) t n s hs
  refine ⟨h,fun z ↦ ?_⟩
  rw [hh,← marked_jet_kernel p e t u hu hu₂ n]
  rfl
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.DivisorNeighborhood
