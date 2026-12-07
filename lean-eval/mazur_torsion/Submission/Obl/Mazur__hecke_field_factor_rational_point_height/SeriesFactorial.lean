import Submission.Obl.Mazur__hecke_field_factor_rational_point_height.PolynomialDirection
import Submission.Obl.Mazur__hecke_field_factor_rational_point_height.WeierstrassPrime
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.Noetherian.UniqueFactorizationDomain
namespace Submission.Obl.Mazur__hecke_field_factor_rational_point_height.SeriesFactorial
open MvPowerSeries IsLocalRing
open scoped PowerSeries
noncomputable section
variable {k : Type*} [Field k] {n : ℕ}
theorem maximal_vars (σ : Type*) [Finite σ] :
    maximalIdeal (MvPowerSeries σ k) = Ideal.span (Set.range X) := by
  let I := MvPolynomial.idealOfVars σ k
  have hI : I = RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial σ k →+* k) := by
    ext p
    change p ∈ MvPolynomial.idealOfVars σ k ↔ _
    rw [← pow_one (MvPolynomial.idealOfVars σ k),MvPolynomial.mem_pow_idealOfVars_iff',
      RingHom.mem_ker,MvPolynomial.constantCoeff_eq]
    simp [Finsupp.degree_eq_zero_iff]
  have : I.IsMaximal := hI ▸ RingHom.ker_isMaximal_of_surjective _ fun a ↦ ⟨MvPolynomial.C a,by simp⟩
  let := Ideal.Quotient.field I
  let e := (toAdicCompletionAlgEquiv σ k).toRingEquiv
  have em : Ideal.map e (Ideal.span (Set.range X)) = I.map (algebraMap _ (AdicCompletion I _)) := by
    simp_rw [I,MvPolynomial.idealOfVars,Ideal.map_span, ← Set.range_comp]
    congr 2
    funext i
    simp [e,AdicCompletion.algebraMap_apply, ← MvPolynomial.coe_X, toAdicCompletion_coe]
  apply Eq.symm
  apply IsLocalRing.eq_maximalIdeal
  apply (Ideal.isMaximal_map_iff_of_bijective e e.bijective).mp
  rw [em,← AdicCompletion.ker_evalOneₐ_eq_map _ (MvPolynomial.fg_idealOfVars σ k)]
  apply RingHom.ker_isMaximal_of_surjective
  intro a
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
  exact ⟨AdicCompletion.of I _ x,AdicCompletion.evalOneₐ_of I x⟩
private def shearedVars (v : Fin (n+1) → k) (i : Fin (n+1)) : MvPowerSeries (Fin (n+1)) k :=
  X i + C (v i) * X 0
private theorem constant_shearedVars (v : Fin (n+1) → k) (i) : constantCoeff (shearedVars v i) = 0 := by
  simp [shearedVars]
private theorem admissible (v : Fin (n+1) → k) : HasSubst (shearedVars v) :=
  hasSubst_of_constantCoeff_zero (constant_shearedVars v)
private theorem shear_comp (v : Fin (n+1) → k) (hv : v 0 = 0) :
    (substAlgHom (R := k) (admissible (-v))).comp (substAlgHom (admissible v)) = AlgHom.id _ _ := by
  ext1 f
  simp only [AlgHom.comp_apply,AlgHom.id_apply,substAlgHom_apply]
  rw [subst_comp_subst_apply (admissible v) (admissible (-v))]
  have he : (fun i ↦ subst (shearedVars (-v)) (shearedVars v i)) = X := by
    funext i
    rw [show shearedVars v i = X i + C (v i) * X 0 from rfl,subst_add (admissible (-v)),
      subst_mul (admissible (-v)), subst_X (admissible (-v)),subst_C, subst_X (admissible (-v))]
    simp [shearedVars,hv]
  rw [he,subst_self]
  rfl
private def shear (v : Fin (n+1) → k) (hv : v 0 = 0) :
    MvPowerSeries (Fin (n+1)) k ≃ₐ[k] MvPowerSeries (Fin (n+1)) k :=
  AlgEquiv.ofAlgHom (substAlgHom (admissible v)) (substAlgHom (admissible (-v)))
    (by simpa only [neg_neg] using shear_comp (-v) (by simp [hv])) (shear_comp v hv)
private theorem subst_poly (v : Fin (n+1) → k) (p : MvPolynomial (Fin (n+1)) k) :
    subst (R := k) (shearedVars v) p.toMvPowerSeries = (MvPolynomial.aeval (PolynomialDirection.forms v) p).toMvPowerSeries := by
  rw [subst_coe]
  let e : MvPolynomial (Fin (n+1)) k →ₐ[k] MvPowerSeries (Fin (n+1)) k :=
    ⟨MvPolynomial.coeToMvPowerSeries.ringHom,fun r ↦ by
      change (MvPolynomial.C r : MvPolynomial _ k).toMvPowerSeries = _
      simp [MvPowerSeries.algebraMap_apply]⟩
  have he : MvPolynomial.aeval (shearedVars v) = e.comp (MvPolynomial.aeval (PolynomialDirection.forms v)) := by
    ext i
    simp [e,PolynomialDirection.forms,shearedVars]
  exact DFunLike.congr_fun he p
private theorem regular_direction [Infinite k] (f : MvPowerSeries (Fin (n+1)) k) (hf : f ≠ 0) :
    ∃ e : MvPowerSeries (Fin (n+1)) k ≃ₐ[k] PowerSeries (MvPowerSeries (Fin n) k),
      (e f).map (residue _) ≠ 0 := by
  classical
  obtain ⟨d,hd⟩ : ∃ d, coeff d f ≠ 0 := by
    by_contra! h
    exact hf (MvPowerSeries.ext fun d ↦ (h d).trans (map_zero _).symm)
  let N := d.degree + 1
  let p := f.truncTotal N
  have hp : p ≠ 0 := by
    intro h
    apply hd
    simpa only [p,coeff_truncTotal _ (show d.degree < N from Nat.lt_succ_self _),AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply] using congrArg (fun z : MvPolynomial (Fin (n+1)) k ↦ z.coeff d) h
  obtain ⟨v,j,hv,hj,hdeg⟩ := PolynomialDirection.exists_direction p hp
  let q := MvPolynomial.aeval (PolynomialDirection.forms v) p
  have hN : N ≠ 0 := Nat.succ_ne_zero _
  have ht : truncTotal N (subst (shearedVars v) f) = q := by
    rw [truncTotal_subst_eq_truncTotal_truncTotal_subst (constant_shearedVars v),subst_poly]
    exact (truncTotal_coe_eq_self_iff _ hN).mpr (hdeg.trans_lt (totalDegree_truncTotal_lt f hN))
  let i : Fin (n+1) →₀ ℕ := Finsupp.single 0 j
  have hdim : i.degree < N :=
    (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hj)).trans_lt
      (hdeg.trans_lt (totalDegree_truncTotal_lt f hN))
  have hc : coeff i (subst (shearedVars v) f) ≠ 0 := by
    rw [← coeff_truncTotal _ hdim,ht]
    exact hj
  let e := (shear v hv).trans (MvPowerSeries.finSuccEquiv k n)
  refine ⟨e,fun h ↦ ?_⟩
  have h₀ : residue _ (PowerSeries.coeff j (e f)) = 0 := by
    simpa only [PowerSeries.coeff_map,map_zero] using congrArg (PowerSeries.coeff j) h
  have hnu : ¬ IsUnit (PowerSeries.coeff j (e f)) := (residue_eq_zero_iff _).mp h₀
  apply hnu
  apply isUnit_iff_constantCoeff.mpr
  apply isUnit_iff_ne_zero.mpr
  have hef : e f = finSuccEquiv k n (subst (shearedVars v) f) :=
    congrArg (finSuccEquiv k n) (substAlgHom_apply (admissible v) f)
  rw [← coeff_zero_eq_constantCoeff_apply,hef,
    coeff_coeff_finSuccEquiv]
  have hsingle : (0 : Fin n →₀ ℕ).cons j = i := by
    ext t
    refine Fin.cases ?_ (fun z ↦ ?_) t <;> simp [i]
  rwa [hsingle]
theorem factorial (k : Type*) [Field k] [Infinite k] (n : ℕ) : UniqueFactorizationMonoid (MvPowerSeries (Fin n) k) := by
  induction n with
  | zero =>
    exact (isEmptyEquiv (Fin 0) k).symm.toMulEquiv.uniqueFactorizationMonoid inferInstance
  | succ n ih =>
    have : IsDomain (MvPowerSeries (Fin n) k) := NoZeroDivisors.to_isDomain _
    have : IsDomain (MvPowerSeries (Fin (n+1)) k) := NoZeroDivisors.to_isDomain _
    have : IsAdicComplete (maximalIdeal (MvPowerSeries (Fin n) k)) (MvPowerSeries (Fin n) k) := by
      rw [maximal_vars]
      infer_instance
    refine {toWellFounded := wellFounded_dvdNotUnit, irreducible_iff_prime := ⟨?_,Prime.irreducible⟩}
    intro h
    obtain ⟨e,he⟩ := regular_direction _ h.ne_zero
    exact (MulEquiv.prime_iff e).mp (WeierstrassPrime.prime_of_regular ((MulEquiv.irreducible_iff e).mpr h) he)
end
end Submission.Obl.Mazur__hecke_field_factor_rational_point_height.SeriesFactorial
