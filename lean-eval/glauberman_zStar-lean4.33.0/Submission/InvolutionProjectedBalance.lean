import Submission.InvolutionIntegralProjector

namespace Submission

noncomputable section

open scoped BigOperators

attribute [local instance] Fintype.ofFinite

theorem integralCyclicEigenProjection_apply_of_fixed
    {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    (B : Module.End R V) (μ : R) (n : ℕ)
    (hn : IsUnit (n : R)) (hμ : IsUnit μ)
    {x : V} (hx : ((↑hμ.unit⁻¹ : R) • B) x = x) :
    integralCyclicEigenProjection B μ n hn hμ x = x := by
  let C : Module.End R V := (↑hμ.unit⁻¹ : R) • B
  have hpow : ∀ i : ℕ, (C ^ i) x = x := by
    intro i
    induction i with
    | zero => rfl
    | succ i hi =>
        rw [pow_succ, Module.End.mul_apply, hx, hi]
  rw [integralCyclicEigenProjection, LinearMap.smul_apply,
    LinearMap.sum_apply]
  simp_rw [show ∀ i, ((((↑hμ.unit⁻¹ : R) • B) ^ i) x) = x from hpow]
  rw [Finset.sum_const, Finset.card_range,
    ← Nat.cast_smul_eq_nsmul R n x]
  rw [smul_smul, IsUnit.val_inv_mul hn, one_smul]

theorem integralCyclicEigenProjection_normalized_pow
    {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    (B : Module.End R V) (μ : R) (n : ℕ)
    (hBn : B ^ n = 1) (hμn : μ ^ n = 1)
    (hμ : IsUnit μ) :
    ((↑hμ.unit⁻¹ : R) • B) ^ n = 1 := by
  have hunitPow : hμ.unit ^ n = 1 := by
    apply Units.ext
    change μ ^ n = 1
    exact hμn
  have hinvPow : hμ.unit⁻¹ ^ n = 1 := by
    rw [inv_pow, hunitPow, inv_one]
  rw [smul_pow, ← Units.val_pow_eq_pow_val, hinvPow, Units.val_one,
    hBn, one_smul]

theorem integralCyclicEigenProjection_commutes_generator
    {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    (B : Module.End R V) (μ : R) (n : ℕ)
    (hn : IsUnit (n : R)) (hμ : IsUnit μ)
    (hBn : B ^ n = 1) (hμn : μ ^ n = 1) :
    ((↑hμ.unit⁻¹ : R) • B) *
        integralCyclicEigenProjection B μ n hn hμ =
      integralCyclicEigenProjection B μ n hn hμ := by
  let C : Module.End R V := (↑hμ.unit⁻¹ : R) • B
  let S : Module.End R V := ∑ i ∈ Finset.range n, C ^ i
  have hCn : C ^ n = 1 :=
    integralCyclicEigenProjection_normalized_pow B μ n hBn hμn hμ
  have hCS : C * S = S := by
    have hgeom := mul_geom_sum C n
    have hzero : (C - 1) * S = 0 := by
      simpa only [S, hCn, sub_self] using hgeom
    simpa only [sub_mul, one_mul, sub_eq_zero] using hzero
  dsimp only [integralCyclicEigenProjection]
  rw [mul_smul_comm, hCS]

theorem integralCyclicEigenProjection_isIdempotent
    {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    (B : Module.End R V) (μ : R) (n : ℕ)
    (hn : IsUnit (n : R)) (hμ : IsUnit μ)
    (hBn : B ^ n = 1) (hμn : μ ^ n = 1) :
    IsIdempotentElem (integralCyclicEigenProjection B μ n hn hμ) := by
  apply LinearMap.ext
  intro x
  apply integralCyclicEigenProjection_apply_of_fixed B μ n hn hμ
  exact LinearMap.congr_fun
    (integralCyclicEigenProjection_commutes_generator
      B μ n hn hμ hBn hμn) x

theorem integralCyclicEigenProjection_commutes
    {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    (T B : Module.End R V) (μ : R) (n : ℕ)
    (hn : IsUnit (n : R)) (hμ : IsUnit μ)
    (hcomm : T * B = B * T) :
    T * integralCyclicEigenProjection B μ n hn hμ =
      integralCyclicEigenProjection B μ n hn hμ * T := by
  have hTB : Commute T B := hcomm
  have hnormalized : Commute T ((↑hμ.unit⁻¹ : R) • B) :=
    hTB.smul_right (↑hμ.unit⁻¹ : R)
  have hsum : Commute T
      (∑ i ∈ Finset.range n, (((↑hμ.unit⁻¹ : R) • B) ^ i)) :=
    Commute.sum_right (Finset.range n)
      (fun i ↦ (((↑hμ.unit⁻¹ : R) • B) ^ i)) T
      (fun i _ ↦ hnormalized.pow_right i)
  exact (hsum.smul_right (↑hn.unit⁻¹ : R)).eq

theorem finrank_range_baseChange_eq_of_idempotent
    {R k M : Type} [CommRing R] [Field k] [Algebra R k]
    [StrongRankCondition R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Free R M]
    (P : Module.End R M) (hP : IsIdempotentElem P)
    [Module.Finite R (LinearMap.range P)]
    [Module.Free R (LinearMap.range P)] :
    Module.finrank k (LinearMap.range (P.baseChange k)) =
      Module.finrank R (LinearMap.range P) := by
  calc
    Module.finrank k (LinearMap.range (P.baseChange k)) =
        Module.finrank k (TensorProduct R k (LinearMap.range P)) :=
      (idempotentRangeBaseChangeEquiv P hP).finrank_eq.symm
    _ = Module.finrank R (LinearMap.range P) := Module.finrank_baseChange

theorem fraction_projected_involution_ranges_balanced
    {R k K M : Type} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R]
    [Field k] [Algebra R k] [CharP k 2]
    [Field K] [Algebra R K] [Module.Flat R K]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Free R M]
    (A P : Module.End R M) (hA : A * A = 1)
    (hP : IsIdempotentElem P) (hcomm : A * P = P * A)
    (htwo : (2 : K) ≠ 0)
    (hhalf : 2 * Module.finrank k
        (LinearMap.range (((LinearMap.id + A) * P).baseChange k)) =
      Module.finrank k (LinearMap.range (P.baseChange k))) :
    Module.finrank K
        (LinearMap.range (((LinearMap.id + A) * P).baseChange K)) =
      Module.finrank K
        (LinearMap.range (((LinearMap.id - A) * P).baseChange K)) := by
  let plus : Module.End R M := (LinearMap.id + A) * P
  let minus : Module.End R M := (LinearMap.id - A) * P
  let Q : Module.End K (TensorProduct R K M) := P.baseChange K
  have hminusResidue : minus.baseChange k = plus.baseChange k := by
    dsimp only [minus, plus]
    rw [LinearMap.baseChange_mul, LinearMap.baseChange_mul,
      LinearMap.baseChange_sub, LinearMap.baseChange_add]
    congr 1
    apply LinearMap.ext
    intro x
    simp only [LinearMap.sub_apply, LinearMap.add_apply]
    rw [sub_eq_add_neg, ← neg_one_smul k ((A.baseChange k) x),
      CharTwo.neg_eq (1 : k), one_smul]
  have hplusLe := finrank_range_baseChange_le_integral
    (S := k) plus
  have hminusLe := finrank_range_baseChange_le_integral
    (S := k) minus
  have hplusFraction := finrank_range_fraction_baseChange
    (K := K) plus
  have hminusFraction := finrank_range_fraction_baseChange
    (K := K) minus
  have hAK : A.baseChange K * A.baseChange K = 1 := by
    rw [← LinearMap.baseChange_mul, hA,
      LinearMap.baseChange_one]
  have hPplus : P * (LinearMap.id + A) = (LinearMap.id + A) * P := by
    rw [← Module.End.one_eq_id, mul_add, add_mul, mul_one, one_mul, hcomm]
  have hPminus : P * (LinearMap.id - A) = (LinearMap.id - A) * P := by
    rw [← Module.End.one_eq_id, mul_sub, sub_mul, mul_one, one_mul, hcomm]
  have hplusFactor : plus.baseChange K =
      Q * (LinearMap.id + A).baseChange K := by
    dsimp only [plus, Q]
    rw [← LinearMap.baseChange_mul, hPplus]
  have hminusFactor : minus.baseChange K =
      Q * (LinearMap.id - A).baseChange K := by
    dsimp only [minus, Q]
    rw [← LinearMap.baseChange_mul, hPminus]
  have hplusRange : LinearMap.range (plus.baseChange K) ≤
      LinearMap.range Q := by
    rw [hplusFactor]
    exact LinearMap.range_comp_le_range _ _
  have hminusRange : LinearMap.range (minus.baseChange K) ≤
      LinearMap.range Q := by
    rw [hminusFactor]
    exact LinearMap.range_comp_le_range _ _
  have hplusEigen : LinearMap.range (plus.baseChange K) ≤
      Module.End.eigenspace (A.baseChange K) 1 := by
    rw [← involution_one_add_range_eq_eigenspace_one
      (A.baseChange K) hAK htwo]
    dsimp only [plus]
    rw [LinearMap.baseChange_mul, LinearMap.baseChange_add,
      LinearMap.baseChange_id]
    exact LinearMap.range_comp_le_range (P.baseChange K)
      (LinearMap.id + A.baseChange K)
  have hminusEigen : LinearMap.range (minus.baseChange K) ≤
      Module.End.eigenspace (A.baseChange K) (-1) := by
    rw [← involution_one_sub_range_eq_eigenspace_neg_one
      (A.baseChange K) hAK htwo]
    dsimp only [minus]
    rw [LinearMap.baseChange_mul, LinearMap.baseChange_sub,
      LinearMap.baseChange_id]
    exact LinearMap.range_comp_le_range (P.baseChange K)
      (LinearMap.id - A.baseChange K)
  have hinter : LinearMap.range (plus.baseChange K) ⊓
      LinearMap.range (minus.baseChange K) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hxplus := hplusEigen hx.1
    have hxminus := hminusEigen hx.2
    rw [Module.End.mem_eigenspace_iff, one_smul] at hxplus
    rw [Module.End.mem_eigenspace_iff, neg_smul, one_smul] at hxminus
    have hxneg : x = -x := hxplus.symm.trans hxminus
    have htwoX : (2 : K) • x = 0 := by
      rw [two_smul]
      calc
        x + x = -x + x := congrArg (· + x) hxneg
        _ = 0 := neg_add_cancel x
    exact (smul_eq_zero.mp htwoX).resolve_left htwo
  have hsup : LinearMap.range (plus.baseChange K) ⊔
      LinearMap.range (minus.baseChange K) ≤ LinearMap.range Q :=
    sup_le hplusRange hminusRange
  have hsum : Module.finrank K (LinearMap.range (plus.baseChange K)) +
      Module.finrank K (LinearMap.range (minus.baseChange K)) ≤
      Module.finrank K (LinearMap.range Q) := by
    rw [← Submodule.finrank_sup_add_finrank_inf_eq,
      hinter]
    simpa only [finrank_bot, add_zero] using Submodule.finrank_mono hsup
  have hPResidue : Module.finrank k (LinearMap.range (P.baseChange k)) =
      Module.finrank R (LinearMap.range P) :=
    finrank_range_baseChange_eq_of_idempotent P hP
  have hPFraction : Module.finrank K (LinearMap.range Q) =
      Module.finrank R (LinearMap.range P) := by
    dsimp only [Q]
    exact finrank_range_baseChange_eq_of_idempotent P hP
  have hhalf' : 2 * Module.finrank k
        (LinearMap.range (plus.baseChange k)) =
      Module.finrank K (LinearMap.range Q) := by
    exact hhalf.trans (hPResidue.trans hPFraction.symm)
  have hplusLower : Module.finrank k
        (LinearMap.range (plus.baseChange k)) ≤
      Module.finrank K (LinearMap.range (plus.baseChange K)) :=
    hplusLe.trans_eq hplusFraction.symm
  have hminusLower : Module.finrank k
        (LinearMap.range (plus.baseChange k)) ≤
      Module.finrank K (LinearMap.range (minus.baseChange K)) := by
    rw [← hminusResidue]
    exact hminusLe.trans_eq hminusFraction.symm
  change Module.finrank K (LinearMap.range (plus.baseChange K)) =
    Module.finrank K (LinearMap.range (minus.baseChange K))
  omega

noncomputable def restrictedEndomorphismRangeToProductRange
    {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (T P : Module.End k V) (hcomm : T * P = P * T) :
    LinearMap.range (endomorphismOnRangeOfCommute T P hcomm) →ₗ[k]
      LinearMap.range (T * P) where
  toFun y := ⟨y.1.1, by
    obtain ⟨x, hx⟩ := y.property
    obtain ⟨z, hz⟩ := x.property
    refine ⟨z, ?_⟩
    have hval := congrArg Subtype.val hx
    simpa only [endomorphismOnRangeOfCommute_coe,
      Module.End.mul_apply, hz] using hval⟩
  map_add' x y := rfl
  map_smul' r x := rfl

theorem restrictedEndomorphismRangeToProductRange_bijective
    {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (T P : Module.End k V) (hcomm : T * P = P * T) :
    Function.Bijective (restrictedEndomorphismRangeToProductRange T P hcomm) := by
  constructor
  · intro x y hxy
    have hval : x.1.1 = y.1.1 := by
      exact congrArg (fun z : LinearMap.range (T * P) ↦ (z : V)) hxy
    exact Subtype.ext (Subtype.ext hval)
  · intro y
    obtain ⟨z, hz⟩ := y.property
    let x : LinearMap.range P := ⟨P z, LinearMap.mem_range_self P z⟩
    let w : LinearMap.range P :=
      endomorphismOnRangeOfCommute T P hcomm x
    let yw : LinearMap.range (endomorphismOnRangeOfCommute T P hcomm) :=
      ⟨w, ⟨x, rfl⟩⟩
    refine ⟨yw, ?_⟩
    apply Subtype.ext
    dsimp only [restrictedEndomorphismRangeToProductRange, yw, w, x]
    exact hz

noncomputable def restrictedEndomorphismRangeEquivProductRange
    {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (T P : Module.End k V) (hcomm : T * P = P * T) :
    LinearMap.range (endomorphismOnRangeOfCommute T P hcomm) ≃ₗ[k]
      LinearMap.range (T * P) :=
  LinearEquiv.ofBijective (restrictedEndomorphismRangeToProductRange T P hcomm)
    (restrictedEndomorphismRangeToProductRange_bijective T P hcomm)

theorem restrictedEndomorphismRange_finrank_eq_productRange
    {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V]
    (T P : Module.End k V) (hcomm : T * P = P * T) :
    Module.finrank k
        (LinearMap.range (endomorphismOnRangeOfCommute T P hcomm)) =
      Module.finrank k (LinearMap.range (T * P)) :=
  (restrictedEndomorphismRangeEquivProductRange T P hcomm).finrank_eq

theorem linearEquiv_symm_conj_eq_of_intertwines
    {k M N : Type} [Field k]
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (E : M ≃ₗ[k] N) (T : Module.End k N) (S : Module.End k M)
    (hinter : E.toLinearMap.comp S = T.comp E.toLinearMap) :
    E.symm.conj T = S := by
  apply LinearMap.ext
  intro x
  apply E.injective
  change E (E.symm (T (E x))) = E (S x)
  rw [E.apply_symm_apply]
  exact (LinearMap.congr_fun hinter x).symm

end

end Submission
