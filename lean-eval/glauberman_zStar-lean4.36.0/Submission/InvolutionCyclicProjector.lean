import Submission.InvolutionSpectralExactness

namespace Submission

noncomputable section

open scoped BigOperators

noncomputable def cyclicAverageProjection
    {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (C : Module.End k V) (n : ℕ) : Module.End k V :=
  (n : k)⁻¹ • ∑ i ∈ Finset.range n, C ^ i

theorem cyclicAverageProjection_commutes_generator
    {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (C : Module.End k V) (n : ℕ) (hCn : C ^ n = 1) :
    C * cyclicAverageProjection C n = cyclicAverageProjection C n := by
  let S : Module.End k V := ∑ i ∈ Finset.range n, C ^ i
  have hCS : C * S = S := by
    have hgeom := mul_geom_sum C n
    have hzero : (C - 1) * S = 0 := by
      simpa only [S, hCn, sub_self] using hgeom
    simpa only [sub_mul, one_mul, sub_eq_zero] using hzero
  dsimp only [cyclicAverageProjection]
  rw [mul_smul_comm, hCS]

theorem cyclicAverageProjection_apply_of_fixed
    {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (C : Module.End k V) (n : ℕ) (hn : (n : k) ≠ 0)
    {x : V} (hx : C x = x) :
    cyclicAverageProjection C n x = x := by
  have hpow : ∀ i : ℕ, (C ^ i) x = x := by
    intro i
    induction i with
    | zero => rfl
    | succ i hi =>
        rw [pow_succ, Module.End.mul_apply, hx, hi]
  rw [cyclicAverageProjection, LinearMap.smul_apply,
    LinearMap.sum_apply]
  simp_rw [hpow]
  rw [Finset.sum_const, Finset.card_range,
    ← Nat.cast_smul_eq_nsmul k n x]
  rw [smul_smul, inv_mul_cancel₀ hn, one_smul]

theorem cyclicAverageProjection_range_eq_eigenspace_one
    {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (C : Module.End k V) (n : ℕ) (hn : (n : k) ≠ 0)
    (hCn : C ^ n = 1) :
    LinearMap.range (cyclicAverageProjection C n) = C.eigenspace 1 := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [Module.End.mem_eigenspace_iff, one_smul]
    change C (cyclicAverageProjection C n x) = cyclicAverageProjection C n x
    exact LinearMap.congr_fun
      (cyclicAverageProjection_commutes_generator C n hCn) x
  · intro x hx
    rw [Module.End.mem_eigenspace_iff, one_smul] at hx
    exact ⟨x, cyclicAverageProjection_apply_of_fixed C n hn hx⟩

theorem cyclicAverageProjection_isIdempotent
    {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (C : Module.End k V) (n : ℕ) (hn : (n : k) ≠ 0)
    (hCn : C ^ n = 1) :
    IsIdempotentElem (cyclicAverageProjection C n) := by
  apply LinearMap.ext
  intro x
  apply cyclicAverageProjection_apply_of_fixed C n hn
  exact LinearMap.congr_fun
    (cyclicAverageProjection_commutes_generator C n hCn) x

theorem cyclicAverageProjection_commutes
    {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (T C : Module.End k V) (n : ℕ) (hcomm : T * C = C * T) :
    T * cyclicAverageProjection C n = cyclicAverageProjection C n * T := by
  have hTC : Commute T C := hcomm
  have hsum : Commute T (∑ i ∈ Finset.range n, C ^ i) :=
    Commute.sum_right (Finset.range n) (fun i ↦ C ^ i) T
      (fun i _ ↦ hTC.pow_right i)
  exact (hsum.smul_right (n : k)⁻¹).eq

noncomputable def cyclicEigenProjection
    {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (B : Module.End k V) (μ : k) (n : ℕ) : Module.End k V :=
  cyclicAverageProjection (μ⁻¹ • B) n

theorem cyclicEigenProjection_normalized_pow
    {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (B : Module.End k V) (μ : k) (n : ℕ)
    (hBn : B ^ n = 1) (hμn : μ ^ n = 1) :
    (μ⁻¹ • B) ^ n = 1 := by
  rw [smul_pow, inv_pow, hμn, inv_one, hBn, one_smul]

theorem cyclicEigenProjection_range_eq_eigenspace
    {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (B : Module.End k V) (μ : k) (n : ℕ)
    (hn : (n : k) ≠ 0) (hBn : B ^ n = 1) (hμn : μ ^ n = 1)
    (hμ : μ ≠ 0) :
    LinearMap.range (cyclicEigenProjection B μ n) = B.eigenspace μ := by
  rw [cyclicEigenProjection,
    cyclicAverageProjection_range_eq_eigenspace_one
      (μ⁻¹ • B) n hn
      (cyclicEigenProjection_normalized_pow B μ n hBn hμn)]
  ext x
  simp only [Module.End.mem_eigenspace_iff, one_smul,
    LinearMap.smul_apply]
  constructor
  · intro hx
    have h := congrArg (fun y : V ↦ μ • y) hx
    simpa only [smul_smul, mul_inv_cancel₀ hμ, one_smul] using h
  · intro hx
    have h := congrArg (fun y : V ↦ μ⁻¹ • y) hx
    simpa only [smul_smul, inv_mul_cancel₀ hμ, one_smul] using h

theorem cyclicEigenProjection_isIdempotent
    {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (B : Module.End k V) (μ : k) (n : ℕ)
    (hn : (n : k) ≠ 0) (hBn : B ^ n = 1) (hμn : μ ^ n = 1) :
    IsIdempotentElem (cyclicEigenProjection B μ n) := by
  exact cyclicAverageProjection_isIdempotent (μ⁻¹ • B) n hn
    (cyclicEigenProjection_normalized_pow B μ n hBn hμn)

theorem cyclicEigenProjection_commutes
    {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (T B : Module.End k V) (μ : k) (n : ℕ)
    (hcomm : T * B = B * T) :
    T * cyclicEigenProjection B μ n = cyclicEigenProjection B μ n * T := by
  exact cyclicAverageProjection_commutes T (μ⁻¹ • B) n
    ((show Commute T B from hcomm).smul_right μ⁻¹).eq

theorem odd_natCast_ne_zero_brauerField
    {n : ℕ} (hn : Odd n) : (n : BrauerField) ≠ 0 := by
  intro hzero
  exact hn.not_two_dvd_nat
    ((CharP.cast_eq_zero_iff BrauerField 2 n).mp hzero)

theorem cyclicEigenProjection_range_eq_eigenspace_brauerField
    {V : Type} [AddCommGroup V] [Module BrauerField V]
    (B : Module.End BrauerField V) (μ : BrauerField) (n : ℕ)
    (hn : Odd n) (hBn : B ^ n = 1) (hμn : μ ^ n = 1) :
    LinearMap.range (cyclicEigenProjection B μ n) = B.eigenspace μ := by
  have hμ : μ ≠ 0 := by
    intro hzero
    subst μ
    rw [zero_pow (hn.pos.ne')] at hμn
    exact zero_ne_one hμn
  exact cyclicEigenProjection_range_eq_eigenspace B μ n
    (odd_natCast_ne_zero_brauerField hn) hBn hμn hμ

theorem cyclicEigenProjection_isIdempotent_brauerField
    {V : Type} [AddCommGroup V] [Module BrauerField V]
    (B : Module.End BrauerField V) (μ : BrauerField) (n : ℕ)
    (hn : Odd n) (hBn : B ^ n = 1) (hμn : μ ^ n = 1) :
    IsIdempotentElem (cyclicEigenProjection B μ n) := by
  exact cyclicEigenProjection_isIdempotent B μ n
    (odd_natCast_ne_zero_brauerField hn) hBn hμn

end

end Submission
