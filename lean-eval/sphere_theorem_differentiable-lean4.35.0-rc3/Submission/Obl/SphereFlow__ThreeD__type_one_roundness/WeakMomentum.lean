import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.WeakDerivative

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness
open Set MeasureTheory
open scoped ContDiff Topology

/-- The primitive of a locally integrable force satisfies the weak derivative
identity against smooth tests supported in a bounded interval. -/
theorem integral_test_deriv_mul_primitive
    {q φ : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hq : LocallyIntegrable q volume)
    (hφ : ContDiff ℝ ∞ φ) (hφs : tsupport φ ⊆ Ioo a b) :
    (∫ x : ℝ, deriv φ x * (∫ t in a..x, q t)) = -(∫ x : ℝ, φ x * q x) := by
  let Q : ℝ → ℝ := fun x => ∫ t in a..x, q t
  have hi : IntervalIntegrable q volume a b :=
    (hq.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  have hQ : AbsolutelyContinuousOnInterval Q a b :=
    hi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hφac : AbsolutelyContinuousOnInterval φ a b :=
    (hφ.of_le (by simp) : ContDiff ℝ 1 φ).contDiffOn.absolutelyContinuousOnInterval
  have hzero : ∀ x, x ∉ Ioo a b → φ x = 0 := by
    intro x hx
    apply image_eq_zero_of_notMem_tsupport
    exact fun hm => hx (hφs hm)
  have hI := hφac.integral_deriv_mul_eq_sub hQ
  have hQae : ∀ᵐ x : ℝ, deriv Q x = q x := by
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hq] with x hx
    exact (hx a).deriv
  have hEq : (∫ x in a..b, deriv φ x * Q x + φ x * deriv Q x) =
      (∫ x in a..b, deriv φ x * Q x + φ x * q x) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hQae] with x hx _
    rw [hx]
  rw [hEq, hzero b (by simp), hzero a (by simp)] at hI
  simp only [zero_mul, sub_self] at hI
  have hi₁ : IntervalIntegrable (fun x => deriv φ x * Q x) volume a b :=
    hφac.intervalIntegrable_deriv.mul_continuousOn hQ.continuousOn
  have hi₂ : IntervalIntegrable (fun x => φ x * q x) volume a b :=
    hi.continuousOn_mul hφ.continuous.continuousOn
  rw [intervalIntegral.integral_add hi₁ hi₂] at hI
  have he₁ : (∫ x in a..b, deriv φ x * Q x) = ∫ x : ℝ, deriv φ x * Q x := by
    rw [intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hxφ : x ∉ tsupport φ := fun hm => hx (Ioo_subset_Icc_self (hφs hm))
    rw [deriv_of_notMem_tsupport hxφ, zero_mul]
  have he₂ : (∫ x in a..b, φ x * q x) = ∫ x : ℝ, φ x * q x := by
    rw [intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [hzero x (fun hm => hx (Ioo_subset_Icc_self hm)), zero_mul]
  rw [he₁, he₂] at hI
  exact eq_neg_of_add_eq_zero_left hI

/-- Locally integrable momentum with a locally integrable weak derivative has a
continuous representative. This is the first regularity step in the variational
construction of a smooth minimizing geodesic. -/
theorem weak_derivative_ae_eq_continuous
    {p q : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hp : LocallyIntegrable p volume) (hq : LocallyIntegrable q volume)
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b →
      (∫ x : ℝ, deriv φ x * p x) = -(∫ x : ℝ, φ x * q x)) :
    ∃ P : ℝ → ℝ, Continuous P ∧ ∀ᵐ x : ℝ, x ∈ Ioo a b → p x = P x := by
  let Q : ℝ → ℝ := fun x => ∫ t in a..x, q t
  have hQc : Continuous Q := intervalIntegral.continuous_primitive
    (fun s t => (hq.integrableOn_isCompact isCompact_uIcc).intervalIntegrable) a
  have hQloc : LocallyIntegrable Q volume := hQc.locallyIntegrable
  have hzero : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b → ∫ x : ℝ, deriv φ x • (p x - Q x) = 0 := by
    intro φ hφ hφc hφs
    simp only [smul_eq_mul, mul_sub]
    have hdc : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
    have hi₁ := hp.integrable_smul_left_of_hasCompactSupport hdc hφc.deriv
    have hi₂ := hQloc.integrable_smul_left_of_hasCompactSupport hdc hφc.deriv
    simp only [smul_eq_mul] at hi₁ hi₂
    dsimp only [Q]
    rw [integral_sub hi₁ hi₂, hweak φ hφ hφc hφs,
      integral_test_deriv_mul_primitive hab hq hφ hφs, sub_self]
  obtain ⟨c, hc⟩ := weak_derivative_zero_ae_const hab (hp.sub hQloc) hzero
  refine ⟨fun x => Q x + c, hQc.add continuous_const, ?_⟩
  filter_upwards [hc] with x hx
  intro hxab
  have he : p x - Q x = c := hx hxab
  linarith


/-- Coordinatewise weak derivative identities give a continuous representative
for a countable tuple of momenta. -/
theorem weak_derivative_pi_ae_eq_continuous
    {ι : Type*} [Countable ι] {p q : ℝ → ι → ℝ} {a b : ℝ} (hab : a < b)
    (hp : ∀ i, LocallyIntegrable (fun x => p x i) volume)
    (hq : ∀ i, LocallyIntegrable (fun x => q x i) volume)
    (hweak : ∀ i, ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b →
      (∫ x : ℝ, deriv φ x * p x i) = -(∫ x : ℝ, φ x * q x i)) :
    ∃ P : ℝ → ι → ℝ, Continuous P ∧ ∀ᵐ x : ℝ, x ∈ Ioo a b → p x = P x := by
  choose P hPc hPe using fun i => weak_derivative_ae_eq_continuous hab (hp i) (hq i) (hweak i)
  refine ⟨fun x i => P i x, continuous_pi hPc, ?_⟩
  filter_upwards [ae_all_iff.mpr hPe] with x hx
  intro hxab
  funext i
  exact hx i hxab

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
