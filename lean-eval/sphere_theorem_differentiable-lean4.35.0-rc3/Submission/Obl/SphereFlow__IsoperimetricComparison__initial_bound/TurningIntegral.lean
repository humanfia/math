import Mathlib

open Set MeasureTheory
open scoped Topology

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound

/-- Integrating a continuous logarithmic derivative reconstructs a nonzero
complex curve, with no choice of a branch of the logarithm. -/
theorem exp_integral_logDerivative {f f' : ℝ → ℂ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : Continuous f')
    (hne : ∀ t, f t ≠ 0) (a b : ℝ) :
    Complex.exp (∫ t in a..b, f' t / f t) = f b / f a := by
  have hc : Continuous (fun t => f' t / f t) :=
    hf'.div (continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt) hne
  let A : ℝ → ℂ := fun t => ∫ s in a..t, f' s / f s
  have hA (t : ℝ) : HasDerivAt A (f' t / f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a t)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hzero (t : ℝ) : HasDerivAt (fun s => Complex.exp (-A s) * f s) 0 t := by
    convert ((hA t).neg.cexp.mul (hf t)) using 1
    field_simp [hne t]
    ring
  have heq := is_const_of_deriv_eq_zero
    (fun t => (hzero t).differentiableAt) (fun t => (hzero t).deriv) b a
  have heq' : Complex.exp (-A b) * f b = f a := by simpa only [A, intervalIntegral.integral_same,
    neg_zero, Complex.exp_zero, one_mul] using heq
  apply (eq_div_iff (hne a)).mpr
  change Complex.exp (A b) * f a = f b
  calc
    _ = Complex.exp (A b) * (Complex.exp (-A b) * f b) := congrArg _ heq'.symm
    _ = f b := by rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel,
      Complex.exp_zero, one_mul]

/-- A closed regular complex curve has integral logarithmic derivative in
`2*pi*i*Z`. This is the integer period used in frame changes. -/
theorem integral_logDerivative_closed {f f' : ℝ → ℂ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : Continuous f')
    (hne : ∀ t, f t ≠ 0) {a b : ℝ} (hab : f b = f a) :
    ∃ n : ℤ, (∫ t in a..b, f' t / f t) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
  apply Complex.exp_eq_one_iff.mp
  rw [exp_integral_logDerivative hf hf' hne, hab, div_self (hne a)]

/-- An antipodal curve makes an odd number of full turns in a full period.
This elementary parity fact is sufficient for the short-boundary argument. -/
theorem integral_logDerivative_antipodal {f f' : ℝ → ℂ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : Continuous f')
    (hne : ∀ t, f t ≠ 0) (hanti : ∀ t, f (t + Real.pi) = -f t) :
    ∃ n : ℤ, (∫ t in (0 : ℝ)..(2 * Real.pi), f' t / f t) =
      ((2 * n + 1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
  have hc : Continuous (fun t => f' t / f t) :=
    hf'.div (continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt) hne
  have hdanti (t : ℝ) : f' (t + Real.pi) = -f' t := by
    have hh : HasDerivAt (fun s => f (s + Real.pi)) (f' (t + Real.pi)) t := by
      have ht : HasDerivAt (fun s : ℝ => s + Real.pi) 1 t :=
        (hasDerivAt_id' t).add_const Real.pi
      simpa only [Function.comp_def, one_smul] using (hf (t + Real.pi)).scomp t ht
    have heq : (fun s => f (s + Real.pi)) = (fun s => -f s) := funext hanti
    rw [heq] at hh
    exact hh.unique (hf t).neg
  have hp : Function.Periodic (fun t => f' t / f t) Real.pi := by
    intro t
    change f' (t + Real.pi) / f (t + Real.pi) = f' t / f t
    rw [hdanti, hanti, neg_div_neg_eq]
  have he : Complex.exp (∫ t in (0 : ℝ)..Real.pi, f' t / f t) =
      Complex.exp (Real.pi * Complex.I) := by
    rw [exp_integral_logDerivative hf hf' hne, Complex.exp_pi_mul_I]
    have ha : f Real.pi = -f 0 := by simpa using hanti 0
    rw [ha, neg_div, div_self (hne 0)]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  have hfull : (∫ t in (0 : ℝ)..(2 * Real.pi), f' t / f t) =
      2 * (∫ t in (0 : ℝ)..Real.pi, f' t / f t) := by
    simpa [two_smul, two_mul] using
      hp.intervalIntegral_add_zsmul_eq (2 : ℤ) 0 (fun a b => hc.intervalIntegrable a b)
  refine ⟨n, ?_⟩
  rw [hfull, hn]
  push_cast
  ring

/-- The integer logarithmic period is constant in any continuous connected
family of nonvanishing closed curves with continuous first derivatives. -/
theorem integral_logDerivative_constant
    {P : Type*} [TopologicalSpace P] [PreconnectedSpace P]
    {f f' : P → ℝ → ℂ} (hf : ∀ p t, HasDerivAt (f p) (f' p t) t)
    (hfc : Continuous (Function.uncurry f))
    (hf'c : Continuous (Function.uncurry f'))
    (hne : ∀ p t, f p t ≠ 0) {a b : ℝ} (hloop : ∀ p, f p b = f p a)
    (p q : P) :
    (∫ t in a..b, f' p t / f p t) = ∫ t in a..b, f' q t / f q t := by
  let c : ℂ := 2 * Real.pi * Complex.I
  have hc : c ≠ 0 := Complex.two_pi_I_ne_zero
  let J : P → ℂ := fun p => (∫ t in a..b, f' p t / f p t) / c
  have hJ : Continuous J := by
    apply Continuous.div_const
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact hf'c.div hfc (fun z => hne z.1 z.2)
  have hint (p : P) : J p ∈ range ((↑) : ℤ → ℂ) := by
    have hp : Continuous (f' p) :=
      hf'c.comp (continuous_const.prodMk continuous_id)
    obtain ⟨n, hn⟩ := integral_logDerivative_closed (hf p) hp (hne p) (hloop p)
    refine ⟨n, ?_⟩
    dsimp only [J]
    rw [hn]
    exact (mul_div_cancel_right₀ (n : ℂ) hc).symm
  have heq : J p = J q := isPreconnected_univ.constant_of_mapsTo
    Complex.isClosedEmbedding_intCast.isEmbedding.isDiscrete_range hJ.continuousOn
    (fun p _ => hint p) (mem_univ p) (mem_univ q)
  have hh := congrArg (fun z : ℂ => z * c) heq
  simpa only [J, div_mul_cancel₀ _ hc] using hh

end Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
