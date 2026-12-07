import Submission.Port.RealIrreducible
import Submission.Obl.transit_gate_passage.ModelCoordinate
import Submission.Obl.transit_gate_passage.EndpointLimits

/-! Regular endpoint expressions for the normalized symmetric coordinate. -/

open Complex Filter Topology

namespace Submission.Obl.transit_gate_passage

theorem log_I_mul_of_re_pos {v : ℂ} (hv : 0 < v.re) :
    Complex.log (Complex.I * v) = Complex.log v + (Real.pi : ℂ) * Complex.I / 2 := by
  have hv0 : v ≠ 0 := by intro h; simp [h] at hv
  have ha := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hv))
  have harg : Complex.arg Complex.I + Complex.arg v ∈ Set.Ioc (-Real.pi) Real.pi := by
    simp only [Complex.arg_I, Set.mem_Ioc]
    constructor <;> linarith [Real.pi_pos]
  rw [Complex.log_mul Complex.I_ne_zero hv0 harg, Complex.log_I]
  ring

theorem log_neg_I_mul_of_re_pos {v : ℂ} (hv : 0 < v.re) :
    Complex.log (-Complex.I * v) = Complex.log v - (Real.pi : ℂ) * Complex.I / 2 := by
  have hv0 : v ≠ 0 := by intro h; simp [h] at hv
  have ha := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hv))
  have harg : Complex.arg (-Complex.I) + Complex.arg v ∈ Set.Ioc (-Real.pi) Real.pi := by
    simp only [Complex.arg_neg_I, Set.mem_Ioc]
    constructor <;> linarith [Real.pi_pos]
  rw [Complex.log_mul (neg_ne_zero.mpr Complex.I_ne_zero) hv0 harg, Complex.log_neg_I]
  ring

noncomputable def modelReciprocal (A : ℝ) (v : ℂ) : ℂ := 1 + (2 * (A : ℂ) - 1) * v

noncomputable def modelEndpoint (k : ℂ) (A h : ℝ) (v : ℂ) : ℂ :=
  regularizedLog (modelReciprocal A) k (Complex.I * (h : ℂ)) (-Complex.I * (h : ℂ)) v

theorem hasDerivAt_modelReciprocal (A : ℝ) (v : ℂ) :
    HasDerivAt (modelReciprocal A) (2 * (A : ℂ) - 1) v := by
  change HasDerivAt (fun x : ℂ => 1 + (2 * (A : ℂ) - 1) * x) (2 * (A : ℂ) - 1) v
  simpa only [id_eq, mul_one] using
    ((hasDerivAt_id v).const_mul (2 * (A : ℂ) - 1)).const_add 1

theorem modelEndpoint_eq_residues (A : ℝ) {h : ℝ} (hh : h ≠ 0) (k v : ℂ) :
    modelEndpoint k A h v =
      ((A : ℂ) - Complex.I / (2 * (h : ℂ))) * Complex.log (k * (v - Complex.I * (h : ℂ))) +
      ((A : ℂ) + Complex.I / (2 * (h : ℂ))) * Complex.log (k * (v + Complex.I * (h : ℂ))) := by
  have hhn : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  have hst : Complex.I * (h : ℂ) ≠ -Complex.I * (h : ℂ) := by
    intro he
    have hi := congrArg Complex.im he
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.neg_re, Complex.neg_im] at hi
    apply hh
    linarith
  rw [modelEndpoint, regularizedLog_eq_residues _ hst]
  have hs : modelReciprocal A (Complex.I * (h : ℂ)) /
      (Complex.I * (h : ℂ) - -Complex.I * (h : ℂ)) + 1 / 2 =
      (A : ℂ) - Complex.I / (2 * (h : ℂ)) := by
    unfold modelReciprocal
    rw [show Complex.I * (h : ℂ) - -Complex.I * (h : ℂ) = 2 * (h : ℂ) * Complex.I by ring]
    field_simp
    ring_nf
    simp
    ring
  have ht : -modelReciprocal A (-Complex.I * (h : ℂ)) /
      (Complex.I * (h : ℂ) - -Complex.I * (h : ℂ)) + 1 / 2 =
      (A : ℂ) + Complex.I / (2 * (h : ℂ)) := by
    unfold modelReciprocal
    rw [show Complex.I * (h : ℂ) - -Complex.I * (h : ℂ) = 2 * (h : ℂ) * Complex.I by ring]
    field_simp
    ring_nf
    simp
    ring
  rw [hs, ht]
  congr 2
  ring

/-- The incoming expression has no singular additive phase. -/
theorem modelCoordinate_incoming (A : ℝ) {h : ℝ} {v : ℂ} (hh : h ≠ 0) (hv : v.re < 0) :
    modelCoordinate A h v = modelEndpoint (-1) A h v := by
  have hs := log_neg_I_mul_of_re_pos (v := -(v - Complex.I * (h : ℂ))) (by simpa using hv)
  have ht := log_I_mul_of_re_pos (v := -(v + Complex.I * (h : ℂ))) (by simpa using hv)
  have hes : -Complex.I * -(v - Complex.I * (h : ℂ)) = (h : ℂ) + Complex.I * v := by
    ring_nf
    simp
  have het : Complex.I * -(v + Complex.I * (h : ℂ)) = (h : ℂ) - Complex.I * v := by
    ring_nf
    simp
  rw [hes] at hs
  rw [het] at ht
  rw [modelCoordinate, modelEndpoint_eq_residues A hh, hs, ht]
  simp only [neg_one_mul]
  ring_nf
  simp

/-- Subtracting the real transit time regularizes the outgoing expression. -/
theorem modelCoordinate_outgoing (A : ℝ) {h : ℝ} {v : ℂ} (hh : h ≠ 0) (hv : 0 < v.re) :
    modelCoordinate A h v - (Real.pi : ℂ) / (h : ℂ) = modelEndpoint 1 A h v := by
  have hs := log_I_mul_of_re_pos (v := v - Complex.I * (h : ℂ)) (by simpa using hv)
  have ht := log_neg_I_mul_of_re_pos (v := v + Complex.I * (h : ℂ)) (by simpa using hv)
  have hes : Complex.I * (v - Complex.I * (h : ℂ)) = (h : ℂ) + Complex.I * v := by
    ring_nf
    simp
  have het : -Complex.I * (v + Complex.I * (h : ℂ)) = (h : ℂ) - Complex.I * v := by
    ring_nf
    simp
  rw [hes] at hs
  rw [het] at ht
  rw [modelCoordinate, modelEndpoint_eq_residues A hh, hs, ht]
  simp only [one_mul]
  ring_nf
  simp

/-- Both endpoint expressions extend continuously through the coalescing roots. -/
theorem continuousAt_modelEndpoint {k v : ℂ} {A : ℝ} (hcut : k * v ∈ Complex.slitPlane) :
    ContinuousAt (fun p : ℝ × ℝ × ℂ => modelEndpoint k p.1 p.2.1 p.2.2) (A, 0, v) := by
  have hR : ContinuousAt (fun p : ℝ × ℂ => modelReciprocal p.1 p.2) (A, 0) := by
    unfold modelReciprocal
    fun_prop
  have hD : ContinuousAt (fun p : ℝ × ℂ => deriv (modelReciprocal p.1) p.2) (A, 0) := by
    simp only [(hasDerivAt_modelReciprocal _ _).deriv]
    fun_prop
  have hF : ∀ᶠ p : ℝ × ℂ in 𝓝 (A, 0), DifferentiableAt ℂ (modelReciprocal p.1) p.2 :=
    Filter.Eventually.of_forall fun p => (hasDerivAt_modelReciprocal _ _).differentiableAt
  have hc := continuousAt_regularizedLog hR hD hF (by simpa using hcut)
  apply hc.comp_of_eq
    (f := fun p : ℝ × ℝ × ℂ => ((p.1, p.2.2), Complex.I * (p.2.1 : ℂ), -Complex.I * (p.2.1 : ℂ)))
    (by fun_prop)
  simp

/-- The regular incoming value is the specified approximate Fatou coordinate. -/
theorem modelEndpoint_zero_incoming (A : ℝ) {v : ℂ} (hv : v.re < 0) :
    modelEndpoint (-1) A 0 v = -1 / v - (2 * (A : ℂ)) * Complex.log (-1 / v) := by
  have hc : (-1 : ℂ) * (v - 0) ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    simpa using hv
  have he := regularizedLog_same_incoming
    (R := modelReciprocal A) (q := (1 : ℂ)) (β := 2 * (A : ℂ)) (z := 0) (w := v)
    (hasDerivAt_modelReciprocal A 0).differentiableAt
    (by simp [modelReciprocal]) (by rw [(hasDerivAt_modelReciprocal _ _).deriv]; ring) hc
  simpa [modelEndpoint, neg_div] using he

/-- The regular outgoing value is the specified approximate Fatou coordinate. -/
theorem modelEndpoint_zero_outgoing (A : ℝ) {v : ℂ} (hv : 0 < v.re) :
    modelEndpoint 1 A 0 v = -1 / v - (2 * (A : ℂ)) * Complex.log (1 / v) := by
  have hc : (1 : ℂ) * (v - 0) ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    simpa using hv
  have he := regularizedLog_same_outgoing
    (R := modelReciprocal A) (q := (1 : ℂ)) (β := 2 * (A : ℂ)) (z := 0) (w := v)
    (hasDerivAt_modelReciprocal A 0).differentiableAt
    (by simp [modelReciprocal]) (by rw [(hasDerivAt_modelReciprocal _ _).deriv]; ring) hc
  simpa [modelEndpoint, neg_div] using he

end Submission.Obl.transit_gate_passage
