import Submission.Port.RealIrreducible
import Submission.Obl.transit_gate_passage.ResidueLimits
-- v4.36 port: heartbeats
set_option maxHeartbeats 4000000

/-!
# The logarithmic coordinate at a coalescing pair of roots

Writing the two large residues as one divided difference exhibits a continuous
extension when the roots coincide. Its value is the prescribed approximate
Fatou coordinate, once the prepared unit is normalized.
-/

open Complex Filter Topology

namespace Submission.Obl.transit_gate_passage

/-- The paired logarithms, extended to a double root by a divided difference. -/
noncomputable def regularizedLog (R : ℂ → ℂ) (k s t w : ℂ) : ℂ :=
  dslope (fun v => R v * Complex.log (k * (w - v))) s t +
    (Complex.log (k * (w - s)) + Complex.log (k * (w - t))) / 2

/-- At distinct roots the extension is exactly the original residue expression. -/
theorem regularizedLog_eq_residues (R : ℂ → ℂ) {k s t w : ℂ} (hst : s ≠ t) :
    regularizedLog R k s t w =
      (R s / (s - t) + 1 / 2) * Complex.log (k * (w - s)) +
      (-R t / (s - t) + 1 / 2) * Complex.log (k * (w - t)) := by
  rw [regularizedLog, dslope_of_ne _ hst.symm, slope_def_field]
  field_simp
  ring

private theorem hasDerivAt_log_product {R : ℂ → ℂ} {k w v : ℂ}
    (hR : DifferentiableAt ℂ R v) (hlog : k * (w - v) ∈ Complex.slitPlane) :
    HasDerivAt (fun x => R x * Complex.log (k * (w - x)))
      (deriv R v * Complex.log (k * (w - v)) + R v * ((-k) / (k * (w - v)))) v := by
  have hg := (Complex.hasDerivAt_log hlog).comp v
    (((hasDerivAt_const v w).sub (hasDerivAt_id v)).const_mul k)
  convert hR.hasDerivAt.mul hg using 1
  · rfl
  · simp only [zero_sub, mul_neg_one, div_eq_mul_inv, Function.comp_apply, Pi.sub_apply, id_eq]
    ring

/-- The value of the continuous extension at a double root. -/
theorem regularizedLog_same {R : ℂ → ℂ} {k z w : ℂ}
    (hR : DifferentiableAt ℂ R z) (hlog : k * (w - z) ∈ Complex.slitPlane) :
    regularizedLog R k z z w =
      (1 + deriv R z) * Complex.log (k * (w - z)) - R z / (w - z) := by
  have hn : k * (w - z) ≠ 0 := Complex.slitPlane_ne_zero hlog
  have hk := (mul_ne_zero_iff.mp hn).1
  have hw := (mul_ne_zero_iff.mp hn).2
  rw [regularizedLog, dslope_same, (hasDerivAt_log_product hR hlog).deriv]
  field_simp
  ring

/-- The incoming limit is exactly the prescribed principal-log coordinate. -/
theorem regularizedLog_same_incoming {R : ℂ → ℂ} {q β z w : ℂ}
    (hR : DifferentiableAt ℂ R z) (hR0 : R z = q⁻¹) (hD : 1 + deriv R z = β)
    (hlog : (-q) * (w - z) ∈ Complex.slitPlane) :
    regularizedLog R (-q) z z w =
      -1 / (q * (w - z)) - β * Complex.log (-1 / (q * (w - z))) := by
  rw [regularizedLog_same hR hlog, hR0, hD]
  have he : -1 / (q * (w - z)) = ((-q) * (w - z))⁻¹ := by
    simp [div_eq_mul_inv, mul_inv_rev]
  rw [he, Complex.log_inv _ (Complex.slitPlane_arg_ne_pi hlog)]
  simp only [mul_inv_rev, inv_neg, div_eq_mul_inv]
  ring

/-- The outgoing limit is exactly the prescribed principal-log coordinate. -/
theorem regularizedLog_same_outgoing {R : ℂ → ℂ} {q β z w : ℂ}
    (hR : DifferentiableAt ℂ R z) (hR0 : R z = q⁻¹) (hD : 1 + deriv R z = β)
    (hlog : q * (w - z) ∈ Complex.slitPlane) :
    regularizedLog R q z z w =
      -1 / (q * (w - z)) - β * Complex.log (-(-1 / (q * (w - z)))) := by
  rw [regularizedLog_same hR hlog, hR0, hD]
  have he : -(-1 / (q * (w - z))) = (q * (w - z))⁻¹ := by
    simp [div_eq_mul_inv]
  rw [he, Complex.log_inv _ (Complex.slitPlane_arg_ne_pi hlog)]
  simp only [mul_inv_rev, div_eq_mul_inv]
  ring

/-- A positive real part remains positive under inversion. -/
theorem slitPlane_inv_of_re_pos {v : ℂ} (hv : 0 < v.re) : v⁻¹ ∈ Complex.slitPlane := by
  have hv0 : v ≠ 0 := by intro he; simp [he] at hv
  apply Complex.mem_slitPlane_iff.mpr
  left
  rw [Complex.inv_re]
  exact div_pos hv (Complex.normSq_pos.mpr hv0)

theorem incoming_log_slitPlane {q z w : ℂ}
    (h : 0 < (-1 / (q * (w - z))).re) : (-q) * (w - z) ∈ Complex.slitPlane := by
  simpa [div_eq_mul_inv] using slitPlane_inv_of_re_pos h

theorem outgoing_log_slitPlane {q z w : ℂ}
    (h : (-1 / (q * (w - z))).re < 0) : q * (w - z) ∈ Complex.slitPlane := by
  have hp : 0 < (-(-1 / (q * (w - z)))).re := by simpa
  simpa [div_eq_mul_inv] using slitPlane_inv_of_re_pos hp

/-- The logarithmic extension depends continuously on the parameter, endpoint, and coalescing roots. -/
theorem continuousAt_regularizedLog {P : Type*} [PseudoMetricSpace P]
    {R : P → ℂ → ℂ} {c : P} {k z w : ℂ}
    (hR : ContinuousAt (fun p : P × ℂ => R p.1 p.2) (c, z))
    (hD : ContinuousAt (fun p : P × ℂ => deriv (R p.1) p.2) (c, z))
    (hF : ∀ᶠ p : P × ℂ in 𝓝 (c, z), DifferentiableAt ℂ (R p.1) p.2)
    (hlog : k * (w - z) ∈ Complex.slitPlane) :
    ContinuousAt (fun p : (P × ℂ) × ℂ × ℂ =>
      regularizedLog (R p.1.1) k p.2.1 p.2.2 p.1.2) ((c, w), z, z) := by
  let H : (P × ℂ) → ℂ → ℂ := fun a v => R a.1 v * Complex.log (k * (a.2 - v))
  have hp : Continuous (fun p : (P × ℂ) × ℂ => (p.1.1, p.2)) := by fun_prop
  have ha : Continuous (fun p : (P × ℂ) × ℂ => k * (p.1.2 - p.2)) := by fun_prop
  have hRc : ContinuousAt (fun p : (P × ℂ) × ℂ => R p.1.1 p.2) ((c, w), z) :=
    hR.comp_of_eq (hp.continuousAt (x := ((c, w), z))) rfl
  have hDc : ContinuousAt (fun p : (P × ℂ) × ℂ => deriv (R p.1.1) p.2) ((c, w), z) :=
    hD.comp_of_eq (hp.continuousAt (x := ((c, w), z))) rfl
  have hLc : ContinuousAt (fun p : (P × ℂ) × ℂ => Complex.log (k * (p.1.2 - p.2)))
      ((c, w), z) := (Complex.hasDerivAt_log hlog).continuousAt.comp_of_eq
        (ha.continuousAt (x := ((c, w), z))) rfl
  have he : ∀ᶠ p : (P × ℂ) × ℂ in 𝓝 ((c, w), z),
      DifferentiableAt ℂ (R p.1.1) p.2 ∧ k * (p.1.2 - p.2) ∈ Complex.slitPlane := by
    exact ((hp.continuousAt (x := ((c, w), z))).eventually hF).and
      ((ha.continuousAt (x := ((c, w), z))).eventually
        (Complex.isOpen_slitPlane.mem_nhds hlog))
  have hDH : ContinuousAt (fun p : (P × ℂ) × ℂ => deriv (H p.1) p.2) ((c, w), z) := by
    have hg := (hDc.mul hLc).add
      (hRc.mul ((continuousAt_const (y := -k)).div ha.continuousAt
        (Complex.slitPlane_ne_zero hlog)))
    apply hg.congr
    filter_upwards [he] with p hp
    exact (hasDerivAt_log_product hp.1 hp.2).deriv.symm
  have hFH : ∀ᶠ p : (P × ℂ) × ℂ in 𝓝 ((c, w), z), DifferentiableAt ℂ (H p.1) p.2 := by
    filter_upwards [he] with p hp
    exact (hasDerivAt_log_product hp.1 hp.2).differentiableAt
  have hds := continuousAt_family_dslope_of_eventually hFH hDH
  have hls : ContinuousAt (fun p : (P × ℂ) × ℂ × ℂ =>
      Complex.log (k * (p.1.2 - p.2.1))) ((c, w), z, z) :=
    (Complex.hasDerivAt_log hlog).continuousAt.comp_of_eq (by fun_prop) rfl
  have hlt : ContinuousAt (fun p : (P × ℂ) × ℂ × ℂ =>
      Complex.log (k * (p.1.2 - p.2.2))) ((c, w), z, z) :=
    (Complex.hasDerivAt_log hlog).continuousAt.comp_of_eq (by fun_prop) rfl
  exact hds.add ((hls.add hlt).div_const 2)

/-- Local uniformity in the endpoint follows from joint continuity of the extended expression. -/
theorem locally_uniform_regularizedLog {P : Type*} [PseudoMetricSpace P]
    {R : P → ℂ → ℂ} {c : P} {k z : ℂ}
    (hR : ContinuousAt (fun p : P × ℂ => R p.1 p.2) (c, z))
    (hD : ContinuousAt (fun p : P × ℂ => deriv (R p.1) p.2) (c, z))
    (hF : ∀ᶠ p : P × ℂ in 𝓝 (c, z), DifferentiableAt ℂ (R p.1) p.2) :
    TendstoLocallyUniformlyOn
      (fun p : P × ℂ × ℂ => fun w => regularizedLog (R p.1) k p.2.1 p.2.2 w)
      (fun w => regularizedLog (R c) k z z w) (𝓝 (c, z, z))
      {w : ℂ | k * (w - z) ∈ Complex.slitPlane} := by
  apply locally_uniform_of_joint_continuousAt
    (f := fun p : P × ℂ × ℂ => fun w => regularizedLog (R p.1) k p.2.1 p.2.2 w)
    (c := (c, z, z))
  · exact Complex.isOpen_slitPlane.preimage (by fun_prop)
  · intro w hw
    have hc := continuousAt_regularizedLog (R := R) (c := c) (k := k) (z := z) (w := w)
      hR hD hF hw
    exact hc.comp_of_eq
      (f := fun p : (P × ℂ × ℂ) × ℂ => ((p.1.1, p.2), p.1.2.1, p.1.2.2))
      (x := ((c, z, z), w)) (by fun_prop) rfl

/-- The same convergence is uniform on every compact endpoint window avoiding the log cut. -/
theorem uniformly_on_compact_regularizedLog {P : Type*} [PseudoMetricSpace P]
    {R : P → ℂ → ℂ} {c : P} {k z : ℂ} {K : Set ℂ}
    (hR : ContinuousAt (fun p : P × ℂ => R p.1 p.2) (c, z))
    (hD : ContinuousAt (fun p : P × ℂ => deriv (R p.1) p.2) (c, z))
    (hF : ∀ᶠ p : P × ℂ in 𝓝 (c, z), DifferentiableAt ℂ (R p.1) p.2)
    (hK : IsCompact K) (hcut : ∀ w ∈ K, k * (w - z) ∈ Complex.slitPlane) :
    TendstoUniformlyOn
      (fun p : P × ℂ × ℂ => fun w => regularizedLog (R p.1) k p.2.1 p.2.2 w)
      (fun w => regularizedLog (R c) k z z w) (𝓝 (c, z, z)) K :=
  (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
    ((locally_uniform_regularizedLog (R := R) (c := c) (k := k) (z := z) hR hD hF).mono hcut)

end Submission.Obl.transit_gate_passage
