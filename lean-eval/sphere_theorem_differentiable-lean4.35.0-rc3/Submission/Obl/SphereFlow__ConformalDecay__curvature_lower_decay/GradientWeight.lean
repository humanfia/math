import Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation.Global

/-!
# A weight for the reciprocal conformal factor

The upper bound for `exp (-w)` suffices for the weighted gradient estimate.
Unlike a bound for `w`, it does not impose a positive lower bound on the
diffusion coefficient.
-/

open Set Filter Topology
open scoped ContDiff

namespace Submission.Obl.SphereFlow__ConformalDecay__curvature_lower_decay

open Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation

section Algebra

/-- Above a fixed threshold, the negative quadratic term absorbs errors even
when its coefficient `h` approaches zero. -/
theorem reciprocal_gradient_absorption {H c C k : ℝ}
    (hH : 0 < H) (hc : 0 < c) (hC : 0 ≤ C) (hk : 0 ≤ k)
    (hcH : c * H ≤ 1 / 2) :
    ∃ Q : ℝ, 1 ≤ Q ∧ ∀ h q κ : ℝ,
      0 < h → h ≤ H → Q < q → κ ≤ C →
      -2 * k * q + C * (h ^ 4 + h ^ 2 * q) +
          c * q * (-k * h + κ * h ^ 3 - h * q) + c ^ 2 * h ^ 2 * q ^ 2 < 0 := by
  let D := C * (H ^ 3 + H + c * H ^ 2)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨max 1 (2 * D / c), le_max_left _ _, ?_⟩
  intro h q κ hh hhH hq hκ
  have hq1 : 1 < q := (le_max_left _ _).trans_lt hq
  have hq0 : 0 < q := lt_trans zero_lt_one hq1
  have hDq : 2 * D < c * q := by
    have h := (le_max_right 1 (2 * D / c)).trans_lt hq
    exact (div_lt_iff₀ hc).mp h |>.trans_eq (mul_comm q c)
  have hh2 : h ^ 2 ≤ H ^ 2 := pow_le_pow_left₀ hh.le hhH 2
  have hh3 : h ^ 3 ≤ H ^ 3 := pow_le_pow_left₀ hh.le hhH 3
  have h1 : C * h ^ 4 ≤ C * H ^ 3 * h * q := by
    calc C * h ^ 4 = C * h ^ 3 * h := by ring
      _ ≤ C * H ^ 3 * h := by gcongr
      _ ≤ C * H ^ 3 * h * q := le_mul_of_one_le_right (by positivity) hq1.le
  have h2 : C * (h ^ 2 * q) ≤ C * H * h * q := by
    have := mul_le_mul_of_nonneg_left hhH (show 0 ≤ C * h * q by positivity)
    nlinarith only [this]
  have h3 : c * q * κ * h ^ 3 ≤ c * C * H ^ 2 * h * q := by
    calc c * q * κ * h ^ 3 ≤ c * q * C * h ^ 3 := by gcongr
      _ = c * C * h ^ 2 * h * q := by ring
      _ ≤ c * C * H ^ 2 * h * q := by gcongr
  have h4 : c ^ 2 * h ^ 2 * q ^ 2 ≤ (c / 2) * h * q ^ 2 := by
    have hch : c * h ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hhH hc.le).trans hcH
    have := mul_le_mul_of_nonneg_right hch (show 0 ≤ c * h * q ^ 2 by positivity)
    nlinarith only [this]
  have h5 : D * h * q < (c / 2) * h * q ^ 2 := by
    have := mul_lt_mul_of_pos_right hDq (show 0 < h * q by positivity)
    nlinarith only [this]
  have h6 : 0 ≤ k * q := mul_nonneg hk hq0.le
  have h7 : 0 ≤ c * q * k * h := by positivity
  dsimp only [D] at h5
  nlinarith only [h1, h2, h3, h4, h5, h6, h7]

end Algebra

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : Module.Basis (Fin 2) ℝ E} {P : Fin 2 → Fin 2 → E → ℝ}
    {Γ : Fin 2 → Fin 2 → Fin 2 → E → ℝ} {Ω : Set E}

/-- At a maximum of `exp (c h) q`, the Laplacians of `q` and `h`
are controlled by the squared gradient of `h`. -/
theorem weighted_laplacian_at_max (hc : CoeffHyp b P Γ Ω)
    {h q : E → ℝ} (hh : ContDiffOn ℝ ∞ h Ω) (hq : ContDiffOn ℝ ∞ q Ω)
    {z : E} (hz : z ∈ Ω) (c : ℝ)
    (hm : IsLocalMax (fun y => Real.exp (c * h y) * q y) z) :
    lapOp b P Γ q z + c * q z * lapOp b P Γ h z ≤
      c ^ 2 * q z * gradSq b P h z := by
  have he : ContDiffOn ℝ ∞ (fun y => Real.exp (c * h y)) Ω := by fun_prop
  have hprod := he.mul hq
  have hdf := hm.fderiv_eq_zero
  have hd (i : Fin 2) : dd q (b i) z = -c * q z * dd h (b i) z := by
    have hzero : dd (fun y => Real.exp (c * h y) * q y) (b i) z = 0 := by
      simp only [dd, hdf, ContinuousLinearMap.zero_apply]
    rw [Boch.dd_mul (Boch.diffAt hc.isOpen he hz) (Boch.diffAt hc.isOpen hq hz),
      Boch.dd_exp_mul (Boch.diffAt hc.isOpen hh hz)] at hzero
    have hn := Real.exp_ne_zero (c * h z)
    apply (mul_left_cancel₀ hn)
    linear_combination hzero
  have hlap := Glo_lapOp_nonpos hc hprod hz hm
  rw [Boch.lapOp_mul hc he hq hz, Boch.lapOp_exp hc hh c hz] at hlap
  simp only [Boch.dd_exp_mul (Boch.diffAt hc.isOpen hh hz), hd] at hlap
  have hsum : (∑ i, ∑ j, P i j z * (Real.exp (c * h z) * (c * dd h (b i) z)) *
      (-c * q z * dd h (b j) z)) =
      -(Real.exp (c * h z) * c ^ 2 * q z * gradSq b P h z) := by
    simp only [gradSq, Fin.sum_univ_two]
    ring
  rw [hsum] at hlap
  apply (mul_le_mul_iff_right₀ (Real.exp_pos (c * h z))).mp
  nlinarith only [hlap]

end Chart

end Submission.Obl.SphereFlow__ConformalDecay__curvature_lower_decay

namespace Submission.Obl.SphereFlow__ConformalDecay__curvature_lower_decay

open Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation

/-- The errors in the Bochner identity retain powers of the reciprocal
conformal factor. Keeping these powers is essential when it is small. -/
theorem reciprocal_gradient_error {A h S p κ G R q : ℝ}
    (hA : 0 ≤ A) (hh : 0 ≤ h) (hS : 0 ≤ S) (hp : 0 ≤ p)
    (hκ : |κ| ≤ A) (hG : |G| ≤ 2 * A ^ 2 * (1 + 2 * A * p))
    (hR : |R| ≤ 2 * A ^ 2 * p) (hq : q = h ^ 2 * p) :
    -2 * h ^ 4 * S + 6 * h ^ 4 * κ * p - 2 * h ^ 4 * G - h ^ 4 * R ≤
      (6 * A + 6 * A ^ 2 + 8 * A ^ 3 + 1) * (h ^ 4 + h ^ 2 * q) := by
  have h1 := mul_le_mul_of_nonneg_right ((le_abs_self κ).trans hκ)
    (show 0 ≤ 6 * h ^ 4 * p by positivity)
  have h2 := mul_le_mul_of_nonneg_right ((neg_le_abs G).trans hG)
    (show 0 ≤ 2 * h ^ 4 by positivity)
  have h3 := mul_le_mul_of_nonneg_right ((neg_le_abs R).trans hR)
    (show 0 ≤ h ^ 4 by positivity)
  have h4 : 0 ≤ 2 * h ^ 4 * S := by positivity
  have hq0 : 0 ≤ q := hq ▸ mul_nonneg (sq_nonneg h) hp
  have h5 : 0 ≤ (6 * A + 2 * A ^ 2 + 8 * A ^ 3 + 1) * h ^ 4 := by positivity
  have h6 : 0 ≤ (4 * A ^ 2 + 1) * h ^ 2 * q := by positivity
  rw [hq] at h6 ⊢
  nlinarith only [h1, h2, h3, h4, h5, h6]

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : Module.Basis (Fin 2) ℝ E} {P : Fin 2 → Fin 2 → E → ℝ}
    {Γ : Fin 2 → Fin 2 → Fin 2 → E → ℝ} {Ω : Set E}

/-- The gradient square of the reciprocal conformal factor. -/
theorem gradSq_exp_neg (hc : CoeffHyp b P Γ Ω) {f : E → ℝ}
    (hf : ContDiffOn ℝ ∞ f Ω) {z : E} (hz : z ∈ Ω) :
    gradSq b P (fun y => Real.exp (-f y)) z =
      Real.exp (-2 * f z) * gradSq b P f z := by
  have he : Real.exp (-f z) * Real.exp (-f z) = Real.exp (-2 * f z) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hd (i : Fin 2) : dd (fun y => Real.exp (-f y)) (b i) z =
      Real.exp (-f z) * (-dd f (b i) z) := by
    rw [Boch.dd_exp (Boch.diffAt hc.isOpen hf.neg hz), Boch.dd_neg]
  simp only [gradSq, hd, Fin.sum_univ_two]
  rw [← he]
  ring

/-- The equation for `h = exp (-w)` in the background metric. -/
theorem hasDerivAt_reciprocal {κ : E → ℝ} {k a T : ℝ} {w : ℝ → E → ℝ}
    (hc : CoeffHyp b P Γ Ω) (hw : ChartSol b P Γ κ k Ω a T w)
    {t : ℝ} (ht : t ∈ Ioo a T) {z : E} (hz : z ∈ Ω) :
    HasDerivAt (fun s => Real.exp (-w s z))
      ((Real.exp (-w t z)) ^ 2 * lapOp b P Γ (fun y => Real.exp (-w t y)) z
        - k * Real.exp (-w t z) + κ z * (Real.exp (-w t z)) ^ 3 -
          Real.exp (-w t z) * (Real.exp (-2 * w t z) * gradSq b P (w t) z)) t := by
  have hs := Boch.slice_smooth hw.1 ht
  have hl := Boch.lapOp_exp hc hs (-1) hz
  simp only [neg_one_mul, neg_one_sq, one_mul] at hl
  have he : Real.exp (-2 * w t z) = Real.exp (-w t z) ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  refine ((hw.2 t ht z hz).neg.exp).congr_deriv ?_
  change _ = _
  rw [hl, he]
  dsimp [vfun]
  ring

end Chart

end Submission.Obl.SphereFlow__ConformalDecay__curvature_lower_decay
