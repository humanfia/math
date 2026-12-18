import Submission.Lib.CliffordJets
import Submission.Obl.Clifford__radialParametrizations.Lift

/-! # Smoothness and scaling of the lift through time zero -/

open CliffordGaussianReturn (X dot)
open Submission.Lib.CliffordProfile
open Submission.Lib.CliffordJacobi Submission.Lib.CliffordPolynomial Submission.Lib.CliffordJets
open Submission.Obl.Clifford__radialParametrizations
  (dotSmooth liftHomog sqscale positive)
open Filter Set
open scoped Topology ContDiff
set_option autoImplicit false
noncomputable section

namespace Submission.Obl.Clifford__gaussianGeometryLimit

variable {F : X → ℝ} {a : ℝ} {p : Point}

/-- Even on the negative side of the time coordinate, the lift is smooth
away from the vertex. Near the edge of the square root it vanishes locally
because any nonzero value would normalize into a fixed bounded set. -/
theorem lift_smooth (hf : SmoothCutoff F) : ContDiffOn ℝ ∞ (lift F) {0}ᶜ := by
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  by_cases h : 0 < dot p.1 p.1 + p.2
  · exact (radius_smooth h).mul (hf.1.contDiffAt.comp p (normalize_smooth h))
  obtain ⟨B, hB⟩ := hf.2.isCompact.bddAbove_image (dotSmooth.continuous.continuousOn)
  have ht : p.2 < 0 := lt_of_not_ge fun hs => h (positive hs hp)
  have hlt : (dot p.1 p.1 + p.2) * (max B 0 + 1) < dot p.1 p.1 := by
    rw [mul_add, mul_one]
    linarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) (le_max_right B 0)]
  have hc : Continuous (fun q : Point => dot q.1 q.1) := dotSmooth.continuous.comp continuous_fst
  apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
  filter_upwards [((hc.add continuous_snd).mul continuous_const).continuousAt.eventually_lt
    hc.continuousAt hlt] with q hq
  change (dot q.1 q.1 + q.2) * (max B 0 + 1) < dot q.1 q.1 at hq
  change radius q * F (normalize q) = 0
  by_cases hq' : 0 < dot q.1 q.1 + q.2
  · apply mul_eq_zero_of_right
    by_contra hn
    have hb : dot (normalize q) (normalize q) ≤ B :=
      hB (mem_image_of_mem _ (subset_tsupport F hn))
    rw [Submission.Lib.CliffordJets.normalize, sqscale, inv_pow, radius, Real.sq_sqrt hq'.le,
      inv_mul_le_iff₀ hq'] at hb
    exact hq.not_ge (hb.trans (mul_le_mul_of_nonneg_left
      ((le_max_left B 0).trans (le_add_of_nonneg_right zero_le_one)) hq'.le))
  · rw [radius, Real.sqrt_eq_zero_of_nonpos (le_of_not_gt hq'), zero_mul]

/-- Homogeneity holds on the whole ambient space. This permits ordinary
differentiation at time zero as well as at positive times. -/
theorem lift_rescale (F : X → ℝ) (ha : 0 < a) :
    lift F ∘ rescale a = a • lift F := by
  funext p
  exact congrFun (liftHomog (fun y _ => F y) p.1 p.2 ha) 0

theorem rescale_ne (hp : p ≠ 0) (ha : 0 < a) : rescale a p ≠ 0 := by
  change (a • p.1, a^2 * p.2) ≠ (0 : Point)
  simpa [Prod.ext_iff, ha.ne'] using hp

theorem lift_deriv_rescale (hf : SmoothCutoff F) (hp : p ≠ 0) (ha : 0 < a) (v : Point) :
    fderiv ℝ (lift F) (rescale a p) (rescale a v) = a * fderiv ℝ (lift F) p v := by
  have h₁ := (regular_near (lift_smooth hf) hp).self_of_nhds.differentiableAt (by simp)
  have h₂ := (regular_near (lift_smooth hf) (rescale_ne hp ha)).self_of_nhds.differentiableAt
    (by simp)
  have he := congrArg (fun H : Profile => fderiv ℝ H p) (lift_rescale F ha)
  rw [fderiv_comp p h₂ (rescale a).differentiableAt, (rescale a).fderiv,
    (h₁.hasFDerivAt.const_smul a).fderiv] at he
  exact DFunLike.congr_fun he v

theorem lift_gx_rescale (hf : SmoothCutoff F) (hp : p ≠ 0) (ha : 0 < a) :
    gx (lift F) (rescale a p) = gx (lift F) p := by
  funext j
  have he := lift_deriv_rescale hf hp ha (space j)
  have hv : rescale a (space j) = a • space j := Prod.ext rfl (by simp [rescale_snd, space])
  rw [hv, map_smul, smul_eq_mul] at he
  exact mul_left_cancel₀ ha.ne' he

/-- Both terms of the zero-parameter equation have weight minus one.
This identity also applies at the degenerate face. -/
theorem lift_equation_rescale (hf : SmoothCutoff F) (hp : p ≠ 0) (ha : 0 < a) :
    equation 0 (lift F) (rescale a p) = a⁻¹ * equation 0 (lift F) p := by
  have ht : ds (lift F) (rescale a p) = a⁻¹ * ds (lift F) p := by
    have he := lift_deriv_rescale hf hp ha timeDir
    have hv : rescale a timeDir = a^2 • timeDir := by
      apply Prod.ext
      · change a • (0 : X) = a^2 • (0 : X)
        simp
      · rfl
    rw [hv, map_smul, smul_eq_mul, sq, mul_assoc] at he
    apply mul_left_cancel₀ ha.ne'
    rw [mul_inv_cancel_left₀ ha.ne']
    exact mul_left_cancel₀ ha.ne' he
  have hxx (v : X) : fderiv ℝ (gx (lift F)) (rescale a p) (v,0) =
      a⁻¹ • fderiv ℝ (gx (lift F)) p (v,0) := by
    have he : gx (lift F) ∘ rescale a =ᶠ[𝓝 p] gx (lift F) :=
      (eventually_ne_nhds hp).mono fun _ h => lift_gx_rescale hf h ha
    have hd := he.fderiv_eq (𝕜 := ℝ)
    have hq := (regular_near (lift_smooth hf) (rescale_ne hp ha)).self_of_nhds
    rw [fderiv_comp p (gx_diff hq) (rescale a).differentiableAt, (rescale a).fderiv] at hd
    have hv : rescale a (v,0) = a • ((v,0) : Point) := Prod.ext rfl (by simp [rescale_snd])
    rw [← hd, ContinuousLinearMap.comp_apply, hv, map_smul, inv_smul_smul₀ ha.ne']
  simp only [equation, normalSq, traceTerm, normalTerm, velocity, mul_zero, zero_mul,
    add_zero, mul_one, lift_gx_rescale hf hp ha, ht, hxx, Pi.smul_apply,
    smul_eq_mul, dot_right, ← Finset.mul_sum]
  ring

end Submission.Obl.Clifford__gaussianGeometryLimit
