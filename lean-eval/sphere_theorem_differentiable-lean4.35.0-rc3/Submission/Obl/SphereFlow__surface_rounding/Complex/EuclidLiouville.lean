import Mathlib

/-!
# Euclidean identities for the spherical potential
-/

open InnerProductSpace
open scoped ContDiff Topology

namespace Submission.Obl.SphereFlow__surface_rounding.Complex

open Laplacian Filter

/-! ## The Laplacian on `ℂ` through second directional derivatives -/

/-- The Laplacian on `ℂ` as a sum of two second directional derivatives. -/
theorem laplacian_eq_fderiv_fderiv {H : ℂ → ℝ} {z : ℂ} (_hH : ContDiffAt ℝ 2 H z) :
    Δ H z = fderiv ℝ (fderiv ℝ H) z 1 1 + fderiv ℝ (fderiv ℝ H) z Complex.I Complex.I := by
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp [iteratedFDeriv_two_apply]

/-- The real line `s ↦ z + s v` through `z` in direction `v`. -/
theorem hasDerivAt_line (z v : ℂ) (t : ℝ) : HasDerivAt (fun s : ℝ ↦ z + s • v) v t := by
  simpa using ((hasDerivAt_id t).smul_const v).const_add z

/-- For a `C²` function `H`, the derivative of `t ↦ H (z + t v)` has derivative
`D²H(z)(v, v)` at `t = 0`. -/
theorem hasDerivAt_deriv_line {H : ℂ → ℝ} {z : ℂ} (v : ℂ) (hH : ContDiffAt ℝ 2 H z) :
    HasDerivAt (deriv (fun t : ℝ ↦ H (z + t • v))) (fderiv ℝ (fderiv ℝ H) z v v) 0 := by
  have hev : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ H w :=
    (hH.eventually (by simp)).mono fun w hw ↦ hw.differentiableAt (by simp)
  have hcont : Tendsto (fun s : ℝ ↦ z + s • v) (𝓝 0) (𝓝 z) := by
    simpa using (hasDerivAt_line z v 0).continuousAt.tendsto
  have hev' : deriv (fun s : ℝ ↦ H (z + s • v)) =ᶠ[𝓝 0] fun t ↦ fderiv ℝ H (z + t • v) v := by
    filter_upwards [hcont.eventually hev] with t ht
    exact (ht.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_line z v t)).deriv
  have h2 : DifferentiableAt ℝ (fderiv ℝ H) z :=
    (hH.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have h3 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ H (z + t • v)) (fderiv ℝ (fderiv ℝ H) z v) 0 := by
    have h2' : HasFDerivAt (fderiv ℝ H) (fderiv ℝ (fderiv ℝ H) z) (z + (0 : ℝ) • v) := by
      simpa using h2.hasFDerivAt
    exact h2'.comp_hasDerivAt (0 : ℝ) (hasDerivAt_line z v 0)
  have h4 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ H (z + t • v) v)
      (fderiv ℝ (fderiv ℝ H) z v v) 0 := by
    simpa using h3.clm_apply (hasDerivAt_const (0 : ℝ) v)
  exact h4.congr_of_eventuallyEq hev'

/-- The second directional derivative of a `C²` function as a one-variable second derivative. -/
theorem fderiv_fderiv_eq_deriv_deriv {H : ℂ → ℝ} {z : ℂ} (v : ℂ) (hH : ContDiffAt ℝ 2 H z) :
    fderiv ℝ (fderiv ℝ H) z v v = deriv (deriv (fun t : ℝ ↦ H (z + t • v))) 0 :=
  (hasDerivAt_deriv_line v hH).deriv.symm

/-- Computing a second directional derivative of a `C²` function from explicit derivatives of
`t ↦ H (z + t v)`. -/
theorem fderiv_fderiv_eq_of_hasDerivAt {H : ℂ → ℝ} {z : ℂ} (v : ℂ) (hH : ContDiffAt ℝ 2 H z)
    {g : ℝ → ℝ} {c : ℝ}
    (hg : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun s : ℝ ↦ H (z + s • v)) (g t) t)
    (hc : HasDerivAt g c 0) :
    fderiv ℝ (fderiv ℝ H) z v v = c := by
  have h : deriv (fun s : ℝ ↦ H (z + s • v)) =ᶠ[𝓝 0] g := hg.mono fun t ht ↦ ht.deriv
  exact ((hasDerivAt_deriv_line v hH).congr_of_eventuallyEq h.symm).unique hc

/-! ## The second derivative test -/

/-- One-variable second derivative test: at a local maximum the second derivative is `≤ 0`. -/
theorem deriv_deriv_nonpos_of_isLocalMax {g : ℝ → ℝ} (hmax : IsLocalMax g 0)
    (hcont : ContinuousAt g 0) : deriv (deriv g) 0 ≤ 0 := by
  by_contra hpos
  replace hpos := not_le.mp hpos
  have hmin : IsLocalMin g 0 := isLocalMin_of_deriv_deriv_pos hpos hmax.deriv_eq_zero hcont
  have hconst : g =ᶠ[𝓝 0] fun _ ↦ g 0 := by
    filter_upwards [hmax, hmin] with t h1 h2
    exact le_antisymm h1 h2
  have h0 : deriv g =ᶠ[𝓝 0] fun _ ↦ 0 := by
    simpa using hconst.deriv
  rw [h0.deriv_eq] at hpos
  simp at hpos

/-- Second derivative test: at a local maximum of a `C²` function the Laplacian is `≤ 0`. -/
theorem laplacian_nonpos_of_isLocalMax {H : ℂ → ℝ} {z : ℂ} (hH : ContDiffAt ℝ 2 H z)
    (hmax : IsLocalMax H z) : Δ H z ≤ 0 := by
  have key : ∀ v : ℂ, fderiv ℝ (fderiv ℝ H) z v v ≤ 0 := by
    intro v
    rw [fderiv_fderiv_eq_deriv_deriv v hH]
    apply deriv_deriv_nonpos_of_isLocalMax
    · have hmax' : IsLocalMax H (z + (0 : ℝ) • v) := by simpa using hmax
      exact IsLocalMax.comp_continuous (g := fun s : ℝ ↦ z + s • v) (b := 0) hmax'
        (hasDerivAt_line z v 0).continuousAt
    · exact hH.continuousAt.comp_of_eq (hasDerivAt_line z v 0).continuousAt (by simp)
  rw [laplacian_eq_fderiv_fderiv hH]
  linarith [key 1, key Complex.I]

/-! ## `log |a|²` for a holomorphic `a` -/

theorem contDiffAt_log_normSq {a : ℂ → ℂ} {z : ℂ} (ha : AnalyticAt ℂ a z) (ha0 : a z ≠ 0) :
    ContDiffAt ℝ ∞ (fun ζ ↦ Real.log (‖a ζ‖ ^ 2)) z :=
  ((ha.contDiffAt.restrict_scalars ℝ).norm_sq ℂ).log (pow_ne_zero 2 (norm_ne_zero_iff.mpr ha0))

/-- `log |a|²` is harmonic where the holomorphic `a` does not vanish. -/
theorem laplacian_log_normSq {a : ℂ → ℂ} {z : ℂ} (ha : AnalyticAt ℂ a z) (ha0 : a z ≠ 0) :
    Δ (fun ζ ↦ Real.log (‖a ζ‖ ^ 2)) z = 0 := by
  have h : (fun ζ ↦ Real.log (‖a ζ‖ ^ 2)) = (2 : ℝ) • (fun ζ ↦ Real.log ‖a ζ‖) := by
    funext ζ
    simp [Real.log_pow]
  rw [h]
  exact ((ha.harmonicAt_log_norm ha0).const_smul (c := 2)).2.self_of_nhds

/-! ## `log (1 + |φ|²)` for a holomorphic `φ` -/

/-- The real derivative of `s ↦ f (z + s v)` for a complex-differentiable `f`. -/
theorem hasDerivAt_comp_line {f : ℂ → ℂ} {z v w : ℂ} {t : ℝ} (hw : z + t • v = w)
    (hf : DifferentiableAt ℂ f w) :
    HasDerivAt (fun s : ℝ ↦ f (z + s • v)) (deriv f w * v) t := by
  subst hw
  exact hf.hasDerivAt.comp t (hasDerivAt_line z v t)

theorem contDiffAt_log_one_add_normSq {φ : ℂ → ℂ} {z : ℂ} {n : ℕ∞ω} (hφ : AnalyticAt ℂ φ z) :
    ContDiffAt ℝ n (fun ζ ↦ Real.log (1 + ‖φ ζ‖ ^ 2)) z :=
  (contDiffAt_const.add ((hφ.contDiffAt.restrict_scalars ℝ).norm_sq ℂ)).log (by positivity)

/-- The second derivative of `log (1 + |φ|²)` in direction `v`, in terms of `φ`, `φ'`, `φ''`. -/
theorem fderiv_fderiv_log_one_add_normSq {φ : ℂ → ℂ} {z : ℂ} (hφ : AnalyticAt ℂ φ z) (v : ℂ) :
    fderiv ℝ (fderiv ℝ (fun ζ ↦ Real.log (1 + ‖φ ζ‖ ^ 2))) z v v =
      (2 * (inner ℝ (φ z) (deriv (deriv φ) z * v * v) +
            inner ℝ (deriv φ z * v) (deriv φ z * v)) * (1 + ‖φ z‖ ^ 2) -
        2 * inner ℝ (φ z) (deriv φ z * v) * (2 * inner ℝ (φ z) (deriv φ z * v))) /
        (1 + ‖φ z‖ ^ 2) ^ 2 := by
  set f : ℝ → ℂ := fun s ↦ φ (z + s • v)
  set f' : ℝ → ℂ := fun s ↦ deriv φ (z + s • v) * v
  have hcont : Tendsto (fun s : ℝ ↦ z + s • v) (𝓝 0) (𝓝 z) := by
    simpa using (hasDerivAt_line z v 0).continuousAt.tendsto
  have hf : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt f (f' s) s := by
    filter_upwards [hcont.eventually hφ.eventually_analyticAt] with s hs
    exact hasDerivAt_comp_line rfl hs.differentiableAt
  have hpos : ∀ s, 0 < 1 + ‖f s‖ ^ 2 := fun s ↦ by positivity
  refine fderiv_fderiv_eq_of_hasDerivAt v (contDiffAt_log_one_add_normSq hφ)
    (g := fun s ↦ 2 * inner ℝ (f s) (f' s) / (1 + ‖f s‖ ^ 2)) ?_ ?_
  · filter_upwards [hf] with s hs
    exact (hs.norm_sq.const_add 1).log (hpos s).ne'
  · have hf0 : HasDerivAt f (deriv φ z * v) 0 :=
      hasDerivAt_comp_line (by simp) hφ.differentiableAt
    have hf'0 : HasDerivAt f' (deriv (deriv φ) z * v * v) 0 :=
      (hasDerivAt_comp_line (by simp) hφ.deriv.differentiableAt).mul_const v
    have hN := (hf0.inner ℝ hf'0).const_mul 2
    have hD := hf0.norm_sq.const_add 1
    convert hN.fun_div hD (hpos 0).ne' using 1
    simp [f, f']

/-- `Δ log (1 + |φ|²) = 4 |φ'|² / (1 + |φ|²)²` for a holomorphic `φ`. -/
theorem laplacian_log_one_add_normSq {φ : ℂ → ℂ} {z : ℂ} (hφ : AnalyticAt ℂ φ z) :
    Δ (fun ζ ↦ Real.log (1 + ‖φ ζ‖ ^ 2)) z = 4 * ‖deriv φ z‖ ^ 2 / (1 + ‖φ z‖ ^ 2) ^ 2 := by
  rw [laplacian_eq_fderiv_fderiv (contDiffAt_log_one_add_normSq hφ),
    fderiv_fderiv_log_one_add_normSq hφ, fderiv_fderiv_log_one_add_normSq hφ, ← add_div]
  congr 1
  simp only [Complex.inner, Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im]
  ring

/-! ## The spherical potential -/

/-- The spherical potential `log (2|φ'| / (1 + |φ|²))` of a holomorphic map. -/
noncomputable def sphPot (φ : ℂ → ℂ) (z : ℂ) : ℝ :=
  Real.log (2 * ‖deriv φ z‖ / (1 + ‖φ z‖ ^ 2))

theorem contDiffAt_sphPot {φ : ℂ → ℂ} {z : ℂ} (hφ : AnalyticAt ℂ φ z) (hφ' : deriv φ z ≠ 0) :
    ContDiffAt ℝ ∞ (sphPot φ) z := by
  have h1 : ContDiffAt ℝ ∞ φ z := hφ.contDiffAt.restrict_scalars ℝ
  have h2 : ContDiffAt ℝ ∞ (deriv φ) z := hφ.deriv.contDiffAt.restrict_scalars ℝ
  have hpos : 0 < 1 + ‖φ z‖ ^ 2 := by positivity
  have hnum : 0 < 2 * ‖deriv φ z‖ := mul_pos two_pos (norm_pos_iff.mpr hφ')
  exact ((contDiffAt_const.mul (h2.norm ℂ hφ')).div (contDiffAt_const.add (h1.norm_sq ℂ))
    hpos.ne').log (div_pos hnum hpos).ne'

/-- Liouville's equation for the pulled-back round metric: `Δ ψ = - e^{2ψ}`. -/
theorem laplacian_sphPot {φ : ℂ → ℂ} {z : ℂ} (hφ : AnalyticAt ℂ φ z) (hφ' : deriv φ z ≠ 0) :
    Δ (sphPot φ) z = -Real.exp (2 * sphPot φ z) := by
  set A : ℂ → ℝ := (fun _ ↦ Real.log 2) + fun ζ ↦ Real.log ‖deriv φ ζ‖
  set B : ℂ → ℝ := fun ζ ↦ Real.log (1 + ‖φ ζ‖ ^ 2)
  have hA : HarmonicAt A z := (harmonicAt_const _).add (hφ.deriv.harmonicAt_log_norm hφ')
  have hB : ContDiffAt ℝ 2 B z := contDiffAt_log_one_add_normSq hφ
  have hev : sphPot φ =ᶠ[𝓝 z] A - B := by
    filter_upwards [hφ.deriv.continuousAt.eventually_ne hφ'] with ζ hζ
    have h1 : (2 : ℝ) * ‖deriv φ ζ‖ ≠ 0 := (mul_pos two_pos (norm_pos_iff.mpr hζ)).ne'
    simp only [sphPot, Pi.sub_apply, Pi.add_apply, A, B]
    rw [Real.log_div h1 (by positivity), Real.log_mul two_ne_zero (norm_ne_zero_iff.mpr hζ)]
  rw [(laplacian_congr_nhds hev).self_of_nhds, hA.1.laplacian_sub hB, hA.2.self_of_nhds,
    laplacian_log_one_add_normSq hφ]
  have hx : 0 < 2 * ‖deriv φ z‖ / (1 + ‖φ z‖ ^ 2) :=
    div_pos (mul_pos two_pos (norm_pos_iff.mpr hφ')) (by positivity)
  rw [sphPot, two_mul, Real.exp_add, Real.exp_log hx, Pi.zero_apply, div_mul_div_comm]
  ring

end Submission.Obl.SphereFlow__surface_rounding.Complex
