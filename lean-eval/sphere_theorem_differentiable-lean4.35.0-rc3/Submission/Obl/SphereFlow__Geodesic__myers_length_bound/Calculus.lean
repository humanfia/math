import Mathlib

open Set Filter Topology Metric
open scoped ContDiff

namespace Submission.Obl.SphereFlow__Geodesic__myers_length_bound

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Second-order Taylor bound from a modulus of continuity of the second derivative. -/
theorem taylor2_abs_le {F F' F'' : ℝ → ℝ} {s ε : ℝ}
    (hF : ∀ u ∈ uIcc 0 s, HasDerivAt F (F' u) u)
    (hF' : ∀ u ∈ uIcc 0 s, HasDerivAt F' (F'' u) u)
    (hb : ∀ u ∈ uIcc 0 s, |F'' u - F'' 0| ≤ ε) :
    |F s - F 0 - s * F' 0 - s ^ 2 / 2 * F'' 0| ≤ ε * s ^ 2 := by
  have hconv : Convex ℝ (uIcc (0:ℝ) s) := convex_uIcc 0 s
  have h0 : (0:ℝ) ∈ uIcc 0 s := left_mem_uIcc
  have hs : s ∈ uIcc 0 s := right_mem_uIcc
  have hε : 0 ≤ ε := le_trans (abs_nonneg _) (hb 0 h0)
  have hψ : ∀ u ∈ uIcc 0 s, |F' u - F' 0 - u * F'' 0| ≤ ε * |s| := by
    intro u hu
    have hd : ∀ v ∈ uIcc 0 s, HasDerivWithinAt (fun v ↦ F' v - F' 0 - v * F'' 0)
        (F'' v - F'' 0) (uIcc 0 s) v := by
      intro v hv
      have := ((hF' v hv).sub_const (F' 0)).fun_sub ((hasDerivAt_id v).mul_const (F'' 0))
      simp only [id_eq, one_mul] at this
      exact this.hasDerivWithinAt
    have hm := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hd
      (fun v hv ↦ by simpa [Real.norm_eq_abs] using hb v hv) h0 hu
    have hu' : |u - 0| ≤ |s - 0| := abs_sub_left_of_mem_uIcc hu
    simp only [Real.norm_eq_abs, sub_zero, zero_mul, sub_self] at hm hu'
    calc |F' u - F' 0 - u * F'' 0| ≤ ε * |u| := hm
      _ ≤ ε * |s| := mul_le_mul_of_nonneg_left hu' hε
  have hd : ∀ v ∈ uIcc 0 s, HasDerivWithinAt (fun v ↦ F v - F 0 - v * F' 0 - v ^ 2 / 2 * F'' 0)
      (F' v - F' 0 - v * F'' 0) (uIcc 0 s) v := by
    intro v hv
    have h2 : HasDerivAt (fun v : ℝ ↦ v ^ 2 / 2 * F'' 0) (v * F'' 0) v := by
      have := ((hasDerivAt_pow 2 v).div_const 2).mul_const (F'' 0)
      convert this using 1
      push_cast
      ring
    have := (((hF v hv).sub_const (F 0)).fun_sub ((hasDerivAt_id v).mul_const (F' 0))).fun_sub h2
    simp only [id_eq, one_mul] at this
    exact this.hasDerivWithinAt
  have hm := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun v hv ↦ by simpa [Real.norm_eq_abs] using hψ v hv) h0 hs
  simp only [Real.norm_eq_abs, sub_zero, zero_mul, sub_self, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div] at hm
  calc |F s - F 0 - s * F' 0 - s ^ 2 / 2 * F'' 0| ≤ ε * |s| * |s| := hm
    _ = ε * s ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

/-- Compatibility of a coordinate metric along a curve. -/
theorem hasDerivAt_metric_along {G : E → E →L[ℝ] E →L[ℝ] ℝ} {Γ : E → E →L[ℝ] E →L[ℝ] E}
    {y A B : ℝ → E} {y' A' B' : E} {s : ℝ}
    (hG : DifferentiableAt ℝ G (y s))
    (compat : ∀ w u v, fderiv ℝ G (y s) w u v =
      G (y s) (Γ (y s) w u) v + G (y s) u (Γ (y s) w v))
    (hy : HasDerivAt y y' s) (hA : HasDerivAt A A' s) (hB : HasDerivAt B B' s) :
    HasDerivAt (fun s ↦ G (y s) (A s) (B s))
      (G (y s) (A' + Γ (y s) y' (A s)) (B s) + G (y s) (A s) (B' + Γ (y s) y' (B s))) s := by
  have hGy : HasDerivAt (fun s : ℝ ↦ G (y s)) (fderiv ℝ G (y s) y') s :=
    HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (F := E) (E := E →L[ℝ] E →L[ℝ] ℝ) (l := G) (f := y)
      s hG.hasFDerivAt hy
  have hd := (hGy.clm_apply hA).clm_apply hB
  apply hd.congr_deriv
  simp only [add_apply, map_add, compat]
  ring

/-- Derivative of a bilinear coefficient evaluated along curves. -/
theorem hasDerivAt_gamma_along {Γ : E → E →L[ℝ] E →L[ℝ] E}
    {y A B : ℝ → E} {y' A' B' : E} {s : ℝ}
    (hΓ : DifferentiableAt ℝ Γ (y s))
    (hy : HasDerivAt y y' s) (hA : HasDerivAt A A' s) (hB : HasDerivAt B B' s) :
    HasDerivAt (fun s ↦ Γ (y s) (A s) (B s))
      (fderiv ℝ Γ (y s) y' (A s) (B s) + Γ (y s) A' (B s) + Γ (y s) (A s) B') s := by
  have hΓy : HasDerivAt (fun s : ℝ ↦ Γ (y s)) (fderiv ℝ Γ (y s) y') s :=
    HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (F := E) (E := E →L[ℝ] E →L[ℝ] E) (l := Γ) (f := y)
      s hΓ.hasFDerivAt hy
  have hd := (hΓy.clm_apply hA).clm_apply hB
  apply hd.congr_deriv
  simp only [add_apply]

theorem hasDerivAt_quad (a b c : E) (u : ℝ) :
    HasDerivAt (fun u : ℝ ↦ a + u • b + u ^ 2 • c) (b + (2 * u) • c) u := by
  have h1 : HasDerivAt (fun u : ℝ ↦ u • b) b u := by
    simpa using (hasDerivAt_id u).smul_const b
  have h2 : HasDerivAt (fun u : ℝ ↦ u ^ 2 • c) ((2 * u) • c) u := by
    simpa using (hasDerivAt_pow 2 u).smul_const c
  exact (h1.const_add a).fun_add h2

theorem hasDerivAt_lin2 (b c : E) (u : ℝ) :
    HasDerivAt (fun u : ℝ ↦ b + (2 * u) • c) ((2 : ℝ) • c) u := by
  have h1 : HasDerivAt (fun u : ℝ ↦ (2 * u) • c) ((2 : ℝ) • c) u := by
    simpa using ((hasDerivAt_id u).const_mul (2 : ℝ)).smul_const c
  exact h1.const_add b

/-- Bundled hypotheses on a coordinate metric `G` and Christoffel coefficients `Γ` on an
open set `U`: smoothness, metric compatibility and the two symmetries. -/
structure CoordData (U : Set E) (G : E → E →L[ℝ] E →L[ℝ] ℝ)
    (Γ : E → E →L[ℝ] E →L[ℝ] E) : Prop where
  isOpen : IsOpen U
  contDiffG : ContDiffOn ℝ 1 G U
  contDiffΓ : ContDiffOn ℝ 1 Γ U
  compat : ∀ z ∈ U, ∀ w u v, fderiv ℝ G z w u v = G z (Γ z w u) v + G z u (Γ z w v)
  symmG : ∀ z ∈ U, ∀ u v, G z u v = G z v u
  symmΓ : ∀ z ∈ U, ∀ u v, Γ z u v = Γ z v u

namespace CoordData

variable {U : Set E} {G : E → E →L[ℝ] E →L[ℝ] ℝ} {Γ : E → E →L[ℝ] E →L[ℝ] E}

theorem diffG (hd : CoordData U G Γ) {z : E} (hz : z ∈ U) : DifferentiableAt ℝ G z :=
  (hd.contDiffG.differentiableOn one_ne_zero z hz).differentiableAt (hd.isOpen.mem_nhds hz)

theorem diffΓ (hd : CoordData U G Γ) {z : E} (hz : z ∈ U) : DifferentiableAt ℝ Γ z :=
  (hd.contDiffΓ.differentiableOn one_ne_zero z hz).differentiableAt (hd.isOpen.mem_nhds hz)

theorem contFderivΓ (hd : CoordData U G Γ) : ContinuousOn (fderiv ℝ Γ) U :=
  hd.contDiffΓ.continuousOn_fderiv_of_isOpen hd.isOpen le_rfl

set_option synthInstance.maxHeartbeats 400000 in
/-- The derivative of the Christoffel coefficients is symmetric as well. -/
theorem symmDΓ (hd : CoordData U G Γ) {z : E} (hz : z ∈ U) (w u v : E) :
    fderiv ℝ Γ z w u v = fderiv ℝ Γ z w v u := by
  have hΓ := hd.diffΓ hz
  have he : (fun z' ↦ Γ z' u v) =ᶠ[𝓝 z] (fun z' ↦ Γ z' v u) :=
    Filter.eventuallyEq_of_mem (hd.isOpen.mem_nhds hz) (fun z' hz' ↦ hd.symmΓ z' hz' u v)
  have h1 : fderiv ℝ (fun z' ↦ Γ z' u v) z w = fderiv ℝ Γ z w u v := by
    rw [fderiv_clm_apply (hΓ.clm_apply (differentiableAt_const u)) (differentiableAt_const v),
      fderiv_clm_apply hΓ (differentiableAt_const u)]
    simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add,
      ContinuousLinearMap.flip_apply]
  have h2 : fderiv ℝ (fun z' ↦ Γ z' v u) z w = fderiv ℝ Γ z w v u := by
    rw [fderiv_clm_apply (hΓ.clm_apply (differentiableAt_const v)) (differentiableAt_const u),
      fderiv_clm_apply hΓ (differentiableAt_const v)]
    simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add,
      ContinuousLinearMap.flip_apply]
  rw [← h1, ← h2, he.fderiv_eq]

end CoordData

end Calculus

end Submission.Obl.SphereFlow__Geodesic__myers_length_bound
