import Submission.Obl.SphereFlow__surface_rounding.Complex.Cover

/-!
# No holomorphic 1-forms on a positively curved surface (Bochner)

Let `X` be a complex manifold charted by isothermal charts of a surface `(M, g₀)` (an
`IsoCover`). The transition maps of `X` are holomorphic, and since an isothermal chart `z` with
conformal factor `λ` satisfies `|dz(w)| = e^{λ} |w|_{g₀}`, the derivative of the transition from
the chart at `q₁` to the chart at `q₂` has modulus `e^{λ₂ - λ₁}`
(`IsoCover.norm_deriv_transition`).

For a holomorphic 1-form `η = a dz` the density `|a|² e^{2λ}` (the pointwise squared `g₀`-norm
of `η`) is therefore a well-defined continuous function on `X` (`IsoCover.density`). On a compact
`X` it attains its maximum. At a maximum point where it does not vanish, `log |a|² + 2 λ` has a
local maximum in the chart, so its Laplacian is `≤ 0`; but `log |a|²` is harmonic, while
`Δ λ = e^{-2λ} K > 0` in an isothermal chart when the curvature is positive
(`IsothermalChart.laplacian_conf_pos`). Hence the density vanishes identically, every holomorphic
1-form vanishes and the genus of `X` is `0` (`IsoCover.genus_eq_zero`).
-/

open Bundle Set Filter
open InnerProductSpace Laplacian
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__surface_rounding.Complex

open Submission.Obl.constant_curvature_sphere

/-! ### A Euclidean lemma -/

/-- If `|a|² e^{2W}` has a local maximum at a point where the holomorphic function `a` does not
vanish, then `Δ W ≤ 0` there: `log |a|²` is harmonic. -/
theorem laplacian_nonpos_of_isLocalMax_normSq_mul_exp {a : ℂ → ℂ} {W : ℂ → ℝ} {z : ℂ}
    (ha : AnalyticAt ℂ a z) (ha0 : a z ≠ 0) (hW : ContDiffAt ℝ 2 W z)
    (hmax : IsLocalMax (fun ζ => ‖a ζ‖ ^ 2 * Real.exp (2 * W ζ)) z) : Δ W z ≤ 0 := by
  have hL : ContDiffAt ℝ 2 (fun ζ => Real.log (‖a ζ‖ ^ 2)) z :=
    (contDiffAt_log_normSq ha ha0).of_le (by simp)
  have hW2 : ContDiffAt ℝ 2 ((2 : ℝ) • W) z := hW.const_smul (2 : ℝ)
  have hlog : ∀ ζ, a ζ ≠ 0 → ((fun ζ => Real.log (‖a ζ‖ ^ 2)) + (2 : ℝ) • W) ζ =
      Real.log (‖a ζ‖ ^ 2 * Real.exp (2 * W ζ)) := by
    intro ζ hζ
    rw [Real.log_mul (pow_ne_zero 2 (norm_ne_zero_iff.mpr hζ)) (Real.exp_pos _).ne',
      Real.log_exp]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hGmax : IsLocalMax ((fun ζ => Real.log (‖a ζ‖ ^ 2)) + (2 : ℝ) • W) z := by
    have hev : ∀ᶠ ζ in 𝓝 z, a ζ ≠ 0 := ha.continuousAt.eventually_ne ha0
    have hmax' : ∀ᶠ ζ in 𝓝 z,
        ‖a ζ‖ ^ 2 * Real.exp (2 * W ζ) ≤ ‖a z‖ ^ 2 * Real.exp (2 * W z) := hmax
    show ∀ᶠ ζ in 𝓝 z, _ ≤ _
    filter_upwards [hmax', hev] with ζ h1 h2
    rw [hlog ζ h2, hlog z ha0]
    exact Real.log_le_log (mul_pos (pow_pos (norm_pos_iff.mpr h2) 2) (Real.exp_pos _)) h1
  have h : Δ ((fun ζ => Real.log (‖a ζ‖ ^ 2)) + (2 : ℝ) • W) z ≤ 0 :=
    laplacian_nonpos_of_isLocalMax (hL.add hW2) hGmax
  rw [hL.laplacian_add hW2, laplacian_smul (2 : ℝ) hW, laplacian_log_normSq ha ha0,
    smul_eq_mul] at h
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

variable {g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _)}
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}

/-! ### Isothermal charts -/

namespace IsothermalChart

variable {x₀ x₁ x₂ : M}

/-- The differential of an isothermal chart scales `g₀`-lengths by `e^{λ}`. -/
theorem norm_mvfderiv (hdim : Module.finrank ℝ E = 2) (C : IsothermalChart g₀ cov x₀) {y : M}
    (hy : y ∈ C.chart.source) (w : TangentSpace I y) :
    ‖mvfderiv I C.chart y w‖ = Real.exp (C.conf y) * Real.sqrt (g₀.inner y w w) := by
  obtain ⟨o11, o22, o12⟩ := C.f_orthonormal hy
  rw [C.mvfderiv_eq_frame hy w, norm_mul, Complex.norm_add_mul_I,
    Complex.norm_of_nonneg (Real.exp_pos _).le, metric_parseval g₀ hdim o11 o22 o12 w w]
  congr 2
  ring

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- The real derivative of the transition between two isothermal charts maps the differential
of the first chart to the differential of the second. -/
theorem fderiv_transition_apply (C₁ : IsothermalChart g₀ cov x₁)
    (C₂ : IsothermalChart g₀ cov x₂) {y : M} (hy₁ : y ∈ C₁.chart.source)
    (hy₂ : y ∈ C₂.chart.source) (w : TangentSpace I y) :
    fderiv ℝ (C₂.chart ∘ C₁.chart.symm) (C₁.chart y) (mvfderiv I C₁.chart y w) =
      mvfderiv I C₂.chart y w := by
  set ζ := C₁.chart y
  have hζ : ζ ∈ C₁.chart.target := C₁.chart.map_source hy₁
  have hsymm : C₁.chart.symm ζ = y := C₁.chart.left_inv hy₁
  have hd1 : MDifferentiableAt 𝓘(ℝ, ℂ) I C₁.chart.symm ζ :=
    C₁.chart.symm.mdifferentiableAt (by simp) hζ
  have hd2 : MDifferentiableAt I 𝓘(ℝ, ℂ) C₂.chart (C₁.chart.symm ζ) := by
    rw [hsymm]; exact C₂.chart.mdifferentiableAt (by simp) hy₂
  have hτ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (C₂.chart ∘ C₁.chart.symm) ζ := hd2.comp ζ hd1
  have hC₁ : MDifferentiableAt I 𝓘(ℝ, ℂ) C₁.chart y := C₁.chart.mdifferentiableAt (by simp) hy₁
  have hgerm : (C₂.chart ∘ C₁.chart.symm) ∘ C₁.chart =ᶠ[𝓝 y] C₂.chart := by
    filter_upwards [C₁.chart.open_source.mem_nhds hy₁] with y' hy'
    simp only [Function.comp_apply, PartialDiffeomorph.symm_toPartialEquiv,
      PartialEquiv.left_inv _ hy']
  have h := mvfderiv_comp_apply y hτ hC₁ w
  rw [mvfderiv_congr_germ hgerm, mvfderiv_eq_fderiv] at h
  rw [h]
  rfl

/-- In an isothermal chart of a positively curved surface the conformal factor is strictly
subharmonic: `Δ (λ ∘ z⁻¹) = e^{-2λ} K > 0`. -/
theorem laplacian_conf_pos (hdim : Module.finrank ℝ E = 2)
    (hg : ContMDiff I (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun x : M => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)))
    (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (Bundle.RiemannianBundle.mk g₀) cov)
    (hpos : ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
      ∀ x, g₀.inner x (X x) (X x) = 1 → g₀.inner x (Y x) (Y x) = 1 →
        g₀.inner x (X x) (Y x) = 0 →
        0 < g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x))
    (C : IsothermalChart g₀ cov x₀) {y : M} (hy : y ∈ C.chart.source) :
    0 < Δ (C.conf ∘ C.chart.symm) (C.chart y) := by
  obtain ⟨o11, o22, o12⟩ := C.f_orthonormal hy
  obtain ⟨X₁, hX₁, hX₁y⟩ :=
    Submission.Seed.SphereBridge.exists_smooth_vectorField_eq (I := I) (C.f₁ y)
  obtain ⟨Y₁, hY₁, hY₁y⟩ :=
    Submission.Seed.SphereBridge.exists_smooth_vectorField_eq (I := I) (C.f₂ y)
  have hXX : g₀.inner y (X₁ y) (X₁ y) = 1 := by rw [hX₁y]; exact o11
  have hYY : g₀.inner y (Y₁ y) (Y₁ y) = 1 := by rw [hY₁y]; exact o22
  have hXY : g₀.inner y (X₁ y) (Y₁ y) = 0 := by rw [hX₁y, hY₁y]; exact o12
  have hframe :=
    frame_laplacian_chart hdim hg hmet C C.conf_smooth hy X₁ Y₁ hX₁ hY₁ hXX hYY hXY
  have hconf := C.conf_laplacian y hy X₁ Y₁ hX₁ hY₁ hXX hYY hXY
  have hK := hpos X₁ Y₁ hX₁ hY₁ y hXX hYY hXY
  have h2 : 0 < Real.exp (2 * C.conf y) * Δ (C.conf ∘ C.chart.symm) (C.chart y) := by
    rw [← hframe, hconf]
    exact hK
  exact pos_of_mul_pos_right h2 (Real.exp_pos _).le

end IsothermalChart

/-! ### Transitions of an `IsoCover` -/

namespace IsoCover

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- **The modulus of a transition.** The transition from the chart at `q₁` to the chart at `q₂`
of an `IsoCover` has derivative of modulus `e^{λ₂ - λ₁}`, where `λᵢ` is the conformal factor of
the isothermal chart underlying the chart at `qᵢ`. -/
theorem norm_deriv_transition (hdim : Module.finrank ℝ E = 2) [IsManifold 𝓘(ℂ) ω X]
    (P : IsoCover g₀ cov X) {q₁ q₂ r : X}
    (hr₁ : r ∈ (chartAt ℂ q₁).source) (hr₂ : r ∈ (chartAt ℂ q₂).source) :
    ‖deriv (chartAt ℂ q₂ ∘ (chartAt ℂ q₁).symm) (chartAt ℂ q₁ r)‖ =
      Real.exp ((P.iso q₂).conf (P.proj r) - (P.iso q₁).conf (P.proj r)) := by
  have hy₁ : P.proj r ∈ (P.iso q₁).chart.source := P.proj_mem q₁ r hr₁
  have hy₂ : P.proj r ∈ (P.iso q₂).chart.source := P.proj_mem q₂ r hr₂
  have hζ : chartAt ℂ q₁ r = (P.iso q₁).chart (P.proj r) := P.chart_apply q₁ r hr₁
  have hζt : chartAt ℂ q₁ r ∈ (chartAt ℂ q₁).target := (chartAt ℂ q₁).map_source hr₁
  have hsr : (chartAt ℂ q₁).symm (chartAt ℂ q₁ r) = r := (chartAt ℂ q₁).left_inv hr₁
  -- the transition is complex differentiable
  have hd : DifferentiableAt ℂ (chartAt ℂ q₂ ∘ (chartAt ℂ q₁).symm) (chartAt ℂ q₁ r) :=
    RS.differentiableAt_trans (IsManifold.chart_mem_maximalAtlas q₂)
      (IsManifold.chart_mem_maximalAtlas q₁) hζt (by rw [hsr]; exact hr₂)
  -- near the point it is the transition of the isothermal charts
  have hgerm : (chartAt ℂ q₂ ∘ (chartAt ℂ q₁).symm) =ᶠ[𝓝 (chartAt ℂ q₁ r)]
      ((P.iso q₂).chart ∘ (P.iso q₁).chart.symm) := by
    have hpre : (chartAt ℂ q₁).symm ⁻¹' (chartAt ℂ q₂).source ∈ 𝓝 (chartAt ℂ q₁ r) :=
      ((chartAt ℂ q₁).continuousAt_symm hζt).preimage_mem_nhds
        ((chartAt ℂ q₂).open_source.mem_nhds (by rw [hsr]; exact hr₂))
    filter_upwards [(chartAt ℂ q₁).open_target.mem_nhds hζt, hpre] with ζ h1 h2
    simp only [Function.comp_apply]
    rw [P.chart_apply q₂ _ h2, P.proj_chart_symm q₁ h1]
  obtain ⟨w, hw⟩ := exists_mvfderiv_eq (P.iso q₁) hy₁ 1
  have hderiv : deriv (chartAt ℂ q₂ ∘ (chartAt ℂ q₁).symm) (chartAt ℂ q₁ r) =
      mvfderiv I (P.iso q₂).chart (P.proj r) w := by
    have h1 : fderiv ℝ (chartAt ℂ q₂ ∘ (chartAt ℂ q₁).symm) (chartAt ℂ q₁ r) 1 =
        deriv (chartAt ℂ q₂ ∘ (chartAt ℂ q₁).symm) (chartAt ℂ q₁ r) := by
      rw [hd.fderiv_restrictScalars ℝ]
      rfl
    rw [← h1, hgerm.fderiv_eq, hζ, ← hw,
      (P.iso q₁).fderiv_transition_apply (P.iso q₂) hy₁ hy₂ w]
  rw [hderiv, (P.iso q₂).norm_mvfderiv hdim hy₂ w]
  have h1 := (P.iso q₁).norm_mvfderiv hdim hy₁ w
  rw [hw, norm_one] at h1
  have hs : Real.sqrt (g₀.inner (P.proj r) w w) = Real.exp (-(P.iso q₁).conf (P.proj r)) := by
    have he : Real.exp ((P.iso q₁).conf (P.proj r)) *
        Real.exp (-(P.iso q₁).conf (P.proj r)) = 1 := by
      rw [← Real.exp_add]; simp
    apply mul_left_cancel₀ (Real.exp_pos ((P.iso q₁).conf (P.proj r))).ne'
    rw [← h1, he]
  rw [hs, ← Real.exp_add, ← sub_eq_add_neg]

/-! ### The density of a holomorphic 1-form -/

variable [IsManifold 𝓘(ℂ) ω X]

/-- The density `|a|² e^{2λ}` of a holomorphic 1-form `η = a dz`, read in the chart at `q`: the
pointwise squared norm of `η` for the metric `g₀ = e^{-2λ} |dz|²`. -/
noncomputable def density (P : IsoCover g₀ cov X) (η : RS.Form1 X) (q : X) : ℝ :=
  ‖RS.coeffAt q η‖ ^ 2 * Real.exp (2 * (P.iso q).conf (P.proj q))

/-- The density can be read in any chart containing the point. -/
theorem density_eq (hdim : Module.finrank ℝ E = 2) (P : IsoCover g₀ cov X) (η : RS.Form1 X)
    {q₀ q : X} (hq : q ∈ (chartAt ℂ q₀).source) :
    P.density η q = ‖RS.coeffIn (chartAt ℂ q₀) η (chartAt ℂ q₀ q)‖ ^ 2 *
      Real.exp (2 * (P.iso q₀).conf (P.proj q)) := by
  have hq' : q ∈ (chartAt ℂ q).source := mem_chart_source ℂ q
  have htr := RS.coeffIn_trans (IsManifold.chart_mem_maximalAtlas q₀)
    (IsManifold.chart_mem_maximalAtlas q) η (z := chartAt ℂ q q) ⟨q, ⟨hq, hq'⟩, rfl⟩
  rw [(chartAt ℂ q).left_inv hq'] at htr
  have hn := P.norm_deriv_transition hdim hq' hq
  have hca : RS.coeffAt q η = RS.coeffIn (chartAt ℂ q) η (chartAt ℂ q q) := rfl
  have key : Real.exp ((P.iso q₀).conf (P.proj q) - (P.iso q).conf (P.proj q)) ^ 2 *
      Real.exp (2 * (P.iso q).conf (P.proj q)) = Real.exp (2 * (P.iso q₀).conf (P.proj q)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [density, hca, htr, norm_mul, hn, mul_pow]
  linear_combination ‖RS.coeffIn (chartAt ℂ q₀) η (chartAt ℂ q₀ q)‖ ^ 2 * key

/-- The density read through the inverse of the chart at `q₀`. -/
theorem density_chart_symm (hdim : Module.finrank ℝ E = 2) (P : IsoCover g₀ cov X)
    (η : RS.Form1 X) (q₀ : X) {ζ : ℂ} (hζ : ζ ∈ (chartAt ℂ q₀).target) :
    P.density η ((chartAt ℂ q₀).symm ζ) = ‖RS.coeffIn (chartAt ℂ q₀) η ζ‖ ^ 2 *
      Real.exp (2 * ((P.iso q₀).conf ∘ (P.iso q₀).chart.symm) ζ) := by
  rw [P.density_eq hdim η ((chartAt ℂ q₀).map_target hζ), (chartAt ℂ q₀).right_inv hζ,
    P.proj_chart_symm q₀ hζ]
  rfl

/-- The density of a holomorphic 1-form is continuous. -/
theorem continuous_density (hdim : Module.finrank ℝ E = 2) (P : IsoCover g₀ cov X)
    (η : RS.Form1 X) : Continuous (P.density η) := by
  refine continuous_iff_continuousAt.mpr fun q₀ => ?_
  have hζ : chartAt ℂ q₀ q₀ ∈ (chartAt ℂ q₀).target := mem_chart_target ℂ q₀
  have hA : ContinuousAt (RS.coeffIn (chartAt ℂ q₀) η) (chartAt ℂ q₀ q₀) :=
    (η.analyticAt_coeffIn (IsManifold.chart_mem_maximalAtlas q₀) hζ).continuousAt
  have hB : ContinuousAt ((P.iso q₀).conf ∘ (P.iso q₀).chart.symm) (chartAt ℂ q₀ q₀) :=
    ((P.iso q₀).contDiffAt_comp_symm (P.iso q₀).conf_smooth
      (P.chart_target_subset q₀ hζ)).continuousAt
  have hF : ContinuousAt (fun ζ => ‖RS.coeffIn (chartAt ℂ q₀) η ζ‖ ^ 2 *
      Real.exp (2 * ((P.iso q₀).conf ∘ (P.iso q₀).chart.symm) ζ)) (chartAt ℂ q₀ q₀) :=
    (hA.norm.pow 2).mul (Real.continuous_exp.continuousAt.comp (continuousAt_const.mul hB))
  have hc : ContinuousAt (chartAt ℂ q₀) q₀ :=
    (chartAt ℂ q₀).continuousAt (mem_chart_source ℂ q₀)
  refine (hF.comp hc).congr ?_
  filter_upwards [(chartAt ℂ q₀).open_source.mem_nhds (mem_chart_source ℂ q₀)] with q hq
  have h := P.density_chart_symm hdim η q₀ ((chartAt ℂ q₀).map_source hq)
  rw [(chartAt ℂ q₀).left_inv hq] at h
  exact h.symm

/-! ### Bochner's argument -/

/-- At a maximum point the density of a holomorphic 1-form vanishes, when the curvature is
positive. -/
theorem density_eq_zero_of_isMax (hdim : Module.finrank ℝ E = 2)
    (hg : ContMDiff I (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun x : M => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)))
    (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (Bundle.RiemannianBundle.mk g₀) cov)
    (hpos : ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
      ∀ x, g₀.inner x (X x) (X x) = 1 → g₀.inner x (Y x) (Y x) = 1 →
        g₀.inner x (X x) (Y x) = 0 →
        0 < g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x))
    (P : IsoCover g₀ cov X) (η : RS.Form1 X) {q : X}
    (hmax : ∀ p, P.density η p ≤ P.density η q) : P.density η q = 0 := by
  by_contra h0
  have hqe : q ∈ (chartAt ℂ q).source := mem_chart_source ℂ q
  have hζ : chartAt ℂ q q ∈ (chartAt ℂ q).target := mem_chart_target ℂ q
  have hdq := P.density_chart_symm hdim η q hζ
  rw [(chartAt ℂ q).left_inv hqe] at hdq
  have ha0 : RS.coeffIn (chartAt ℂ q) η (chartAt ℂ q q) ≠ 0 := by
    intro h
    apply h0
    rw [hdq, h, norm_zero]
    ring
  have ha : AnalyticAt ℂ (RS.coeffIn (chartAt ℂ q) η) (chartAt ℂ q q) :=
    η.analyticAt_coeffIn (IsManifold.chart_mem_maximalAtlas q) hζ
  have hW : ContDiffAt ℝ 2 ((P.iso q).conf ∘ (P.iso q).chart.symm) (chartAt ℂ q q) :=
    ((P.iso q).contDiffAt_comp_symm (P.iso q).conf_smooth
      (P.chart_target_subset q hζ)).of_le (by simp)
  have hloc : IsLocalMax (fun ζ => ‖RS.coeffIn (chartAt ℂ q) η ζ‖ ^ 2 *
      Real.exp (2 * ((P.iso q).conf ∘ (P.iso q).chart.symm) ζ)) (chartAt ℂ q q) := by
    show ∀ᶠ ζ in 𝓝 (chartAt ℂ q q), _ ≤ _
    filter_upwards [(chartAt ℂ q).open_target.mem_nhds hζ] with ζ hζ'
    have h1 := P.density_chart_symm hdim η q hζ'
    have h2 := hmax ((chartAt ℂ q).symm ζ)
    rw [h1, hdq] at h2
    exact h2
  have hle := laplacian_nonpos_of_isLocalMax_normSq_mul_exp ha ha0 hW hloc
  have hlt := (P.iso q).laplacian_conf_pos hdim hg hmet hpos (P.iso q).mem_source
  rw [← P.chart_apply q q hqe] at hlt
  linarith

/-- **Bochner's vanishing theorem.** On a compact complex manifold charted by isothermal charts
of a positively curved surface, every holomorphic 1-form vanishes. -/
theorem form_eq_zero (hdim : Module.finrank ℝ E = 2)
    (hg : ContMDiff I (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun x : M => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)))
    (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (Bundle.RiemannianBundle.mk g₀) cov)
    (hpos : ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
      ∀ x, g₀.inner x (X x) (X x) = 1 → g₀.inner x (Y x) (Y x) = 1 →
        g₀.inner x (X x) (Y x) = 0 →
        0 < g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x))
    [CompactSpace X] (P : IsoCover g₀ cov X) (η : RS.Form1 X) : η = 0 := by
  refine RS.Form1.ext_coeffAt fun x => ?_
  rw [RS.coeffAt_zero]
  obtain ⟨q, -, hq⟩ := isCompact_univ.exists_isMaxOn ⟨x, mem_univ x⟩
    (P.continuous_density hdim η).continuousOn
  have hmax : ∀ p, P.density η p ≤ P.density η q := fun p => isMaxOn_iff.mp hq p (mem_univ p)
  have h0 := P.density_eq_zero_of_isMax hdim hg hmet hpos η hmax
  have hnn : 0 ≤ P.density η x := by
    unfold density
    positivity
  have hx : P.density η x = 0 := le_antisymm ((hmax x).trans h0.le) hnn
  unfold density at hx
  have h2 := (mul_eq_zero.mp hx).resolve_right (Real.exp_pos _).ne'
  exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h2)

end IsoCover

/-- **Bochner: no holomorphic 1-forms when the curvature is positive.** A compact complex
manifold charted by isothermal charts of a positively curved surface has genus `0`. -/
theorem IsoCover.genus_eq_zero (hdim : Module.finrank ℝ E = 2)
    (hg : ContMDiff I (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun x : M => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)))
    (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (Bundle.RiemannianBundle.mk g₀) cov)
    (hpos : ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
      ∀ x, g₀.inner x (X x) (X x) = 1 → g₀.inner x (Y x) (Y x) = 1 →
        g₀.inner x (X x) (Y x) = 0 →
        0 < g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x))
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [CompactSpace X] [T2Space X] [IsManifold 𝓘(ℂ) ω X] (P : IsoCover g₀ cov X) :
    genus X = 0 := by
  rw [genus_eq_zero_iff_subsingleton]
  exact ⟨fun η η' => by
    rw [P.form_eq_zero hdim hg hmet hpos η, P.form_eq_zero hdim hg hmet hpos η']⟩

end Submission.Obl.SphereFlow__surface_rounding.Complex
