import Submission.Obl.SphereFlow__surface_rounding.Complex.Atlas
import Submission.Obl.SphereFlow__surface_rounding.Complex.EuclidLiouville
import Submission.Obl.SphereFlow__surface_rounding.Trace

/-!
# The Laplacian in an isothermal chart

Let `z` be an isothermal chart of `g₀` with conformal factor `λ` (so `g₀ = e^{-2λ} |dz|²`) and
`g₀`-orthonormal frame `f₁ = e^{λ} V₁`, `f₂ = e^{λ} V₂`, where `V₁, V₂` are parallel for the
conformal connection of `e^{2λ} g₀`. For a smooth function `w` and `W = w ∘ z⁻¹`:

* `dz(f₁) = e^{λ}`, `dz(f₂) = e^{λ} i`, hence `dw(fᵢ) = e^{λ} ∂ᵢW ∘ z`;
* `∇_{f₁} f₁ = dλ(f₂) f₂` and `∇_{f₂} f₂ = dλ(f₁) f₁` (from the formula for the conformal
  connection, the Leibniz rule and the parallelism of `Vᵢ`);
* summing the two diagonal Hessian entries the first-order terms cancel and the frame expression
  of the Laplacian of `w` is `e^{2λ} Δ W` (`frame_laplacian_chart`).

As a consequence, a function which near every point is the conformal factor of an isothermal
chart plus the spherical potential of a locally univalent holomorphic map solves the Liouville
equation `Δ u = K₀ - e^{2u}` (`liouville_of_local_sphPot`).
-/

open Bundle CovariantDerivative VectorField LeanEval.Geometry.SphereTheorem Set Filter
open InnerProductSpace Laplacian
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__surface_rounding.Complex

open Submission.Obl.constant_curvature_sphere
open Submission.Obl.SphereFlow__conformal_surface_rounding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] [IsManifold I ∞ M]
  [T2Space M] in
/-- The chain rule for a function on `ℂ` composed with a map into `ℂ`. -/
theorem mvfderiv_comp_apply_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Φ : M → ℂ} {G : ℂ → F} {y : M}
    (hG : DifferentiableAt ℝ G (Φ y)) (hΦ : MDifferentiableAt I 𝓘(ℝ, ℂ) Φ y)
    (v : TangentSpace I y) :
    mvfderiv I (G ∘ Φ) y v = fderiv ℝ G (Φ y) (mvfderiv I Φ y v) := by
  have h := mvfderiv_comp_apply y hG.mdifferentiableAt hΦ v
  rw [mvfderiv_eq_fderiv] at h
  rw [h]
  rfl

variable {g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _)}
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}

namespace IsothermalChart

variable {x₀ : M}

/-- The chart differential maps `f₁` to `e^{λ}`. -/
theorem mvfderiv_f₁ (C : IsothermalChart g₀ cov x₀) {y : M} (hy : y ∈ C.chart.source) :
    mvfderiv I C.chart y (C.f₁ y) = ((Real.exp (C.conf y) : ℝ) : ℂ) * 1 := by
  obtain ⟨o11, o22, o12⟩ := C.f_orthonormal hy
  rw [C.mvfderiv_eq_frame hy, o11, o12]
  simp

/-- The chart differential maps `f₂` to `e^{λ} i`. -/
theorem mvfderiv_f₂ (C : IsothermalChart g₀ cov x₀) {y : M} (hy : y ∈ C.chart.source) :
    mvfderiv I C.chart y (C.f₂ y) = ((Real.exp (C.conf y) : ℝ) : ℂ) * Complex.I := by
  obtain ⟨o11, o22, o12⟩ := C.f_orthonormal hy
  rw [C.mvfderiv_eq_frame hy, o22, metric_symm' g₀ (C.f₂ y), o12]
  simp

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- A smooth function read in an isothermal chart is smooth on the chart target. -/
theorem contDiffAt_comp_symm (C : IsothermalChart g₀ cov x₀) {w : M → ℝ}
    (hw : ContMDiff I 𝓘(ℝ, ℝ) ∞ w) {ζ : ℂ} (hζ : ζ ∈ C.chart.target) :
    ContDiffAt ℝ ∞ (w ∘ C.chart.symm) ζ := by
  have h1 : ContMDiffAt 𝓘(ℝ, ℂ) I ∞ C.chart.symm ζ :=
    C.chart.symm.contMDiffOn.contMDiffAt (C.chart.open_target.mem_nhds hζ)
  have h2 := (hw (C.chart.symm ζ)).comp ζ h1
  exact contMDiffAt_iff_contDiffAt.mp h2

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- The differential of a function in an isothermal chart. -/
theorem mvfderiv_eq_fderiv_chart (C : IsothermalChart g₀ cov x₀) {w : M → ℝ}
    (hw : ContMDiff I 𝓘(ℝ, ℝ) ∞ w) {y : M} (hy : y ∈ C.chart.source) (v : TangentSpace I y) :
    mvfderiv I w y v = fderiv ℝ (w ∘ C.chart.symm) (C.chart y) (mvfderiv I C.chart y v) := by
  have hζ : C.chart y ∈ C.chart.target := C.chart.map_source hy
  have hW := (C.contDiffAt_comp_symm hw hζ).differentiableAt (by simp)
  have hC : MDifferentiableAt I 𝓘(ℝ, ℂ) C.chart y := C.chart.mdifferentiableAt (by simp) hy
  have hgerm : (w ∘ C.chart.symm) ∘ C.chart =ᶠ[𝓝 y] w := by
    filter_upwards [C.chart.open_source.mem_nhds hy] with y' hy'
    simp only [Function.comp_apply, PartialDiffeomorph.symm_toPartialEquiv,
      PartialEquiv.left_inv _ hy']
  rw [← mvfderiv_congr_germ hgerm]
  exact mvfderiv_comp_apply_fderiv hW hC v

omit [I.Boundaryless] [T2Space M] in
/-- The derivative of `y ↦ dw(f y)` for a field `f` whose chart image is `e^{λ} e`:
`d(dw(f))(v) = e^{λ} dλ(v) ∂_e W + e^{λ} D²W(dz(v), e)`. -/
theorem mvfderiv_dir_frame (C : IsothermalChart g₀ cov x₀) {w : M → ℝ}
    (hw : ContMDiff I 𝓘(ℝ, ℝ) ∞ w) {f : (y : M) → TangentSpace I y} {e : ℂ}
    (hf : ∀ y ∈ C.chart.source,
      mvfderiv I C.chart y (f y) = ((Real.exp (C.conf y) : ℝ) : ℂ) * e)
    {x : M} (hx : x ∈ C.chart.source) (v : TangentSpace I x) :
    mvfderiv I (fun y => mvfderiv I w y (f y)) x v =
      Real.exp (C.conf x) * mvfderiv I C.conf x v *
          fderiv ℝ (w ∘ C.chart.symm) (C.chart x) e +
        Real.exp (C.conf x) *
          fderiv ℝ (fderiv ℝ (w ∘ C.chart.symm)) (C.chart x) (mvfderiv I C.chart x v) e := by
  set W := w ∘ C.chart.symm with hWdef
  set G : ℂ → ℝ := fun z => fderiv ℝ W z e with hGdef
  have hgerm : (fun y => mvfderiv I w y (f y)) =ᶠ[𝓝 x]
      (fun y => Real.exp (C.conf y) * (G ∘ C.chart) y) := by
    filter_upwards [C.chart.open_source.mem_nhds hx] with y hy
    rw [C.mvfderiv_eq_fderiv_chart hw hy, hf y hy]
    have : ((Real.exp (C.conf y) : ℝ) : ℂ) * e = Real.exp (C.conf y) • e := by
      simp [Complex.real_smul]
    rw [this, map_smul, smul_eq_mul]
    rfl
  rw [mvfderiv_congr_germ hgerm]
  have hl : MDifferentiableAt I 𝓘(ℝ, ℝ) C.conf x :=
    (C.conf_smooth x).mdifferentiableAt (by simp)
  have hexp : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => Real.exp (C.conf y)) x :=
    Real.differentiable_exp.differentiableAt.mdifferentiableAt.comp x hl
  have hζ : C.chart x ∈ C.chart.target := C.chart.map_source hx
  have hWs : ContDiffAt ℝ ∞ W (C.chart x) := C.contDiffAt_comp_symm hw hζ
  have hW2 : DifferentiableAt ℝ (fderiv ℝ W) (C.chart x) :=
    (hWs.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hG : HasFDerivAt G ((fderiv ℝ (fderiv ℝ W) (C.chart x)).flip e) (C.chart x) := by
    have := hW2.hasFDerivAt.clm_apply (hasFDerivAt_const e (C.chart x))
    simpa using this
  have hC : MDifferentiableAt I 𝓘(ℝ, ℂ) C.chart x := C.chart.mdifferentiableAt (by simp) hx
  have hGC : MDifferentiableAt I 𝓘(ℝ, ℝ) (G ∘ C.chart) x :=
    hG.differentiableAt.mdifferentiableAt.comp x hC
  rw [mvfderiv_fun_mul hexp hGC]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [mvfderiv_exp hl, mvfderiv_comp_apply_fderiv hG.differentiableAt hC, hG.fderiv]
  simp only [ContinuousLinearMap.flip_apply, Function.comp_apply]
  ring

omit [I.Boundaryless] [T2Space M] in
/-- The Levi-Civita derivative of a global field that agrees near `x` with `f = e^{λ} V`, for a
field `V` parallel for the conformal connection, in its own direction: if `(f x, f')` is
orthonormal then `∇_{f} F = dλ(f') f'` at `x`. -/
theorem cov_ext_frame (hdim : Module.finrank ℝ E = 2) (C : IsothermalChart g₀ cov x₀)
    {V : (y : M) → TangentSpace I y} (hV : ContMDiffOn I I.tangent ∞ (T% V) C.chart.source)
    (hpar : ∀ y ∈ C.chart.source, ∀ v : TangentSpace I y, confCovOf g₀ cov C.conf V y v = 0)
    {x : M} (hx : x ∈ C.chart.source) {F : (y : M) → TangentSpace I y}
    (hF : ContMDiff I I.tangent ∞ (T% F))
    (hFe : ∀ᶠ y in 𝓝 x, F y = Real.exp (C.conf y) • V y) (f' : TangentSpace I x)
    (h11 : g₀.inner x (Real.exp (C.conf x) • V x) (Real.exp (C.conf x) • V x) = 1)
    (h22 : g₀.inner x f' f' = 1) (h12 : g₀.inner x (Real.exp (C.conf x) • V x) f' = 0) :
    cov F x (Real.exp (C.conf x) • V x) = mvfderiv I C.conf x f' • f' := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g₀⟩
  set f : (y : M) → TangentSpace I y := fun y => Real.exp (C.conf y) • V y with hfdef
  have hsrc : C.chart.source ∈ 𝓝 x := C.chart.open_source.mem_nhds hx
  have hl : MDifferentiableAt I 𝓘(ℝ, ℝ) C.conf x :=
    (C.conf_smooth x).mdifferentiableAt (by simp)
  have hexp : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => Real.exp (C.conf y)) x :=
    Real.differentiable_exp.differentiableAt.mdifferentiableAt.comp x hl
  have hVd : MDifferentiableAt I I.tangent (T% V) x :=
    (hV.contMDiffAt hsrc).mdifferentiableAt (by simp)
  have hfd : MDifferentiableAt I I.tangent (T% f) x := by
    have hexp' : ContMDiffOn I 𝓘(ℝ) ∞ (fun y ↦ Real.exp (C.conf y)) C.chart.source :=
      (Real.contDiff_exp.contMDiff.comp C.conf_smooth).contMDiffOn
    exact ((hexp'.smul_section hV).contMDiffAt hsrc).mdifferentiableAt (by simp)
  have hFd : MDifferentiableAt I I.tangent (T% F) x := (hF x).mdifferentiableAt (by simp)
  -- the conformal connection differentiates `F = e^{λ} V` near `x` by the Leibniz rule
  have hhat : ∀ v : TangentSpace I x,
      confCovOf g₀ cov C.conf F x v = mvfderiv I C.conf x v • f x := by
    intro v
    have h1 : confCovOf g₀ cov C.conf F x = confCovOf g₀ cov C.conf f x :=
      (confCovOf g₀ cov C.conf).isCovariantDerivativeOn.congr_of_eventuallyEq hFd hfd
        univ_mem hFe
    have hfeq : f = (fun y => Real.exp (C.conf y)) • V := rfl
    have h2 := (confCovOf g₀ cov C.conf).isCovariantDerivativeOn.leibniz (s := univ) hVd hexp
      (mem_univ x)
    rw [h1, hfeq, h2]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hpar x hx v,
      smul_zero, zero_add]
    rw [mvfderiv_exp hl, mul_comm, mul_smul]
    rfl
  -- the conformal connection is `cov` plus the conformal difference tensor
  have hsplit : ∀ v : TangentSpace I x,
      confCovOf g₀ cov C.conf F x v = cov F x v + confForm I C.conf x (F x) v := fun v => rfl
  have hFx : F x = f x := hFe.self_of_nhds
  have key : cov F x (f x) = -(mvfderiv I C.conf x (f x)) • f x + grad I C.conf x := by
    have h := hsplit (f x)
    rw [hhat, hFx, confForm_apply] at h
    have h11' : inner ℝ (f x) (f x) = (1 : ℝ) := h11
    rw [h11', one_smul] at h
    rw [eq_sub_of_add_eq h.symm]
    module
  -- expand the gradient of `λ` in the orthonormal pair `(f x, f')`
  have hdim' : Module.finrank ℝ (TangentSpace I x) = 2 := hdim
  obtain ⟨b, hb0, hb1⟩ :=
    Submission.Obl.SphereFlow__surface_rounding.exists_orthonormalBasis_pair hdim' (f x) f'
      h11 h22 h12
  have hexpand := b.sum_repr' (grad I C.conf x)
  rw [Fin.sum_univ_two, hb0, hb1, real_inner_comm (grad I C.conf x) (f x),
    real_inner_comm (grad I C.conf x) f', inner_grad, inner_grad] at hexpand
  rw [key, ← hexpand]
  module

/-- `∇_{f₁} F₁ = dλ(f₂) f₂` at `x` for a global field `F₁` equal to `f₁` near `x`. -/
theorem cov_ext_f₁ (hdim : Module.finrank ℝ E = 2) (C : IsothermalChart g₀ cov x₀) {x : M}
    (hx : x ∈ C.chart.source) {F : (y : M) → TangentSpace I y}
    (hF : ContMDiff I I.tangent ∞ (T% F)) (hFe : ∀ᶠ y in 𝓝 x, F y = C.f₁ y) :
    cov F x (C.f₁ x) = mvfderiv I C.conf x (C.f₂ x) • C.f₂ x := by
  obtain ⟨o11, o22, o12⟩ := C.f_orthonormal hx
  exact cov_ext_frame hdim C C.smooth₁ C.parallel₁ hx hF hFe (C.f₂ x) o11 o22 o12

/-- `∇_{f₂} F₂ = dλ(f₁) f₁` at `x` for a global field `F₂` equal to `f₂` near `x`. -/
theorem cov_ext_f₂ (hdim : Module.finrank ℝ E = 2) (C : IsothermalChart g₀ cov x₀) {x : M}
    (hx : x ∈ C.chart.source) {F : (y : M) → TangentSpace I y}
    (hF : ContMDiff I I.tangent ∞ (T% F)) (hFe : ∀ᶠ y in 𝓝 x, F y = C.f₂ y) :
    cov F x (C.f₂ x) = mvfderiv I C.conf x (C.f₁ x) • C.f₁ x := by
  obtain ⟨o11, o22, o12⟩ := C.f_orthonormal hx
  exact cov_ext_frame hdim C C.smooth₂ C.parallel₂ hx hF hFe (C.f₁ x) o22 o11
    (by rw [metric_symm']; exact o12)

end IsothermalChart

/-- **The Laplacian in an isothermal chart.** The frame expression of the Laplacian of a smooth
function `w` at a point of an isothermal chart `z` with conformal factor `λ` is
`e^{2λ} Δ (w ∘ z⁻¹)`. -/
theorem frame_laplacian_chart (hdim : Module.finrank ℝ E = 2)
    (hg : ContMDiff I (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun x : M => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)))
    (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (Bundle.RiemannianBundle.mk g₀) cov)
    {x₀ : M} (C : IsothermalChart g₀ cov x₀) {w : M → ℝ} (hw : ContMDiff I 𝓘(ℝ, ℝ) ∞ w)
    {x : M} (hx : x ∈ C.chart.source) (X Y : (x : M) → TangentSpace I x)
    (hX : ContMDiff I (ModelWithCorners.tangent I) ∞
      (fun x : M => Bundle.TotalSpace.mk' E x (X x)))
    (hY : ContMDiff I (ModelWithCorners.tangent I) ∞
      (fun x : M => Bundle.TotalSpace.mk' E x (Y x)))
    (hXX : g₀.inner x (X x) (X x) = (1 : ℝ)) (hYY : g₀.inner x (Y x) (Y x) = (1 : ℝ))
    (hXY : g₀.inner x (X x) (Y x) = (0 : ℝ)) :
    (mvfderiv I (fun y : M => mvfderiv I w y (X y)) x (X x) -
        mvfderiv I w x (cov X x (X x))) +
      (mvfderiv I (fun y : M => mvfderiv I w y (Y y)) x (Y x) -
        mvfderiv I w x (cov Y x (Y x)))
      = Real.exp (2 * C.conf x) * Δ (w ∘ C.chart.symm) (C.chart x) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g₀⟩
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨g₀.inner, hg, fun _ _ _ ↦ rfl⟩
  obtain ⟨o11, o22, o12⟩ := C.f_orthonormal hx
  -- global smooth fields equal to the orthonormal frame `f₁, f₂` near `x`
  obtain ⟨F₁, hF₁, hF₁e⟩ :=
    exists_contMDiff_section_eventuallyEq C.chart.open_source hx C.contMDiffOn_f₁
  obtain ⟨F₂, hF₂, hF₂e⟩ :=
    exists_contMDiff_section_eventuallyEq C.chart.open_source hx C.contMDiffOn_f₂
  have hF₁x : F₁ x = C.f₁ x := hF₁e.self_of_nhds
  have hF₂x : F₂ x = C.f₂ x := hF₂e.self_of_nhds
  -- the frame expression does not depend on the orthonormal pair (both are the Laplacian)
  have hlap := (Submission.Obl.SphereFlow__surface_rounding.laplacian_eq_second_derivatives
      hdim cov hmet hw X Y hX hY x hXX hYY hXY).symm.trans
    (Submission.Obl.SphereFlow__surface_rounding.laplacian_eq_second_derivatives
      hdim cov hmet hw F₁ F₂ hF₁ hF₂ x (by rw [hF₁x]; exact o11) (by rw [hF₂x]; exact o22)
      (by rw [hF₁x, hF₂x]; exact o12))
  rw [hlap]
  have hD₁ : mvfderiv I (fun y => mvfderiv I w y (F₁ y)) x =
      mvfderiv I (fun y => mvfderiv I w y (C.f₁ y)) x := by
    apply mvfderiv_congr_germ
    filter_upwards [hF₁e] with y hy
    rw [hy]
  have hD₂ : mvfderiv I (fun y => mvfderiv I w y (F₂ y)) x =
      mvfderiv I (fun y => mvfderiv I w y (C.f₂ y)) x := by
    apply mvfderiv_congr_germ
    filter_upwards [hF₂e] with y hy
    rw [hy]
  rw [hD₁, hD₂, hF₁x, hF₂x, C.cov_ext_f₁ hdim hx hF₁ hF₁e, C.cov_ext_f₂ hdim hx hF₂ hF₂e,
    map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    C.mvfderiv_dir_frame hw (fun y hy => C.mvfderiv_f₁ hy) hx,
    C.mvfderiv_dir_frame hw (fun y hy => C.mvfderiv_f₂ hy) hx,
    C.mvfderiv_eq_fderiv_chart hw hx (C.f₁ x), C.mvfderiv_eq_fderiv_chart hw hx (C.f₂ x),
    C.mvfderiv_f₁ hx, C.mvfderiv_f₂ hx]
  set W := w ∘ C.chart.symm with hWdef
  have hζ : C.chart x ∈ C.chart.target := C.chart.map_source hx
  have hWs : ContDiffAt ℝ ∞ W (C.chart x) := C.contDiffAt_comp_symm hw hζ
  rw [laplacian_eq_fderiv_fderiv (hWs.of_le (by simp))]
  have hs1 : ((Real.exp (C.conf x) : ℝ) : ℂ) * 1 = Real.exp (C.conf x) • (1 : ℂ) := by
    simp [Complex.real_smul]
  have hs2 : ((Real.exp (C.conf x) : ℝ) : ℂ) * Complex.I = Real.exp (C.conf x) • Complex.I := by
    simp [Complex.real_smul]
  rw [hs1, hs2]
  simp only [map_smul, smul_apply, smul_eq_mul]
  rw [← IsothermalChart.exp_mul_exp]
  ring

/-- **Lemma L.** A function that near every point is the conformal factor of an isothermal chart
plus the spherical potential of a locally univalent holomorphic map is smooth and solves the
Liouville equation `Δ u = K₀ - e^{2u}`. (The hypotheses `_hc` and `_htor` are not needed.) -/
theorem liouville_of_local_sphPot (hdim : Module.finrank ℝ E = 2)
    (hg : ContMDiff I (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun x : M => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (_hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞) (_htor : cov.torsion = 0)
    (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (Bundle.RiemannianBundle.mk g₀) cov) {u : M → ℝ}
    (hloc : ∀ y : M, ∃ (x₀ : M) (C : IsothermalChart g₀ cov x₀) (φ : ℂ → ℂ),
      y ∈ C.chart.source ∧
      (∀ᶠ z in 𝓝 y, u z = C.conf z + sphPot φ (C.chart z)) ∧
      (∀ᶠ ζ in 𝓝 (C.chart y), AnalyticAt ℂ φ ζ ∧ deriv φ ζ ≠ 0)) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ u ∧
    ∀ (X Y : (x : M) → TangentSpace I x),
      ContMDiff I (ModelWithCorners.tangent I) ∞
        (fun x : M => Bundle.TotalSpace.mk' E x (X x)) →
      ContMDiff I (ModelWithCorners.tangent I) ∞
        (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) →
      ∀ (x : M), g₀.inner x (X x) (X x) = (1 : ℝ) → g₀.inner x (Y x) (Y x) = (1 : ℝ) →
        g₀.inner x (X x) (Y x) = (0 : ℝ) →
        (mvfderiv I (fun y : M => mvfderiv I u y (X y)) x (X x) -
            mvfderiv I u x (cov X x (X x))) +
          (mvfderiv I (fun y : M => mvfderiv I u y (Y y)) x (Y x) -
            mvfderiv I u x (cov Y x (Y x)))
          = g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x) -
            1 * Real.exp (2 * u x) := by
  -- smoothness: near each point `u = λ + sphPot φ ∘ z`
  have hsmooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ u := by
    intro y
    obtain ⟨x₀, C, φ, hy, hu, hφ⟩ := hloc y
    have hζ := hφ.self_of_nhds
    have h1 : ContDiffAt ℝ ∞ (sphPot φ) (C.chart y) := contDiffAt_sphPot hζ.1 hζ.2
    have h2 : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ C.chart y :=
      C.chart.contMDiffOn.contMDiffAt (C.chart.open_source.mem_nhds hy)
    have h3 : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun z => sphPot φ (C.chart z)) y :=
      h1.contMDiffAt.comp y h2
    have h4 : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun z => C.conf z + sphPot φ (C.chart z)) y :=
      (C.conf_smooth y).add h3
    exact h4.congr_of_eventuallyEq hu
  refine ⟨hsmooth, ?_⟩
  intro X Y hX hY x hXX hYY hXY
  obtain ⟨x₀, C, φ, hx, hu, hφ⟩ := hloc x
  -- split `u = λ + w`
  set w : M → ℝ := fun z => u z - C.conf z with hwdef
  have hw : ContMDiff I 𝓘(ℝ, ℝ) ∞ w := hsmooth.sub C.conf_smooth
  have hdu : ∀ y, mvfderiv I u y = mvfderiv I C.conf y + mvfderiv I w y := by
    intro y
    have h : u = fun y => C.conf y + w y := by
      funext y
      simp [w]
    rw [h, mvfderiv_fun_add ((C.conf_smooth y).mdifferentiableAt (by simp))
      ((hw y).mdifferentiableAt (by simp))]
  have hsplit : ∀ Z : (x : M) → TangentSpace I x,
      ContMDiff I (ModelWithCorners.tangent I) ∞
        (fun x : M => Bundle.TotalSpace.mk' E x (Z x)) →
      mvfderiv I (fun y => mvfderiv I u y (Z y)) x (Z x) - mvfderiv I u x (cov Z x (Z x)) =
        (mvfderiv I (fun y => mvfderiv I C.conf y (Z y)) x (Z x) -
            mvfderiv I C.conf x (cov Z x (Z x))) +
          (mvfderiv I (fun y => mvfderiv I w y (Z y)) x (Z x) -
            mvfderiv I w x (cov Z x (Z x))) := by
    intro Z hZ
    have hfun : (fun y => mvfderiv I u y (Z y)) =
        fun y => mvfderiv I C.conf y (Z y) + mvfderiv I w y (Z y) := by
      funext y
      rw [hdu y]
      rfl
    have hd1 : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => mvfderiv I C.conf y (Z y)) x :=
      (Submission.Obl.SphereFlow__connection_regularity.contMDiffAt_mvfderiv_apply
        (C.conf_smooth x) (hZ x)).mdifferentiableAt (by simp)
    have hd2 : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => mvfderiv I w y (Z y)) x :=
      (Submission.Obl.SphereFlow__connection_regularity.contMDiffAt_mvfderiv_apply
        (hw x) (hZ x)).mdifferentiableAt (by simp)
    rw [hfun, mvfderiv_fun_add hd1 hd2, hdu x]
    simp only [add_apply]
    ring
  -- in the chart, `w` is the spherical potential of `φ`
  have hζ : C.chart x ∈ C.chart.target := C.chart.map_source hx
  have hψ : Tendsto C.chart.symm (𝓝 (C.chart x)) (𝓝 x) := by
    have hc' : ContinuousAt C.chart.symm (C.chart x) :=
      (C.chart.symm.contMDiffOn.contMDiffAt (C.chart.open_target.mem_nhds hζ)).continuousAt
    have h := hc'.tendsto
    have hsx : C.chart.symm (C.chart x) = x := C.chart.left_inv hx
    rwa [hsx] at h
  have heq : (w ∘ C.chart.symm) =ᶠ[𝓝 (C.chart x)] sphPot φ := by
    filter_upwards [hψ.eventually hu, C.chart.open_target.mem_nhds hζ] with ζ h1 h2
    have hr : C.chart (C.chart.symm ζ) = ζ := C.chart.right_inv h2
    simp only [Function.comp_apply, w]
    rw [h1, hr]
    ring
  have hΔ : Δ (w ∘ C.chart.symm) (C.chart x) = -Real.exp (2 * sphPot φ (C.chart x)) := by
    rw [(laplacian_congr_nhds heq).self_of_nhds,
      laplacian_sphPot hφ.self_of_nhds.1 hφ.self_of_nhds.2]
  have hleq := C.conf_laplacian x hx X Y hX hY hXX hYY hXY
  have hweq := frame_laplacian_chart hdim hg hmet C hw hx X Y hX hY hXX hYY hXY
  rw [hΔ] at hweq
  have hux : u x = C.conf x + sphPot φ (C.chart x) := hu.self_of_nhds
  have hexp : Real.exp (2 * u x) =
      Real.exp (2 * C.conf x) * Real.exp (2 * sphPot φ (C.chart x)) := by
    rw [hux, ← Real.exp_add]
    ring_nf
  rw [hsplit X hX, hsplit Y hY]
  linear_combination hleq + hweq + hexp

end Submission.Obl.SphereFlow__surface_rounding.Complex
