import Submission.Obl.SphereFlow__surface_rounding.Complex.Isothermal

/-!
# Transitions between isothermal charts

The differential of an isothermal chart `z` at `y` is `e^{λ} ι_f`, where `ι_f(w) = g₀(w, f₁) +
i g₀(w, f₂)` for the `g₀`-orthonormal frame `f = e^{λ} V`. For two isothermal charts the frames
differ by an orthogonal matrix; when its determinant is positive (same orientation) the
transition map is complex differentiable.
-/

open Bundle CovariantDerivative VectorField LeanEval.Geometry.SphereTheorem Set Filter
open scoped Manifold ContDiff Topology ComplexConjugate

namespace Submission.Obl.SphereFlow__surface_rounding.Complex

open Submission.Obl.constant_curvature_sphere
open Submission.Obl.SphereFlow__conformal_surface_rounding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem metric_smul_smul (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (y : M)
    (a b : ℝ) (v w : TangentSpace I y) : g.inner y (a • v) (b • w) = a * b * g.inner y v w := by
  simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

/-- Parseval for an explicit metric in a two-dimensional fiber. -/
theorem metric_parseval (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (hdim : Module.finrank ℝ E = 2) {y : M} {e₁ e₂ : TangentSpace I y}
    (h11 : g.inner y e₁ e₁ = 1) (h22 : g.inner y e₂ e₂ = 1) (h12 : g.inner y e₁ e₂ = 0)
    (v w : TangentSpace I y) :
    g.inner y v w = g.inner y v e₁ * g.inner y w e₁ + g.inner y v e₂ * g.inner y w e₂ := by
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  change inner ℝ e₁ e₁ = (1 : ℝ) at h11
  change inner ℝ e₂ e₂ = (1 : ℝ) at h22
  change inner ℝ e₁ e₂ = (0 : ℝ) at h12
  change inner ℝ v w = inner ℝ v e₁ * inner ℝ w e₁ + inner ℝ v e₂ * inner ℝ w e₂
  have hon : Orthonormal ℝ ![e₁, e₂] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    · simpa using h11
    · simpa using h12
    · simpa [real_inner_comm e₂ e₁] using h12
    · simpa using h22
  have hcard : Fintype.card (Fin 2) = Module.finrank ℝ (TangentSpace I y) := by
    simp only [Fintype.card_fin]
    exact hdim.symm
  let b := (basisOfOrthonormalOfCardEqFinrank hon hcard).toOrthonormalBasis (by simpa using hon)
  have hb := b.sum_inner_mul_inner v w
  simp only [Fin.sum_univ_two, b, Module.Basis.coe_toOrthonormalBasis,
    coe_basisOfOrthonormalOfCardEqFinrank, Matrix.cons_val_zero, Matrix.cons_val_one] at hb
  rw [← hb, real_inner_comm e₁ w, real_inner_comm e₂ w]

theorem metric_symm' (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _)) {y : M}
    (v w : TangentSpace I y) : g.inner y v w = g.inner y w v :=
  g.symm y v w

variable {g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _)}
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}

namespace IsothermalChart

variable {x₀ : M}

/-- The `g₀`-orthonormal frame of an isothermal chart: `e^{λ} V`. -/
noncomputable def f₁ (C : IsothermalChart g₀ cov x₀) (y : M) : TangentSpace I y :=
  Real.exp (C.conf y) • C.frame₁ y

/-- The `g₀`-orthonormal frame of an isothermal chart: `e^{λ} V`. -/
noncomputable def f₂ (C : IsothermalChart g₀ cov x₀) (y : M) : TangentSpace I y :=
  Real.exp (C.conf y) • C.frame₂ y

theorem exp_mul_exp (c : ℝ) : Real.exp c * Real.exp c = Real.exp (2 * c) := by
  rw [← Real.exp_add]; ring_nf

theorem f_orthonormal (C : IsothermalChart g₀ cov x₀) {y : M} (hy : y ∈ C.chart.source) :
    g₀.inner y (C.f₁ y) (C.f₁ y) = 1 ∧ g₀.inner y (C.f₂ y) (C.f₂ y) = 1 ∧
      g₀.inner y (C.f₁ y) (C.f₂ y) = 0 := by
  obtain ⟨h1, h2, h3⟩ := C.orthonormal y hy
  simp only [f₁, f₂, metric_smul_smul, exp_mul_exp]
  exact ⟨h1, h2, h3⟩

/-- The differential of an isothermal chart in its orthonormal frame. -/
theorem mvfderiv_eq_frame (C : IsothermalChart g₀ cov x₀) {y : M} (hy : y ∈ C.chart.source)
    (w : TangentSpace I y) :
    mvfderiv I C.chart y w = (Real.exp (C.conf y) : ℂ) *
      (((g₀.inner y w (C.f₁ y) : ℝ) : ℂ) + ((g₀.inner y w (C.f₂ y) : ℝ) : ℂ) * Complex.I) := by
  rw [C.mvfderiv_eq y hy w]
  have h1 : g₀.inner y w (C.f₁ y) = Real.exp (C.conf y) * g₀.inner y w (C.frame₁ y) := by
    simp only [f₁, map_smul, smul_eq_mul]
  have h2 : g₀.inner y w (C.f₂ y) = Real.exp (C.conf y) * g₀.inner y w (C.frame₂ y) := by
    simp only [f₂, map_smul, smul_eq_mul]
  rw [h1, h2, ← exp_mul_exp]
  push_cast
  ring

end IsothermalChart

/-- The orientation determinant of two isothermal charts at a common point. -/
noncomputable def orientDet {x₁ x₂ : M} (C₁ : IsothermalChart g₀ cov x₁)
    (C₂ : IsothermalChart g₀ cov x₂) (y : M) : ℝ :=
  g₀.inner y (C₂.f₁ y) (C₁.f₁ y) * g₀.inner y (C₂.f₂ y) (C₁.f₂ y) -
    g₀.inner y (C₂.f₁ y) (C₁.f₂ y) * g₀.inner y (C₂.f₂ y) (C₁.f₁ y)

/-- Two orthonormal frames of a plane with positive orientation determinant differ by a
rotation. -/
theorem rotation_of_orthonormal {a b c d : ℝ} (h1 : a ^ 2 + b ^ 2 = 1) (h2 : c ^ 2 + d ^ 2 = 1)
    (h3 : a * c + b * d = 0) (hD : 0 < a * d - b * c) : d = a ∧ c = -b := by
  have key : (a * d - b * c) ^ 2 = 1 := by
    linear_combination (c ^ 2 + d ^ 2) * h1 + h2 - (a * c + b * d) * h3
  have hD1 : a * d - b * c = 1 := by nlinarith [key, hD]
  have hsq : (d - a) ^ 2 + (c + b) ^ 2 = 0 := by linear_combination h1 + h2 - 2 * hD1
  have hda : (d - a) ^ 2 = 0 := by nlinarith [sq_nonneg (d - a), sq_nonneg (c + b)]
  have hcb : (c + b) ^ 2 = 0 := by nlinarith [sq_nonneg (d - a), sq_nonneg (c + b)]
  have hda' := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hda
  have hcb' := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hcb
  constructor <;> linarith

/-- With the same orientation, the differential of the second chart is a complex multiple of the
differential of the first. -/
theorem mvfderiv_transition_mul (hdim : Module.finrank ℝ E = 2) {x₁ x₂ : M}
    (C₁ : IsothermalChart g₀ cov x₁) (C₂ : IsothermalChart g₀ cov x₂) {y : M}
    (hy₁ : y ∈ C₁.chart.source) (hy₂ : y ∈ C₂.chart.source) (hD : 0 < orientDet C₁ C₂ y) :
    ∃ μ : ℂ, ∀ w : TangentSpace I y, mvfderiv I C₂.chart y w = μ * mvfderiv I C₁.chart y w := by
  obtain ⟨o11, o22, o12⟩ := C₁.f_orthonormal hy₁
  obtain ⟨p11, p22, p12⟩ := C₂.f_orthonormal hy₂
  set a := g₀.inner y (C₂.f₁ y) (C₁.f₁ y)
  set b := g₀.inner y (C₂.f₁ y) (C₁.f₂ y)
  set c := g₀.inner y (C₂.f₂ y) (C₁.f₁ y)
  set d := g₀.inner y (C₂.f₂ y) (C₁.f₂ y)
  have hpar := metric_parseval g₀ hdim o11 o22 o12
  have h1 : a ^ 2 + b ^ 2 = 1 := by
    have := hpar (C₂.f₁ y) (C₂.f₁ y)
    rw [p11] at this
    linear_combination -this
  have h2 : c ^ 2 + d ^ 2 = 1 := by
    have := hpar (C₂.f₂ y) (C₂.f₂ y)
    rw [p22] at this
    linear_combination -this
  have h3 : a * c + b * d = 0 := by
    have := hpar (C₂.f₁ y) (C₂.f₂ y)
    rw [p12] at this
    linear_combination -this
  have hD' : 0 < a * d - b * c := by
    simpa only [orientDet, a, b, c, d] using hD
  obtain ⟨hda, hcb⟩ := rotation_of_orthonormal h1 h2 h3 hD'
  refine ⟨(Real.exp (C₂.conf y) / Real.exp (C₁.conf y) : ℝ) * ((a : ℂ) - (b : ℂ) * Complex.I),
    fun w ↦ ?_⟩
  rw [C₁.mvfderiv_eq_frame hy₁ w, C₂.mvfderiv_eq_frame hy₂ w]
  have hw1 : g₀.inner y w (C₂.f₁ y) =
      a * g₀.inner y w (C₁.f₁ y) + b * g₀.inner y w (C₁.f₂ y) := by
    rw [hpar w (C₂.f₁ y)]
    simp only [a, b, metric_symm' g₀ (C₁.f₁ y), metric_symm' g₀ (C₁.f₂ y)]
    ring
  have hw2 : g₀.inner y w (C₂.f₂ y) =
      c * g₀.inner y w (C₁.f₁ y) + d * g₀.inner y w (C₁.f₂ y) := by
    rw [hpar w (C₂.f₂ y)]
    simp only [c, d, metric_symm' g₀ (C₁.f₁ y), metric_symm' g₀ (C₁.f₂ y)]
    ring
  rw [hw1, hw2, hda, hcb]
  have he : Real.exp (C₁.conf y) ≠ 0 := (Real.exp_pos _).ne'
  push_cast
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Every complex number is the image of a tangent vector under the chart differential. -/
theorem exists_mvfderiv_eq {x₁ : M} (C₁ : IsothermalChart g₀ cov x₁) {y : M}
    (hy₁ : y ∈ C₁.chart.source) (v : ℂ) :
    ∃ w : TangentSpace I y, mvfderiv I C₁.chart y w = v := by
  obtain ⟨o11, o22, o12⟩ := C₁.f_orthonormal hy₁
  refine ⟨Real.exp (-C₁.conf y) • (v.re • C₁.f₁ y + v.im • C₁.f₂ y), ?_⟩
  rw [C₁.mvfderiv_eq_frame hy₁]
  have h1 : g₀.inner y (Real.exp (-C₁.conf y) • (v.re • C₁.f₁ y + v.im • C₁.f₂ y)) (C₁.f₁ y) =
      Real.exp (-C₁.conf y) * v.re := by
    simp only [map_smul, map_add, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
      smul_eq_mul, o11, metric_symm' g₀ (C₁.f₂ y) (C₁.f₁ y), o12]
    ring
  have h2 : g₀.inner y (Real.exp (-C₁.conf y) • (v.re • C₁.f₁ y + v.im • C₁.f₂ y)) (C₁.f₂ y) =
      Real.exp (-C₁.conf y) * v.im := by
    simp only [map_smul, map_add, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
      smul_eq_mul, o22, o12]
    ring
  rw [h1, h2]
  have he : Real.exp (C₁.conf y) * Real.exp (-C₁.conf y) = 1 := by
    rw [← Real.exp_add]; simp
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.add_im]
    push_cast
    linear_combination v.re * he
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.add_im]
    push_cast
    linear_combination v.im * he

/-- Isothermal charts with the same orientation have complex differentiable transitions. -/
theorem transition_differentiableAt (hdim : Module.finrank ℝ E = 2) {x₁ x₂ : M}
    (C₁ : IsothermalChart g₀ cov x₁) (C₂ : IsothermalChart g₀ cov x₂) {y : M}
    (hy₁ : y ∈ C₁.chart.source) (hy₂ : y ∈ C₂.chart.source) (hD : 0 < orientDet C₁ C₂ y) :
    DifferentiableAt ℂ (C₂.chart ∘ C₁.chart.symm) (C₁.chart y) := by
  obtain ⟨μ, hμ⟩ := mvfderiv_transition_mul hdim C₁ C₂ hy₁ hy₂ hD
  set ζ := C₁.chart y
  have hζ : ζ ∈ C₁.chart.target := C₁.chart.map_source hy₁
  have hsymm : C₁.chart.symm ζ = y := C₁.chart.left_inv hy₁
  have hd1 : MDifferentiableAt 𝓘(ℝ, ℂ) I C₁.chart.symm ζ :=
    C₁.chart.symm.mdifferentiableAt (by simp) hζ
  have hd2 : MDifferentiableAt I 𝓘(ℝ, ℂ) C₂.chart (C₁.chart.symm ζ) := by
    rw [hsymm]; exact C₂.chart.mdifferentiableAt (by simp) hy₂
  have hτ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (C₂.chart ∘ C₁.chart.symm) ζ := hd2.comp ζ hd1
  have hτd : DifferentiableAt ℝ (C₂.chart ∘ C₁.chart.symm) ζ :=
    mdifferentiableAt_iff_differentiableAt.mp hτ
  have hC₁ : MDifferentiableAt I 𝓘(ℝ, ℂ) C₁.chart y := C₁.chart.mdifferentiableAt (by simp) hy₁
  have hgerm : (C₂.chart ∘ C₁.chart.symm) ∘ C₁.chart =ᶠ[𝓝 y] C₂.chart := by
    filter_upwards [C₁.chart.open_source.mem_nhds hy₁] with y' hy'
    simp only [Function.comp_apply, PartialDiffeomorph.symm_toPartialEquiv,
      PartialEquiv.left_inv _ hy']
  have hchain (w : TangentSpace I y) :
      fderiv ℝ (C₂.chart ∘ C₁.chart.symm) ζ (mvfderiv I C₁.chart y w) =
        mvfderiv I C₂.chart y w := by
    have h := mvfderiv_comp_apply y (hτ) hC₁ w
    rw [mvfderiv_congr_germ hgerm, mvfderiv_eq_fderiv] at h
    rw [h]
    rfl
  have hlin : fderiv ℝ (C₂.chart ∘ C₁.chart.symm) ζ =
      (μ • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ := by
    ext1 v
    obtain ⟨w, hw⟩ := exists_mvfderiv_eq C₁ hy₁ v
    rw [← hw, hchain, hμ]
    simp [smul_eq_mul]
  exact (hasFDerivAt_of_restrictScalars ℝ (hτd.hasFDerivAt) hlin.symm).differentiableAt

end Submission.Obl.SphereFlow__surface_rounding.Complex
