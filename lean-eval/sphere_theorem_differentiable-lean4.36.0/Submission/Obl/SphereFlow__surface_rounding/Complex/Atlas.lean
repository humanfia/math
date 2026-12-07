import Submission.Obl.SphereFlow__surface_rounding.Complex.Transition

/-!
# The complex atlas of isothermal charts

The orientation determinant of two isothermal charts is symmetric, squares to `1`, is a cocycle
and is continuous on the common source. Composing an isothermal chart with complex conjugation
(and reversing the second frame vector) gives an isothermal chart of the opposite orientation.
A choice of isothermal charts whose orientation determinants are pairwise positive is a complex
atlas: its transitions are holomorphic, hence analytic.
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

variable {g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _)}
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}

/-! ### Algebra of the orientation determinant -/

section OrientDet

variable {x₁ x₂ x₃ : M}

/-- The orientation determinant is symmetric. -/
theorem orientDet_comm (C₁ : IsothermalChart g₀ cov x₁) (C₂ : IsothermalChart g₀ cov x₂)
    (y : M) : orientDet C₁ C₂ y = orientDet C₂ C₁ y := by
  simp only [orientDet, metric_symm' g₀ (C₁.f₁ y), metric_symm' g₀ (C₁.f₂ y)]
  ring

/-- The orientation determinant of a chart with itself is `1`. -/
theorem orientDet_self (C : IsothermalChart g₀ cov x₁) {y : M} (hy : y ∈ C.chart.source) :
    orientDet C C y = 1 := by
  obtain ⟨o11, o22, o12⟩ := C.f_orthonormal hy
  simp only [orientDet, o11, o22, metric_symm' g₀ (C.f₂ y) (C.f₁ y), o12]
  ring

/-- The orientation determinant is `±1`. -/
theorem orientDet_sq (hdim : Module.finrank ℝ E = 2) (C₁ : IsothermalChart g₀ cov x₁)
    (C₂ : IsothermalChart g₀ cov x₂) {y : M} (hy₁ : y ∈ C₁.chart.source)
    (hy₂ : y ∈ C₂.chart.source) : orientDet C₁ C₂ y ^ 2 = 1 := by
  obtain ⟨o11, o22, o12⟩ := C₁.f_orthonormal hy₁
  obtain ⟨p11, p22, p12⟩ := C₂.f_orthonormal hy₂
  have hpar := metric_parseval g₀ hdim o11 o22 o12
  have h1 := hpar (C₂.f₁ y) (C₂.f₁ y)
  have h2 := hpar (C₂.f₂ y) (C₂.f₂ y)
  have h3 := hpar (C₂.f₁ y) (C₂.f₂ y)
  rw [p11] at h1
  rw [p22] at h2
  rw [p12] at h3
  simp only [orientDet]
  set a := g₀.inner y (C₂.f₁ y) (C₁.f₁ y)
  set b := g₀.inner y (C₂.f₁ y) (C₁.f₂ y)
  set c := g₀.inner y (C₂.f₂ y) (C₁.f₁ y)
  set d := g₀.inner y (C₂.f₂ y) (C₁.f₂ y)
  linear_combination -(c ^ 2 + d ^ 2) * h1 - h2 + (a * c + b * d) * h3

/-- The orientation determinant is `1` or `-1`. -/
theorem orientDet_eq_one_or_eq_neg_one (hdim : Module.finrank ℝ E = 2)
    (C₁ : IsothermalChart g₀ cov x₁) (C₂ : IsothermalChart g₀ cov x₂) {y : M}
    (hy₁ : y ∈ C₁.chart.source) (hy₂ : y ∈ C₂.chart.source) :
    orientDet C₁ C₂ y = 1 ∨ orientDet C₁ C₂ y = -1 := by
  have h := orientDet_sq hdim C₁ C₂ hy₁ hy₂
  have h' : (orientDet C₁ C₂ y - 1) * (orientDet C₁ C₂ y + 1) = 0 := by
    linear_combination h
  rcases mul_eq_zero.mp h' with h'' | h''
  · left; linarith
  · right; linarith

/-- The orientation determinant is a cocycle. Only the frame of the middle chart is used, so
only `y ∈ C₂.chart.source` is needed. -/
theorem orientDet_mul (hdim : Module.finrank ℝ E = 2) (C₁ : IsothermalChart g₀ cov x₁)
    (C₂ : IsothermalChart g₀ cov x₂) (C₃ : IsothermalChart g₀ cov x₃) {y : M}
    (hy₂ : y ∈ C₂.chart.source) :
    orientDet C₁ C₃ y = orientDet C₁ C₂ y * orientDet C₂ C₃ y := by
  obtain ⟨o11, o22, o12⟩ := C₂.f_orthonormal hy₂
  have hpar := metric_parseval g₀ hdim o11 o22 o12
  have e11 := hpar (C₃.f₁ y) (C₁.f₁ y)
  have e12 := hpar (C₃.f₁ y) (C₁.f₂ y)
  have e21 := hpar (C₃.f₂ y) (C₁.f₁ y)
  have e22 := hpar (C₃.f₂ y) (C₁.f₂ y)
  rw [metric_symm' g₀ (C₁.f₁ y) (C₂.f₁ y), metric_symm' g₀ (C₁.f₁ y) (C₂.f₂ y)] at e11 e21
  rw [metric_symm' g₀ (C₁.f₂ y) (C₂.f₁ y), metric_symm' g₀ (C₁.f₂ y) (C₂.f₂ y)] at e12 e22
  simp only [orientDet]
  rw [e11, e12, e21, e22]
  ring

end OrientDet

/-! ### Smoothness of the orientation determinant -/

section Continuity

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]

variable {x₀ x₁ x₂ : M}

/-- The orthonormal frame `e^{λ} V` is smooth on the chart source. -/
theorem IsothermalChart.contMDiffOn_f₁ (C : IsothermalChart g₀ cov x₀) :
    ContMDiffOn I I.tangent ∞ (T% C.f₁) C.chart.source := by
  have hexp : ContMDiffOn I 𝓘(ℝ) ∞ (fun y ↦ Real.exp (C.conf y)) C.chart.source :=
    (Real.contDiff_exp.contMDiff.comp C.conf_smooth).contMDiffOn
  have h := hexp.smul_section C.smooth₁
  exact h

/-- The orthonormal frame `e^{λ} V` is smooth on the chart source. -/
theorem IsothermalChart.contMDiffOn_f₂ (C : IsothermalChart g₀ cov x₀) :
    ContMDiffOn I I.tangent ∞ (T% C.f₂) C.chart.source := by
  have hexp : ContMDiffOn I 𝓘(ℝ) ∞ (fun y ↦ Real.exp (C.conf y)) C.chart.source :=
    (Real.contDiff_exp.contMDiff.comp C.conf_smooth).contMDiffOn
  have h := hexp.smul_section C.smooth₂
  exact h

omit [CompleteSpace E] in
/-- The `g₀`-inner product of two vector fields that are smooth on a set is smooth there. -/
theorem contMDiffOn_metric_inner
    (hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)))
    {X Y : (y : M) → TangentSpace I y} {s : Set M}
    (hX : ContMDiffOn I I.tangent ∞ (T% X) s) (hY : ContMDiffOn I I.tangent ∞ (T% Y) s) :
    ContMDiffOn I 𝓘(ℝ) ∞ (fun y ↦ g₀.inner y (X y) (Y y)) s := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g₀⟩
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨g₀.inner, hg, fun _ _ _ ↦ rfl⟩
  change ContMDiffOn I 𝓘(ℝ) ∞ (fun y ↦ inner ℝ (X y) (Y y)) s
  exact ContMDiffOn.inner_bundle (E := TangentSpace I) hX hY

/-- The orientation determinant is smooth on the common source. -/
theorem contMDiffOn_orientDet
    (hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)))
    (C₁ : IsothermalChart g₀ cov x₁) (C₂ : IsothermalChart g₀ cov x₂) :
    ContMDiffOn I 𝓘(ℝ) ∞ (orientDet C₁ C₂) (C₁.chart.source ∩ C₂.chart.source) := by
  have a₁ := C₁.contMDiffOn_f₁.mono (inter_subset_left (t := C₂.chart.source))
  have a₂ := C₁.contMDiffOn_f₂.mono (inter_subset_left (t := C₂.chart.source))
  have b₁ := C₂.contMDiffOn_f₁.mono (inter_subset_right (s := C₁.chart.source))
  have b₂ := C₂.contMDiffOn_f₂.mono (inter_subset_right (s := C₁.chart.source))
  have k11 := contMDiffOn_metric_inner hg b₁ a₁
  have k22 := contMDiffOn_metric_inner hg b₂ a₂
  have k12 := contMDiffOn_metric_inner hg b₁ a₂
  have k21 := contMDiffOn_metric_inner hg b₂ a₁
  exact (k11.mul k22).sub (k12.mul k21)

/-- The orientation determinant is continuous on the common source. -/
theorem continuousOn_orientDet
    (hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)))
    (C₁ : IsothermalChart g₀ cov x₁) (C₂ : IsothermalChart g₀ cov x₂) :
    ContinuousOn (orientDet C₁ C₂) (C₁.chart.source ∩ C₂.chart.source) :=
  (contMDiffOn_orientDet hg C₁ C₂).continuousOn

end Continuity

/-! ### The conjugate chart -/

section Conj

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]

omit [CompleteSpace E] [IsManifold I ∞ M] in
theorem metric_neg_left (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _)) {y : M}
    (v w : TangentSpace I y) : g.inner y (-v) w = -g.inner y v w := by
  rw [map_neg]
  rfl

omit [CompleteSpace E] [IsManifold I ∞ M] in
theorem metric_neg_right (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _)) {y : M}
    (v w : TangentSpace I y) : g.inner y v (-w) = -g.inner y v w :=
  map_neg _ _

/-- A chart into `ℂ` followed by complex conjugation. -/
noncomputable def conjChart (Φ : PartialDiffeomorph I 𝓘(ℝ, ℂ) M ℂ ∞) :
    PartialDiffeomorph I 𝓘(ℝ, ℂ) M ℂ ∞ where
  toFun y := conj (Φ y)
  invFun z := Φ.symm (conj z)
  source := Φ.source
  target := (fun z : ℂ ↦ conj z) ⁻¹' Φ.target
  map_source' y hy := by
    show conj (conj (Φ y)) ∈ Φ.target
    rw [Complex.conj_conj]
    exact Φ.map_source hy
  map_target' z hz := Φ.map_target hz
  left_inv' y hy := by
    show Φ.symm (conj (conj (Φ y))) = y
    rw [Complex.conj_conj]
    exact Φ.left_inv hy
  right_inv' z hz := by
    show conj (Φ (Φ.symm (conj z))) = z
    rw [show Φ (Φ.symm (conj z)) = conj z from Φ.right_inv hz, Complex.conj_conj]
  open_source := Φ.open_source
  open_target := Φ.open_target.preimage Complex.continuous_conj
  contMDiffOn_toFun := by
    have hc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z : ℂ ↦ conj z) :=
      Complex.conjCLE.contDiff.contMDiff
    exact hc.comp_contMDiffOn Φ.contMDiffOn_toFun
  contMDiffOn_invFun := by
    have hc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z : ℂ ↦ conj z) :=
      Complex.conjCLE.contDiff.contMDiff
    exact Φ.contMDiffOn_invFun.comp hc.contMDiffOn (fun z hz ↦ hz)

omit [CompleteSpace E] [IsManifold I ∞ M] in
theorem conjChart_apply (Φ : PartialDiffeomorph I 𝓘(ℝ, ℂ) M ℂ ∞) (y : M) :
    conjChart Φ y = conj (Φ y) := rfl

omit [CompleteSpace E] [IsManifold I ∞ M] in
theorem conjChart_source (Φ : PartialDiffeomorph I 𝓘(ℝ, ℂ) M ℂ ∞) :
    (conjChart Φ).source = Φ.source := rfl

omit [CompleteSpace E] [IsManifold I ∞ M] in
/-- The differential of a chart followed by complex conjugation. -/
theorem mvfderiv_conjChart (Φ : PartialDiffeomorph I 𝓘(ℝ, ℂ) M ℂ ∞) {y : M}
    (hy : y ∈ Φ.source) (w : TangentSpace I y) :
    mvfderiv I (conjChart Φ) y w = conj (mvfderiv I Φ y w) := by
  have hΦ : MDifferentiableAt I 𝓘(ℝ, ℂ) Φ y := Φ.mdifferentiableAt (by simp) hy
  have hc : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ ↦ conj z) (Φ y) :=
    mdifferentiableAt_iff_differentiableAt.mpr (Complex.differentiable_conj _)
  have h := mvfderiv_comp_apply y hc hΦ w
  rw [mvfderiv_eq_fderiv] at h
  have hfd : fderiv ℝ (fun z : ℂ ↦ conj z) (Φ y) = (Complex.conjCLE : ℂ →L[ℝ] ℂ) :=
    Complex.conjCLE.fderiv
  rw [hfd] at h
  exact h

variable {x₀ x₁ x₂ : M}

/-- The conjugate of an isothermal chart: the chart followed by complex conjugation, with the
same conformal factor and the second frame vector reversed. -/
noncomputable def IsothermalChart.conj (C : IsothermalChart g₀ cov x₀) :
    IsothermalChart g₀ cov x₀ where
  chart := conjChart C.chart
  mem_source := C.mem_source
  conf := C.conf
  conf_smooth := C.conf_smooth
  conf_laplacian := C.conf_laplacian
  frame₁ := C.frame₁
  frame₂ := fun y ↦ -C.frame₂ y
  smooth₁ := C.smooth₁
  smooth₂ := C.smooth₂.neg_section
  parallel₁ := C.parallel₁
  parallel₂ := fun y hy w ↦ by
    have hσ : MDifferentiableAt I I.tangent (T% C.frame₂) y :=
      (C.smooth₂.contMDiffAt (C.chart.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
    have h := (confCovOf g₀ cov C.conf).isCovariantDerivativeOn.smul_const (s := univ)
      (-1 : ℝ) hσ (mem_univ y)
    have heq : (fun y ↦ -C.frame₂ y) = (-1 : ℝ) • C.frame₂ := by
      funext y'
      simp
    rw [heq, h]
    simp [C.parallel₂ y hy w]
  orthonormal := fun y hy ↦ by
    obtain ⟨h1, h2, h3⟩ := C.orthonormal y hy
    refine ⟨h1, ?_, ?_⟩
    · simpa only [metric_neg_left, metric_neg_right, neg_neg] using h2
    · simp only [metric_neg_right, mul_neg, h3, neg_zero]
  mvfderiv_eq := fun y hy w ↦ by
    rw [mvfderiv_conjChart C.chart hy w, C.mvfderiv_eq y hy w]
    simp only [map_neg, mul_neg, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
      Complex.ofReal_neg]
    ring

namespace IsothermalChart

theorem conj_chart_apply (C : IsothermalChart g₀ cov x₀) (y : M) :
    C.conj.chart y = conj (C.chart y) := rfl

theorem conj_source (C : IsothermalChart g₀ cov x₀) : C.conj.chart.source = C.chart.source := rfl

theorem conj_conf (C : IsothermalChart g₀ cov x₀) : C.conj.conf = C.conf := rfl

theorem conj_frame₁ (C : IsothermalChart g₀ cov x₀) (y : M) : C.conj.frame₁ y = C.frame₁ y :=
  rfl

theorem conj_frame₂ (C : IsothermalChart g₀ cov x₀) (y : M) :
    C.conj.frame₂ y = -C.frame₂ y := rfl

theorem conj_f₁ (C : IsothermalChart g₀ cov x₀) (y : M) : C.conj.f₁ y = C.f₁ y := rfl

theorem conj_f₂ (C : IsothermalChart g₀ cov x₀) (y : M) : C.conj.f₂ y = -C.f₂ y := by
  show Real.exp (C.conf y) • (-C.frame₂ y) = -(Real.exp (C.conf y) • C.frame₂ y)
  rw [smul_neg]

end IsothermalChart

/-- Conjugating the first chart reverses the orientation determinant. -/
theorem orientDet_conj_left (C₁ : IsothermalChart g₀ cov x₁) (C₂ : IsothermalChart g₀ cov x₂)
    (y : M) : orientDet C₁.conj C₂ y = -orientDet C₁ C₂ y := by
  simp only [orientDet, IsothermalChart.conj_f₁, IsothermalChart.conj_f₂, metric_neg_right]
  ring

/-- Conjugating the second chart reverses the orientation determinant. -/
theorem orientDet_conj_right (C₁ : IsothermalChart g₀ cov x₁) (C₂ : IsothermalChart g₀ cov x₂)
    (y : M) : orientDet C₁ C₂.conj y = -orientDet C₁ C₂ y := by
  simp only [orientDet, IsothermalChart.conj_f₁, IsothermalChart.conj_f₂, metric_neg_left]
  ring

end Conj

/-! ### The complex atlas -/

section Atlas

set_option warn.classDefReducibility false in
/-- The complex atlas given by a choice of isothermal charts. -/
noncomputable def isoAtlas (c : ∀ x : M, IsothermalChart g₀ cov x) : ChartedSpace ℂ M where
  atlas := Set.range fun x ↦ (c x).chart.toOpenPartialHomeomorph
  chartAt x := (c x).chart.toOpenPartialHomeomorph
  mem_chart_source x := (c x).mem_source
  chart_mem_atlas x := ⟨x, rfl⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
theorem isoAtlas_chartAt (c : ∀ x : M, IsothermalChart g₀ cov x) (x : M) :
    @chartAt ℂ _ M _ (isoAtlas c) x = (c x).chart.toOpenPartialHomeomorph := rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
theorem isoAtlas_atlas (c : ∀ x : M, IsothermalChart g₀ cov x) :
    @atlas ℂ _ M _ (isoAtlas c) = Set.range fun x ↦ (c x).chart.toOpenPartialHomeomorph := rfl

/-- Isothermal charts with pairwise positive orientation determinants form an analytic complex
atlas: the transitions are complex differentiable on open sets, hence analytic. -/
theorem isManifold_isoAtlas (hdim : Module.finrank ℝ E = 2)
    (c : ∀ x : M, IsothermalChart g₀ cov x)
    (hor : ∀ x y p, p ∈ (c x).chart.source → p ∈ (c y).chart.source →
      0 < orientDet (c x) (c y) p) :
    @IsManifold ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) ω M _ (isoAtlas c) := by
  refine @isManifold_of_contDiffOn ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) ω M _ (isoAtlas c) ?_
  rintro e e' ⟨x, rfl⟩ ⟨x', rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id,
    preimage_id_eq, id_eq, inter_univ, Function.id_comp, Function.comp_id]
  set e := (c x).chart.toOpenPartialHomeomorph
  set e' := (c x').chart.toOpenPartialHomeomorph
  have hopen : IsOpen (e.symm ≫ₕ e').source := (e.symm ≫ₕ e').open_source
  refine DifferentiableOn.contDiffOn ?_ hopen
  intro ζ hζ
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hζ
  obtain ⟨hζt, hζs⟩ := hζ
  set p := e.symm ζ
  have hp₁ : p ∈ (c x).chart.source := e.map_target hζt
  have hp₂ : p ∈ (c x').chart.source := hζs
  have hζp : (c x).chart p = ζ := e.right_inv hζt
  have hd := transition_differentiableAt hdim (c x) (c x') hp₁ hp₂ (hor x x' p hp₁ hp₂)
  rw [hζp] at hd
  exact hd.differentiableWithinAt

end Atlas

end Submission.Obl.SphereFlow__surface_rounding.Complex
