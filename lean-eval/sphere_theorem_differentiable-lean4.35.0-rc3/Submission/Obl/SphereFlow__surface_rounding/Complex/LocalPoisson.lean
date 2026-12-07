import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__surface_poisson_normalization
import Submission.Obl.SphereFlow__PoissonSurface__poincare_inequality.Manifold
import Submission.Obl.SphereFlow__surface_rounding.Reduction

/-!
# A local curvature potential

On a compact connected surface, the accepted Poisson theory (o107–o112, assembled exactly as in
the proof of o053) solves `Δ w = f` for every smooth `f` of integral zero. With a cutoff equal
to `1` near a point `x₀` and `0` near another point, this gives a smooth `λ` with
`Δ₀ λ = K₀` on a neighbourhood of `x₀` (frame form). Such a `λ` makes `e^{2λ} g₀` flat near
`x₀` (`ConformalFlat.lean`), the first step towards isothermal charts.
-/

open Bundle MeasureTheory Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__surface_rounding.Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [ModelWithCorners.Boundaryless I] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- The frame form of `Δ w = f` at every point. -/
def FrameLaplacianEq (g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (w f : M → ℝ) (x : M) : Prop :=
  ∀ (X Y : (x : M) → TangentSpace I x),
    ContMDiff I (ModelWithCorners.tangent I) ∞ (fun x : M => Bundle.TotalSpace.mk' E x (X x)) →
    ContMDiff I (ModelWithCorners.tangent I) ∞ (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) →
    g₀.inner x (X x) (X x) = (1 : ℝ) → g₀.inner x (Y x) (Y x) = (1 : ℝ) →
    g₀.inner x (X x) (Y x) = (0 : ℝ) →
    (mvfderiv I (fun y : M => mvfderiv I w y (X y)) x (X x) - mvfderiv I w x (cov X x (X x))) +
      (mvfderiv I (fun y : M => mvfderiv I w y (Y y)) x (Y x) - mvfderiv I w x (cov Y x (Y x)))
      = f x

/-- Mean-zero Poisson solvability on a compact connected surface, with an open-positive
volume measure. -/
theorem exists_poisson_solver (g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (hdim : Module.finrank ℝ E = 2)
    (hg : ContMDiff I (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun x : M => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞) (htor : cov.torsion = 0)
    (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (Bundle.RiemannianBundle.mk g₀) cov)
    [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E] [BorelSpace E] :
    ∃ μ : Measure M, IsFiniteMeasure μ ∧ Measure.IsOpenPosMeasure μ ∧
      ∀ f : M → ℝ, ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ f → (∫ x, f x ∂μ) = 0 →
        ∃ w : M → ℝ, ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ w ∧
          ∀ x, FrameLaplacianEq g₀ cov w f x := by
  obtain ⟨μ, hfin, hne, hVN⟩ :=
    Submission.SphereFlow.PoissonSurface.riemannian_volume g₀ hdim hg
  have _ : IsFiniteMeasure μ := hfin
  have hG := Submission.SphereFlow.PoissonSurface.green_identity g₀ hdim hg cov hc htor hmet μ hfin
    hVN
  obtain ⟨C, hC, hP⟩ := Submission.SphereFlow.PoissonSurface.poincare_inequality g₀ hdim hg μ hfin
    (by
      intro x₀
      obtain ⟨ρ, Q, h1, h2, h3, -, h5, h6, h7, h8⟩ := hVN x₀
      exact ⟨ρ, Q, h1, h2, h3, h5, h6, h7, h8⟩)
  have hpos : Measure.IsOpenPosMeasure μ := ⟨by
    intro U hU hUn
    obtain ⟨x, hx⟩ := hUn
    obtain ⟨ρ, Q, hρ, hρpos, hmap, -⟩ := hVN x
    exact Submission.Obl.SphereFlow__PoissonSurface__poincare_inequality.chart_measure_ne_zero
      (Submission.Obl.SphereFlow__PoissonSurface__poincare_inequality.modelChart (I := I) x)
      hρ.continuousOn hρpos hmap hU hx (mem_extChartAt_source x)⟩
  refine ⟨μ, hfin, hpos, ?_⟩
  intro f hf hmean
  obtain ⟨u, -, hweak, hchart⟩ :=
    Submission.SphereFlow.PoissonSurface.weak_solution g₀ hdim hg cov hc htor hmet μ hfin
      (by
        intro x₀
        obtain ⟨ρ, Q, h1, h2, h3, -, h5, h6, h7, h8⟩ := hVN x₀
        exact ⟨ρ, Q, h1, h2, h3, h5, h6, h7, h8⟩)
      hG ⟨C, hC, hP⟩ f hf hmean
  obtain ⟨w, hw, hΔ⟩ :=
    Submission.SphereFlow.PoissonSurface.classical_solution g₀ hdim hg cov hc htor hmet μ hfin
      (by
        intro x₀
        obtain ⟨ρ, Q, h1, h2, h3, -, h5, h6, h7, h8⟩ := hVN x₀
        exact ⟨ρ, Q, h1, h2, h3, h5, h6, h7, h8⟩)
      hG f u hf hweak
      (by
        intro x₀
        obtain ⟨A, F, G, h1, h2, h3, h4, h5, h6⟩ := hchart x₀
        exact Submission.SphereFlow.PoissonSurface.local_regularity hdim _
          (isOpen_extChartAt_target x₀) A F G _ h1 h2 h3 h4 h5 h6)
  exact ⟨w, hw, fun x X Y hX hY h1 h2 h3 ↦ hΔ X Y hX hY x h1 h2 h3⟩

omit [CompleteSpace E] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] in
include I in
/-- A surface point has another point. -/
theorem exists_ne_point (hdim : Module.finrank ℝ E = 2) (x₀ : M) : ∃ x₁ : M, x₁ ≠ x₀ := by
  have hE : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [hdim]; norm_num)
  let φ := extChartAt I x₀
  have hz : φ x₀ ∈ φ.target := φ.map_source (mem_extChartAt_source x₀)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_extChartAt_target x₀) _ hz
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let z₁ := φ x₀ + (r / (2 * ‖v‖)) • v
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hz₁ : z₁ ∈ φ.target := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [z₁, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    rw [abs_of_pos (by positivity)]
    field_simp
    linarith
  refine ⟨φ.symm z₁, fun h ↦ ?_⟩
  have h' : φ (φ.symm z₁) = φ x₀ := by rw [h]
  rw [φ.right_inv hz₁] at h'
  have : (r / (2 * ‖v‖)) • v = 0 := by
    have := congrArg (fun z ↦ z - φ x₀) h'
    simpa [z₁] using this
  rcases smul_eq_zero.mp this with h0 | h0
  · have : 0 < r / (2 * ‖v‖) := by positivity
    linarith
  · exact hv h0

/-- A smooth function solving `Δ₀ λ = K₀` on a neighbourhood of a given point (frame form). -/
theorem exists_local_curvature_potential
    (g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (hdim : Module.finrank ℝ E = 2)
    (hg : ContMDiff I (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun x : M => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞) (htor : cov.torsion = 0)
    (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (Bundle.RiemannianBundle.mk g₀) cov)
    (hpos : ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
      ∀ x, g₀.inner x (X x) (X x) = 1 → g₀.inner x (Y x) (Y x) = 1 →
        g₀.inner x (X x) (Y x) = 0 →
        0 < g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x))
    (x₀ : M) :
    ∃ (l : M → ℝ) (U : Set M), ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ l ∧ IsOpen U ∧ x₀ ∈ U ∧
      ∀ x ∈ U, ∀ (X Y : (x : M) → TangentSpace I x),
        ContMDiff I (ModelWithCorners.tangent I) ∞ (fun x : M => Bundle.TotalSpace.mk' E x (X x)) →
        ContMDiff I (ModelWithCorners.tangent I) ∞ (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) →
        g₀.inner x (X x) (X x) = (1 : ℝ) → g₀.inner x (Y x) (Y x) = (1 : ℝ) →
        g₀.inner x (X x) (Y x) = (0 : ℝ) →
        (mvfderiv I (fun y : M => mvfderiv I l y (X y)) x (X x) - mvfderiv I l x (cov X x (X x))) +
          (mvfderiv I (fun y : M => mvfderiv I l y (Y y)) x (Y x) -
            mvfderiv I l x (cov Y x (Y x)))
          = g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x) := by
  classical
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  obtain ⟨μ, hfin, hopen, hsolve⟩ := exists_poisson_solver g₀ hdim hg cov hc htor hmet
  have _ : IsFiniteMeasure μ := hfin
  have _ : Measure.IsOpenPosMeasure μ := hopen
  obtain ⟨K, hK, -, hKform⟩ :=
    Submission.Obl.SphereFlow__surface_rounding.exists_smooth_positive_gaussianCurvature
      g₀ hdim hg cov hc htor hmet hpos
  obtain ⟨x₁, hx₁⟩ := exists_ne_point (I := I) hdim x₀
  have hdisj : Disjoint ({x₁} : Set M) {x₀} := by
    rw [Set.disjoint_singleton]
    exact hx₁
  obtain ⟨χ, hχ0, hχ1, hχI⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed I (n := (⊤ : ℕ∞))
    isClosed_singleton isClosed_singleton hdisj
  have hχs : ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ (χ : M → ℝ) := χ.contMDiff
  have hcont : Continuous (fun x ↦ 1 - χ x) := continuous_const.sub χ.contMDiff.continuous
  have hnn : 0 ≤ fun x ↦ 1 - χ x := fun x ↦ by
    have := (hχI x).2
    simp only [Pi.zero_apply]
    linarith
  have hχx₁ : χ x₁ = 0 := (hχ0.self_of_nhdsSet x₁ rfl)
  have hint_pos : 0 < ∫ x, (1 - χ x) ∂μ := by
    apply hcont.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (HasCompactSupport.of_compactSpace _) hnn (x := x₁)
    simp [hχx₁]
  let c := (∫ x, K x ∂μ) / ∫ x, (1 - χ x) ∂μ
  let f : M → ℝ := fun x ↦ K x - c * (1 - χ x)
  have hf : ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ f :=
    hK.sub (contMDiff_const.mul (contMDiff_const.sub hχs))
  have hKi : Integrable K μ := hK.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace K)
  have hχi : Integrable (fun x ↦ 1 - χ x) μ := hcont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hmean : (∫ x, f x ∂μ) = 0 := by
    simp only [f]
    rw [integral_sub hKi (hχi.const_mul c), integral_const_mul]
    simp only [c]
    field_simp
    ring
  obtain ⟨l, hl, hΔ⟩ := hsolve f hf hmean
  have hχ1' : ∀ᶠ x in 𝓝 x₀, χ x = 1 := by simpa [nhdsSet_singleton] using hχ1
  obtain ⟨U, hU1, hU, hx₀U⟩ := eventually_nhds_iff.mp hχ1'
  refine ⟨l, U, hl, hU, hx₀U, ?_⟩
  intro x hx X Y hX hY h1 h2 h3
  rw [hΔ x X Y hX hY h1 h2 h3, hKform X Y hX hY x, h1, h2, h3]
  simp only [f, hU1 x hx]
  ring

end Submission.Obl.SphereFlow__surface_rounding.Complex
