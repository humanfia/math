import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__PoissonSurface__classical_solution.Patching
import Submission.Obl.SphereFlow__PoissonSurface__classical_solution.Laplacian
set_option linter.unusedVariables false

/-!
# `Submission.SphereFlow.PoissonSurface.classical_solution`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.SphereFlow__PoissonSurface__classical_solution`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/SphereFlow__PoissonSurface__classical_solution/`
belong to this obligation.
-/

theorem Submission.SphereFlow.PoissonSurface.classical_solution : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [ModelWithCorners.Boundaryless I] [T2Space M] [CompactSpace M] [ConnectedSpace M] (g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _)), Module.finrank ℝ E = 2 → ContMDiff I (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)) → ∀ (cov : CovariantDerivative I E (TangentSpace I : M → Type _)), CovariantDerivative.ContMDiffCovariantDerivative cov ((⊤ : ℕ∞) : WithTop ℕ∞) → cov.torsion = 0 → @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk g₀) cov → ∀ [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E] [BorelSpace E], (fun (Sm : (M → ℝ) → Prop) (Pair : (M → ℝ) → (M → ℝ) → (M → ℝ) → Prop) (Lap : (M → ℝ) → (M → ℝ) → Prop) (ν : MeasureTheory.Measure E) => ∀ μ : MeasureTheory.Measure M, MeasureTheory.IsFiniteMeasure μ → (∀ x₀ : M, (fun φ : PartialEquiv M E => ∃ (ρ : E → ℝ) (Q : E → (E →L[ℝ] ℝ) →L[ℝ] E), ContDiffOn ℝ (⊤ : ℕ∞) ρ φ.target ∧ (∀ y ∈ φ.target, 0 < ρ y) ∧ MeasureTheory.Measure.map φ (μ.restrict φ.source) = (ν.restrict φ.target).withDensity (fun y => ENNReal.ofReal (ρ y)) ∧ ContDiffOn ℝ (⊤ : ℕ∞) Q φ.target ∧ (∀ y ∈ φ.target, ∀ ℓ ℓ' : E →L[ℝ] ℝ, ℓ' (Q y ℓ) = ℓ (Q y ℓ')) ∧ (∀ y ∈ φ.target, ∀ ℓ : E →L[ℝ] ℝ, ℓ ≠ 0 → 0 < ℓ (Q y ℓ)) ∧ ∀ a b P : M → ℝ, Sm a → Sm b → Pair a b P → ∀ x ∈ φ.source, P x = fderiv ℝ (fun y => b (φ.symm y)) (φ x) (Q (φ x) (fderiv ℝ (fun y => a (φ.symm y)) (φ x)))) (extChartAt I x₀)) → (∀ u w L P : M → ℝ, Sm u → Sm w → Lap w L → Pair u w P → ∫ x, u x * L x ∂μ = -∫ x, P x ∂μ) → ∀ f u : M → ℝ, Sm f → (∀ h L : M → ℝ, Sm h → Lap h L → ∫ x, u x * L x ∂μ = ∫ x, f x * h x ∂μ) → (∀ x₀ : M, (fun φ : PartialEquiv M E => ∃ w : E → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) w φ.target ∧ ∀ᵐ y ∂ν.restrict φ.target, u (φ.symm y) = w y) (extChartAt I x₀)) → ∃ w : M → ℝ, Sm w ∧ Lap w f) (fun u => ContMDiff I (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞) u) (fun u w P => ∀ (x : M) (e₁ e₂ : TangentSpace I x), g₀.inner x e₁ e₁ = (1 : ℝ) → g₀.inner x e₂ e₂ = (1 : ℝ) → g₀.inner x e₁ e₂ = (0 : ℝ) → P x = mvfderiv I u x e₁ * mvfderiv I w x e₁ + mvfderiv I u x e₂ * mvfderiv I w x e₂) (fun w L => ∀ (X Y : (x : M) → TangentSpace I x), ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ∀ (x : M), g₀.inner x (X x) (X x) = (1 : ℝ) → g₀.inner x (Y x) (Y x) = (1 : ℝ) → g₀.inner x (X x) (Y x) = (0 : ℝ) → ((mvfderiv I (fun y : M => mvfderiv I w y (X y)) x (X x) - mvfderiv I w x (cov X x (X x))) + (mvfderiv I (fun y : M => mvfderiv I w y (Y y)) x (Y x) - mvfderiv I w x (cov Y x (Y x)))) = L x) MeasureTheory.Measure.addHaar := by
  open MeasureTheory Submission.Obl.SphereFlow__PoissonSurface__classical_solution in
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ _ g₀ hdim hg cov hcov htor hmet _ _ _ _ μ hμ hV hGreen f u hf
    hweak hloc
  obtain ⟨GD⟩ := Submission.Obl.SphereFlow__SurfaceParabolic__short_time.geomData_exists hdim g₀ hg
    cov hcov htor hmet
  -- the chart densities of `μ`; `μ` charges open sets
  have hD : ∀ x₀ : M, ChartDensity I μ (Measure.addHaar : Measure E) x₀ := by
    intro x₀
    obtain ⟨ρ, Q, hρs, hρp, hmap, -⟩ := hV x₀
    exact ⟨ρ, hρs.continuousOn, hρp, hmap⟩
  haveI : μ.IsOpenPosMeasure := isOpenPosMeasure_of_chartDensity hD
  -- the smooth function `W` patched from the local representatives
  obtain ⟨W, hWs, hWu⟩ := exists_smooth_ae_eq hD hloc
  -- every smooth function has a smooth Laplacian, computed by every orthonormal frame
  have hLap : ∀ h : M → ℝ, ContMDiff I (modelWithCornersSelf ℝ ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) h →
      ∀ (X Y : (x : M) → TangentSpace I x),
        ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) →
        ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) →
        ∀ x : M, g₀.inner x (X x) (X x) = 1 → g₀.inner x (Y x) (Y x) = 1 →
          g₀.inner x (X x) (Y x) = 0 → hessTrace cov h X Y x = lap GD h x :=
    fun h hh X Y hX hY x h1 h2 h3 => lap_spec GD hh hX hY h1 h2 h3
  -- `D = ΔW - f`
  set LW : M → ℝ := lap GD W with hLW
  have hLWs : ContMDiff I (modelWithCornersSelf ℝ ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) LW := lap_contMDiff GD hWs
  set D : M → ℝ := fun x => LW x - f x with hDdef
  have hDs : ContMDiff I (modelWithCornersSelf ℝ ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) D := hLWs.sub hf
  -- the weak equation tested against `D`
  have e1 : ∫ x, u x * lap GD D x ∂μ = ∫ x, f x * D x ∂μ := hweak D (lap GD D) hDs (hLap D hDs)
  have e2 : ∫ x, u x * lap GD D x ∂μ = ∫ x, W x * lap GD D x ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hWu] with x hx
    rw [hx]
  -- Green's identity twice
  have e3 : ∫ x, W x * lap GD D x ∂μ = -∫ x, pair hdim g₀ W D x ∂μ :=
    hGreen W D (lap GD D) (pair hdim g₀ W D) hWs hDs (hLap D hDs)
      (fun x e₁ e₂ h1 h2 h3 => pair_spec hdim g₀ W D x h1 h2 h3)
  have e4 : ∫ x, D x * LW x ∂μ = -∫ x, pair hdim g₀ W D x ∂μ :=
    hGreen D W LW (pair hdim g₀ W D) hDs hWs (hLap W hWs)
      (fun x e₁ e₂ h1 h2 h3 => by rw [pair_spec hdim g₀ W D x h1 h2 h3]; ring)
  have e5 : ∫ x, D x * LW x ∂μ = ∫ x, f x * D x ∂μ := by rw [e4, ← e3, ← e2, e1]
  -- hence `∫ D² = 0`
  have hint : ∀ g : M → ℝ, Continuous g → Integrable g μ := fun g hg =>
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  have hDc : Continuous D := hDs.continuous
  have e6 : ∫ x, D x * D x ∂μ = 0 := by
    have hfun : (fun x => D x * D x) = fun x => D x * LW x - f x * D x := by
      funext x
      simp only [hDdef]
      ring
    rw [hfun, integral_sub (hint (fun x => D x * LW x) (hDc.mul hLWs.continuous))
      (hint (fun x => f x * D x) (hf.continuous.mul hDc)), e5, sub_self]
  have e7 : (fun x => D x * D x) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => mul_self_nonneg (D x)) (hint _ (hDc.mul hDc))).mp e6
  have e8 : D =ᵐ[μ] (fun _ => (0 : ℝ)) := e7.mono fun x hx => mul_self_eq_zero.mp hx
  have e9 : D = fun _ => (0 : ℝ) := (Continuous.ae_eq_iff_eq μ hDc continuous_const).mp e8
  refine ⟨W, hWs, ?_⟩
  intro X Y hX hY x h1 h2 h3
  have hx := congrFun e9 x
  simp only [hDdef] at hx
  have hs := lap_spec GD hWs hX hY h1 h2 h3
  unfold hessTrace at hs
  rw [hs]
  linarith
