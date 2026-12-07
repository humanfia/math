import Submission.Obl.SphereFlow__PoissonSurface__green_identity.Density

/-!
# The Laplacian as a divergence in a chart

For a chart `φ = extChartAt I x₀` with chart data `ρ, Q` (`ChartDatum`), and the frame
Laplacian `L` of a smooth `w`, on the chart target

  `ρ · (L ∘ φ⁻¹) = div (ρ Q Dw̃)`,   `w̃ = w ∘ φ⁻¹`

(`chart_divergence`), where `div` is computed in a basis `e` (`divE`).
-/

open Bundle Set Filter ContinuousLinearMap Module MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

namespace Submission.Obl.SphereFlow__PoissonSurface__green_identity

open Submission.Obl.constant_curvature_sphere.ChartConnection
open Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
  [T2Space M] [MeasurableSpace E] [BorelSpace E]

variable (I) in
/-- The chart description of the frozen statement at the chart `extChartAt I x₀`, without the
condition on the measure itself. -/
structure ChartDatum (g₀ : RiemannianMetric (TangentSpace I : M → Type _)) (x₀ : M)
    (ρ : E → ℝ) (Q : E → (E →L[ℝ] ℝ) →L[ℝ] E) : Prop where
  rho_smooth : ContDiffOn ℝ ∞ ρ (extChartAt I x₀).target
  rho_pos : ∀ y ∈ (extChartAt I x₀).target, 0 < ρ y
  vol : ∀ y ∈ (extChartAt I x₀).target, ∀ v w : E,
    gChart g₀ x₀ y v v = 1 → gChart g₀ x₀ y w w = 1 → gChart g₀ x₀ y v w = 0 →
    ENNReal.ofReal (ρ y) * (Measure.addHaar : Measure E) (parallelepiped ![v, w]) = 1
  Q_smooth : ContDiffOn ℝ ∞ Q (extChartAt I x₀).target
  Q_symm : ∀ y ∈ (extChartAt I x₀).target, ∀ ℓ ℓ' : E →L[ℝ] ℝ, ℓ' (Q y ℓ) = ℓ (Q y ℓ')
  Q_pair : QPair I g₀ x₀ Q

/-- The vector field `ρ Q Dw̃` on the chart target. -/
noncomputable def fluxField (x₀ : M) (ρ : E → ℝ) (Q : E → (E →L[ℝ] ℝ) →L[ℝ] E) (w : M → ℝ)
    (z : E) : E :=
  ρ z • Q z (fderiv ℝ (w ∘ (extChartAt I x₀).symm) z)

theorem contDiffOn_fluxField {x₀ : M} {ρ : E → ℝ} {Q : E → (E →L[ℝ] ℝ) →L[ℝ] E} {w : M → ℝ}
    (hρ : ContDiffOn ℝ ∞ ρ (extChartAt I x₀).target)
    (hQ : ContDiffOn ℝ ∞ Q (extChartAt I x₀).target) (hw : ContMDiff I 𝓘(ℝ) ∞ w) :
    ContDiffOn ℝ ∞ (fluxField (I := I) x₀ ρ Q w) (extChartAt I x₀).target := by
  have hwt := contDiffOn_comp_extChartAt_symm (I := I) x₀ hw
  have hT := isOpen_extChartAt_target (I := I) x₀
  have hDw : ContDiffOn ℝ ∞ (fderiv ℝ (w ∘ (extChartAt I x₀).symm)) (extChartAt I x₀).target :=
    hwt.fderiv_of_isOpen hT (by simp)
  exact hρ.smul (hQ.clm_apply hDw)

set_option synthInstance.maxHeartbeats 400000 in
theorem chart_divergence (hE : finrank ℝ E = 2)
    (g₀ : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] (htor : cov.torsion = 0)
    (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (Bundle.RiemannianBundle.mk g₀) cov)
    {x₀ : M} {ρ : E → ℝ} {Q : E → (E →L[ℝ] ℝ) →L[ℝ] E} (hD : ChartDatum I g₀ x₀ ρ Q)
    (e : Basis (Fin 2) ℝ E) {w L : M → ℝ} (hw : ContMDiff I 𝓘(ℝ) ∞ w)
    (hL : LapPred I g₀ cov w L) {y : E} (hy : y ∈ (extChartAt I x₀).target) :
    divE e (fluxField (I := I) x₀ ρ Q w) y = ρ y * L ((extChartAt I x₀).symm y) := by
  have hT := isOpen_extChartAt_target (I := I) x₀
  set G := gChart g₀ x₀ with hG_def
  set Γ := gammaInChart cov x₀ y with hΓ_def
  set wt := w ∘ (extChartAt I x₀).symm with hwt_def
  have hGs : ContDiffOn ℝ ∞ G (extChartAt I x₀).target := contDiffOn_gChart g₀ hg x₀
  have hwt : ContDiffOn ℝ ∞ wt (extChartAt I x₀).target :=
    contDiffOn_comp_extChartAt_symm (I := I) x₀ hw
  obtain ⟨v₁, v₂, hv⟩ := exists_isON_gChart hE g₀ x₀ hy
  -- derivatives at `y`
  have hρd : DifferentiableAt ℝ ρ y :=
    (hD.rho_smooth.contDiffAt (hT.mem_nhds hy)).differentiableAt (by simp)
  have hQd : DifferentiableAt ℝ Q y :=
    (hD.Q_smooth.contDiffAt (hT.mem_nhds hy)).differentiableAt (by simp)
  have hDw : DifferentiableAt ℝ (fderiv ℝ wt) y :=
    ((hwt.contDiffAt (hT.mem_nhds hy)).fderiv_right (m := ∞) (by simp)).differentiableAt
      (by simp)
  have hFd : ∀ k, fderiv ℝ (fluxField (I := I) x₀ ρ Q w) y k =
      fderiv ℝ ρ y k • Q y (fderiv ℝ wt y) +
        ρ y • (fderiv ℝ Q y k (fderiv ℝ wt y) + Q y (fderiv ℝ (fderiv ℝ wt) y k)) :=
    fun k => fderiv_flux_apply hρd hQd hDw k
  -- the hypotheses of the algebraic core
  have hQinv : ∀ z ∈ (extChartAt I x₀).target, ∀ m v, G z (Q z m) v = m v :=
    fun z hz m v => chart_Q_inv hE g₀ x₀ hD.Q_pair hz m v
  have hc := addHaar_parallelepiped_pos (E := E) e
  have hsq : ∀ z ∈ (extChartAt I x₀).target, ρ z ^ 2 *
      ((Measure.addHaar : Measure E) (parallelepiped e)).toReal ^ 2 = detB (G z) e :=
    fun z hz => chart_rho_sq hE g₀ x₀ hD.rho_pos hD.vol e hz
  have hcore := hv.div_core hE (gChart_symm g₀ x₀ y) Γ
    (fun a b => gammaInChart_symm cov htor x₀ hy a b) (fderiv ℝ G y)
    (fun k a b => gChart_compatible g₀ hg cov hmet x₀ hy k a b) (fderiv ℝ wt y)
    (Q y (fderiv ℝ wt y)) (fun x => hQinv y hy _ x) ((fderiv ℝ Q y).flip (fderiv ℝ wt y))
    (fun k x => by
      simpa using chart_Q_deriv hT hGs hD.Q_smooth hQinv hy (fderiv ℝ wt y) k x)
    (Q y) (fun m x => hQinv y hy m x) (ρ y) (fderiv ℝ ρ y)
    (fun k => chart_rho_deriv hE hT hGs hD.rho_smooth hD.rho_pos (gChart_symm g₀ x₀) e hc hsq hy
      hv k)
    (fderiv ℝ (fderiv ℝ wt) y)
  have hlap := laplacian_in_chart g₀ cov hw hL x₀ hy hv
  rw [hlap, ← hcore, divE, hv.trace_eq hE (gChart_symm g₀ x₀ y) e, hFd, hFd]
  simp only [ContinuousLinearMap.flip_apply, smul_add, add_assoc]

/-- The frame Laplacian is continuous on every chart. -/
theorem continuousOn_lap_chart (hE : finrank ℝ E = 2)
    (g₀ : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] (htor : cov.torsion = 0)
    (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (Bundle.RiemannianBundle.mk g₀) cov)
    {x₀ : M} {ρ : E → ℝ} {Q : E → (E →L[ℝ] ℝ) →L[ℝ] E} (hD : ChartDatum I g₀ x₀ ρ Q)
    (e : Basis (Fin 2) ℝ E) {w L : M → ℝ} (hw : ContMDiff I 𝓘(ℝ) ∞ w)
    (hL : LapPred I g₀ cov w L) :
    ContinuousOn (fun y => L ((extChartAt I x₀).symm y)) (extChartAt I x₀).target := by
  have hT := isOpen_extChartAt_target (I := I) x₀
  have hdiv : ContinuousOn (divE e (fluxField (I := I) x₀ ρ Q w)) (extChartAt I x₀).target := by
    have hF := (contDiffOn_fluxField (I := I) hD.rho_smooth hD.Q_smooth hw).continuousOn_fderiv_of_isOpen
      hT (by simp)
    unfold divE
    apply continuousOn_finset_sum
    intro k _
    exact (LinearMap.continuous_of_finiteDimensional (e.coord k)).comp_continuousOn
      (hF.clm_apply continuousOn_const)
  have hρ : ContinuousOn ρ (extChartAt I x₀).target := hD.rho_smooth.continuousOn
  apply ((hdiv.div hρ fun y hy => (hD.rho_pos y hy).ne')).congr
  intro y hy
  simp only [Pi.div_apply]
  rw [chart_divergence hE g₀ hg cov htor hmet hD e hw hL hy]
  field_simp [(hD.rho_pos y hy).ne']

end Submission.Obl.SphereFlow__PoissonSurface__green_identity
