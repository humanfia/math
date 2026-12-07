import Submission.Obl.SphereFlow__ConformalDecay__curvature_lower_decay.Evolution
import Submission.Obl.SphereFlow__ConformalDecay__curvature_lower_decay.Mass
import Submission.Obl.SphereFlow__StationaryLimit__energy_dissipation.Measure
import Submission.Obl.SphereFlow__StationaryLimit__energy_dissipation.Symmetry
import Submission.Obl.SphereFlow__StationaryLimit__energy_dissipation.ChartPDE

/-!
# Area preservation and the curvature mean for the conformal flow

The Poisson normalization implies that the initial average curvature is `k`.
Integrating the scalar flow yields the area ODE, so the conformal area is constant
and the time derivative of the conformal factor has weighted mean zero.
-/

open Set Filter Topology Bundle MeasureTheory
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__ConformalDecay__curvature_lower_decay

open Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
  [T2Space M] [CompactSpace M]

/-- The integration-by-parts property needed for normalization, expressed using
 the same orthonormal-frame Hessian as the frozen flow equation. -/
def LaplacianMeasure [MeasurableSpace M]
    (g₀ : RiemannianMetric (TangentSpace I : M → Type _))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (μ : Measure M) : Prop :=
  ∀ f R : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → Continuous R →
    (∀ X Y : Π x : M, TangentSpace I x, ContMDiff I I.tangent ∞ (T% X) →
      ContMDiff I I.tangent ∞ (T% Y) → ∀ x,
      g₀.inner x (X x) (X x) = 1 → g₀.inner x (Y x) (Y x) = 1 →
      g₀.inner x (X x) (Y x) = 0 → hessTr cov X Y f x = R x) →
    ∫ x, R x ∂μ = 0

/-- The accepted Riemannian measure and Green identity give a measure which
annihilates every smooth Laplacian. -/
theorem exists_laplacian_measure [MeasurableSpace M] [BorelSpace M]
    (g₀ : RiemannianMetric (TangentSpace I : M → Type _)) (hdim : Module.finrank ℝ E = 2)
    (hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (htor : cov.torsion = 0)
    (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (RiemannianBundle.mk g₀) cov) :
    ∃ μ : Measure M, IsFiniteMeasure μ ∧
      (∀ U : Set M, IsOpen U → U.Nonempty → 0 < μ U) ∧ LaplacianMeasure g₀ cov μ := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g₀⟩
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨g₀.inner, hg, fun _ _ _ => rfl⟩
  have hLC : cov.IsLeviCivitaConnection := Submission.Seed.SphereBridge.isLeviCivitaConnection cov htor hmet
  let b : Module.Basis (Fin 2) ℝ E := Module.finBasisOfFinrankEq ℝ E hdim
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let μE : Measure E := Measure.addHaar
  open Submission.Obl.SphereFlow__StationaryLimit__energy_dissipation in
  obtain ⟨μ, hfin, hpos, hcons⟩ := exists_riemannian_measure (I := I) (M := M) μE b
  have := hfin
  refine ⟨μ, hfin, hpos, ?_⟩
  intro f R hf hR hframe
  open Submission.Obl.SphereFlow__StationaryLimit__energy_dissipation in
  obtain ⟨n, x, ρ, hρ, hρs, hρ1, -⟩ := exists_chart_partition (I := I) (M := M)
  open Submission.Obl.SphereFlow__StationaryLimit__energy_dissipation in
  have hchart : ∀ i, ∀ z ∈ (extChartAt I (x i)).target,
      lapC b (Gc I (x i)) (f ∘ (extChartAt I (x i)).symm) z = R ((extChartAt I (x i)).symm z) := by
    intro i z hz
    have hy := (extChartAt I (x i)).map_target hz
    obtain ⟨X, Y, hX, hY, hXX, hYY, hXY, hlap⟩ := lap_chart hLC b hy
    have heq := (hlap f hf).symm.trans (hframe X Y hX hY _ hXX hYY hXY)
    simpa only [(extChartAt I (x i)).right_inv hz] using heq
  open Submission.Obl.SphereFlow__StationaryLimit__energy_dissipation in
  have h := integral_mul_lap_eq μE b μ hcons x ρ hρ hρs hρ1
    (a := fun _ => 1) contMDiff_const hf hR hchart
  simpa [Submission.Obl.SphereFlow__StationaryLimit__energy_dissipation.gpair, mvfderiv_const] using h

omit [CompleteSpace E] [T2Space M] [CompactSpace M] in
/-- Linearity of the frame Laplacian. -/
lemma hessTr_sub (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {X Y : Π x : M, TangentSpace I x} (hX : ContMDiff I I.tangent ∞ (T% X))
    (hY : ContMDiff I I.tangent ∞ (T% Y)) {f g : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g) (x : M) :
    hessTr cov X Y (fun y => f y - g y) x = hessTr cov X Y f x - hessTr cov X Y g x := by
  have h1 := hess_const_mul_sub x hX (cov X x (X x)) hf hg 1
  have h2 := hess_const_mul_sub x hY (cov Y x (Y x)) hf hg 1
  simp only [one_mul] at h1 h2
  dsimp [hessTr]
  rw [h1, h2]
  ring

/-- Conservation of conformal area and weighted mean zero of `Dw`. -/
theorem area_and_mean_zero [MeasurableSpace M] [BorelSpace M]
    (g₀ : RiemannianMetric (TangentSpace I : M → Type _)) (hdim : Module.finrank ℝ E = 2)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (μ : Measure M) [IsFiniteMeasure μ] (hμ : LaplacianMeasure g₀ cov μ)
    (v : M → ℝ) (k : ℝ) (hv : ContMDiff I 𝓘(ℝ, ℝ) ∞ v)
    (hnorm : ∀ X Y : Π x : M, TangentSpace I x, ContMDiff I I.tangent ∞ (T% X) →
      ContMDiff I I.tangent ∞ (T% Y) → ∀ x,
      g₀.inner x (X x) (X x) = 1 → g₀.inner x (Y x) (Y x) = 1 →
      g₀.inner x (X x) (Y x) = 0 → hessTr cov X Y v x =
        g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x) - k)
    {w : ℝ → M → ℝ} {T : ℝ} (hT : 0 < T)
    (hw : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => w p.1 p.2)
      {p | p.1 ∈ Ico 0 T}) (hw0 : ∀ x, w 0 x = 0)
    (hRF : ∀ t ∈ Ioo 0 T, ∀ X Y : Π x : M, TangentSpace I x,
      ContMDiff I I.tangent ∞ (T% X) → ContMDiff I I.tangent ∞ (T% Y) → ∀ x,
      g₀.inner x (X x) (X x) = 1 → g₀.inner x (Y x) (Y x) = 1 → g₀.inner x (X x) (Y x) = 0 →
      HasDerivAt (fun s => w s x) (k + Real.exp (-2 * w t x) * (hessTr cov X Y (w t) x -
        g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x))) t) :
    (∀ t ∈ Ico 0 T, ∫ x, Real.exp (2 * w t x) ∂μ = μ.real univ) ∧
      ∀ t ∈ Ioo 0 T, ∫ x, Dw w t x * Real.exp (2 * w t x) ∂μ = 0 := by
  have hwo := hw.mono (show {p : ℝ × M | p.1 ∈ Ioo 0 T} ⊆ {p | p.1 ∈ Ico 0 T} from
    fun p hp => Ioo_subset_Ico_self hp)
  have hDc := continuousOn_Dw hw
  have hwc : ContinuousOn (fun p : ℝ × M => w p.1 p.2) (Ico 0 T ×ˢ univ) :=
    hw.continuousOn.mono (fun p hp => hp.1)
  have hρc : ContinuousOn (fun p : ℝ × M => Real.exp (2 * w p.1 p.2)) (Ico 0 T ×ˢ univ) :=
    (continuousOn_const.mul hwc).rexp
  have hd : ∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun s => w s x) (Dw w t x) t := by
    intro t ht x
    obtain ⟨X, Y, hX, hY, hXX, hYY, hXY⟩ := exists_orthonormal_pair g₀ hdim.ge x
    have h := hRF t ht X Y hX hY x hXX hYY hXY
    rw [Dw_eq_deriv ht.1, h.deriv]
    exact h
  apply mass_preserved μ (k := k) hT hρc hDc
  · intro t ht x
    convert ((hd t ht x).const_mul 2).exp using 1; ring
  · simp [hw0]
  · intro t ht
    have hwt : ContMDiff I 𝓘(ℝ, ℝ) ∞ (w t) := contMDiff_slice isOpen_Ioo hwo ht
    have hdt : ContMDiff I 𝓘(ℝ, ℝ) ∞ (Dw w t) := contMDiff_Dw hwo ht
    have hρt : Continuous (fun x => Real.exp (2 * w t x)) :=
      (continuous_const.mul hwt.continuous).rexp
    have hR : Continuous (fun x => (Dw w t x - k) * Real.exp (2 * w t x) + k) :=
      ((hdt.continuous.sub continuous_const).mul hρt).add continuous_const
    have heq := hμ (fun x => w t x - v x)
      (fun x => (Dw w t x - k) * Real.exp (2 * w t x) + k) (hwt.sub hv) hR
      (by
        intro X Y hX hY x hXX hYY hXY
        rw [hessTr_sub cov hX hY hwt hv, hnorm X Y hX hY x hXX hYY hXY]
        have h := (hd t ht x).unique (hRF t ht X Y hX hY x hXX hYY hXY)
        have hexp : Real.exp (-2 * w t x) * Real.exp (2 * w t x) = 1 := by
          rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
        rw [h]
        linear_combination -(hessTr cov X Y (w t) x -
          g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x)) * hexp)
    have hi : Integrable (fun x => (Dw w t x - k) * Real.exp (2 * w t x)) μ :=
      ((hdt.continuous.sub continuous_const).mul hρt).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_add hi (integrable_const k), integral_const] at heq
    simpa only [smul_eq_mul, mul_comm] using (eq_neg_of_add_eq_zero_left heq)

end Submission.Obl.SphereFlow__ConformalDecay__curvature_lower_decay
