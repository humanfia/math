import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.ChartRing
import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.IntegratingFactor

open Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime
open LocAlg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

/-- A scalar function of time, as an element of the smooth chart algebra. -/
noncomputable def chartTimeFunction (x : M) {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ioi 0)) :
    smoothAlg (chartDomain I x) := chartRho hf x

lemma chartTimeFunction_deriv (x : M) {f f' : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ioi 0))
    (hdf : ∀ t > 0, HasDerivAt f (f' t) t) (v : ℝ × E)
    (p : chartDomain I x) :
    (dDer (chartDomain_open x) v (chartTimeFunction x hf)).1 p = f' p.1.1*v.1 := by
  change dU (chartDomain I x) v (resU _ (fun q : ℝ × E => f q.1)) p = _
  rw [← resU_pd (chartDomain_open x) (Subset.refl _) v]
  change fderivWithin ℝ (fun q : ℝ × E => f q.1) (chartDomain I x) p v = _
  rw [fderivWithin_of_mem_nhds ((chartDomain_open x).mem_nhds p.2)]
  have hd := (hdf p.1.1 p.2.1).hasFDerivAt.comp p.1 hasFDerivAt_fst
  erw [hd.fderiv]
  change v.1 * f' p.1.1 = f' p.1.1*v.1
  exact mul_comm _ _

variable {g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)}
  {D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
  {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E} {ρ : ℝ → ℝ}
  {n : ℕ} (b : Module.Basis (Fin n) ℝ E) (hF : NormalizedFlow g D R ρ)
  (hρ : ContDiffOn ℝ ∞ ρ (Ioi 0))

/-- The geometric chart algebra has a normalizing factor centered at any point. -/
theorem chart_normalizing_factor (x : M) (p : chartDomain I x) :
    ∃ q r : smoothAlg (chartDomain I x), r*q = 1 ∧
      (∀ i, (normalizedChartData b hF hρ x).d i q = 0) ∧
      (normalizedChartData b hF hρ x).dt q =
        -2*(normalizedChartData b hF hρ x).ρ*q ∧ q.1 p = 1 := by
  obtain ⟨q,r,hq,hr,_,hq1,hqr,hqt⟩ := exists_normalizing_factor hρ p.2.1
  refine ⟨chartTimeFunction x hq, chartTimeFunction x hr, ?_, ?_, ?_, hq1⟩
  · apply Subtype.ext
    funext y
    exact hqr y.1.1
  · intro i
    apply Subtype.ext
    funext y
    change (dDer (chartDomain_open x) ((0 : ℝ),b i) (chartTimeFunction x hq)).1 y = 0
    rw [chartTimeFunction_deriv x hq hqt]
    exact mul_zero _
  · apply Subtype.ext
    funext y
    change (dDer (chartDomain_open x) ((1 : ℝ),(0 : E)) (chartTimeFunction x hq)).1 y =
      -2*ρ y.1.1*q y.1.1
    rw [chartTimeFunction_deriv x hq hqt]
    exact mul_one _

end Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds
