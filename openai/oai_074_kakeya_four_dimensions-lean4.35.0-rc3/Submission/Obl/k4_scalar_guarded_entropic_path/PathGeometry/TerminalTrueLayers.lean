import Submission.Obl.k4_scalar_guarded_entropic_path.PathGeometry.GridCuts
import Submission.Obl.k4_scalar_guarded_entropic_path.PathGeometry.FinerKnowledge
import Submission.Obl.k4_scalar_guarded_entropic_path.Interface

/-! Original TRUE prefix layers with terminal observation lists, preserving
all assignments and earlier selected witnesses of the common path. -/

set_option autoImplicit false

namespace Submission.Obl.k4_scalar_guarded_entropic_path.PathGeometry.RootTrueCharts

open MeasureTheory Filter
open scoped ENNReal Topology
open Submission.Obl.k4_scalar_linear_critical_extremizers.Split
open Submission.Obl.k4_scalar_true_terminal_lifting (ChartW chartData_mono)
open PathMeasures IntermediateLiftSupport TrueLiftChains

noncomputable section

variable {p q z : Code} {r h : ℝ}

/-- Package the actual original chart fields as a layer of the frozen
entropic-path interface. -/
def toLayer {p : Code} {B k : ℕ} {r b h ε : ℝ} {flag : Bool}
    (P : ChartW p B r b h ε flag k) : Layer (W p k) :=
  ⟨P.T, P.n, P.γ, P.j, P.A, P.C, P.u, P.v, P.J, P.P, P.Λ⟩

/-- Upgrade the same original true layer to terminal lists with a fixed
complexity, before selecting a common original sample or later mask. -/
theorem eventually_ambient_extension_terminal (chain : Chain p q)
    (a : TrueNormalization q z r r h) (hr : 0 ≤ r) (hrL : r ≤ L q)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in atTop,
      ∃ P : ChartW p (chain.chartBudget a.ambientExponent) (chain.depth + r) (L p)
          (chain.cost + h + ε) ε true (chain.sample (a.witness.sample k)),
        ∀ ρ : Measure (Fin (W z k) × PathMeasures.State), ρ ≪ worldMixture z k →
          ∀ᵐ u ∂ρ.map (extensionPullback chain a k), u ∈ chartRegion P := by
  have hhalf : 0 < ε / 2 := half_pos hε
  have hsample := chain.toRefinementChain.sample_strictMono.comp a.witness.sample_strictMono
  have hNlimit := chain.source_exact.1.2.1.comp hsample.tendsto_atTop
  have hfour : ∀ᶠ k in atTop,
      4 ≤ N p (chain.sample (a.witness.sample k)) ^ (ε / 2) :=
    ((tendsto_rpow_atTop hhalf).comp hNlimit).eventually_ge_atTop 4
  filter_upwards [eventually_ambient_extension chain a hr hrL (ε / 2) hhalf, hfour]
    with k hk h4
  obtain ⟨P₀, hcover⟩ := hk
  have hN2 : 2 ≤ N p (chain.sample (a.witness.sample k)) := chain.source_exact.1.1 _
  have hN1 : 1 ≤ N p (chain.sample (a.witness.sample k)) := by linarith
  have hNpos : 0 < N p (chain.sample (a.witness.sample k)) := by linarith
  have hdepth : chain.depth + r ≤ L p := by linarith [chain.remaining_length]
  have hbudget : 4 * N p (chain.sample (a.witness.sample k)) ^ (ε / 2) ≤
      N p (chain.sample (a.witness.sample k)) ^ ε := by
    calc
      _ ≤ N p (chain.sample (a.witness.sample k)) ^ (ε / 2) *
          N p (chain.sample (a.witness.sample k)) ^ (ε / 2) :=
        mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hNpos.le _)
      _ = _ := by rw [← Real.rpow_add hNpos]; congr 1; ring
  obtain ⟨Λ, hcd⟩ := PathNodes.chartData_finerKnowledge hN1 hdepth
    (show ε / 2 ≤ ε by linarith) hbudget P₀.hcd
  let P : ChartW p (chain.chartBudget a.ambientExponent) (chain.depth + r) (L p)
      (chain.cost + h + ε) ε true (chain.sample (a.witness.sample k)) :=
    ⟨P₀.T, P₀.n, P₀.γ, P₀.j, P₀.A, P₀.C, P₀.u, P₀.v, P₀.J, P₀.P, Λ,
      chartData_mono hcd hN1 le_rfl (by linarith) le_rfl⟩
  exact ⟨P, hcover⟩

end

end Submission.Obl.k4_scalar_guarded_entropic_path.PathGeometry.RootTrueCharts
