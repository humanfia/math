import Submission.Obl.Weinstein__perturbedRampUpperLimit.Exhaustion
import Submission.Obl.Weinstein__perturbedRampUpperLimit.GainLimit

/-! # From a normalized sequence and its physical limit to the uniform tolerance -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Submission.Lib.FloerContinuationData Submission.Lib.FramedFloerTransport
open MeasureTheory Set Filter
open scoped Manifold ContDiff Interval Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  (h : OneForm I (M := M)) (ρ : ℝ → ℝ) (K : ℝ)

/-- A single spatial unitary gauge for each trajectory fixes a common
connection bound on every compact interval while preserving the gain. -/
def Normalization : Prop :=
  ∀ v : ℕ → ℝ, (∀ n, v n ∈ approximateGains g h ρ K (Exhaustion.tolerance n)) →
    ∃ U : ℕ → Cylinder I M,
      (∀ n, (U n).Approximate g h ρ K (Exhaustion.tolerance n)) ∧
      (∀ n, (U n).gain g ρ = v n) ∧
      ∀ T ≥ (0:ℝ), ∃ L, ∀ n, (∫ t in -T..T, Lorenz.mass g (U n).B t) ≤ L

/-- Limit of the full fields in the approximate Lorenz gauge, including the
genuine gain obtained by changing the smooth limit back to temporal gauge. -/
def CompactLimit (p q : ℝ) : Prop :=
  ∀ (F : ℕ → ℝ × M → Variation) (hF : ∀ n, TimePath.Smooth I (F n)),
    (∀ n z, realPair (F n z).2.1 (F n z).2.1 ≤ K) →
    (∀ T ≥ (0:ℝ), ∃ L, ∀ n, (∫ t in -T..T, Extended.fieldMass g (F n) t) ≤ L) →
    (∀ T ≥ (0:ℝ), Tendsto (fun n => ∫ t in -T..T, Extended.fieldMass g (Extended.residual g h ρ (F n)) t)
      atTop (𝓝 0)) →
    ∃ (φ : ℕ → ℕ) (W : ℝ × M → Variation) (hW : TimePath.Smooth I W),
      TendstoUniformlyOn (fun n => Extended.path g (hF (φ n))) (Extended.path g hW) atTop (Icc (0:ℝ) 1) ∧
      Extended.gain g ρ W ∈ rampGains g h p q

/-- Contradict a violating sequence using the slab tests after gauge
normalization, with the original frozen gain at every index. -/
theorem upper_limit_of_compact {p q : ℝ} (hρ : UnitRamp p q ρ)
    (normalized : Normalization g h ρ K) (limit : CompactLimit g h ρ K p q) {η : ℝ} (hη : 0 < η) :
    ∃ δ > (0:ℝ), ∀ v ∈ approximateGains g h ρ K δ, ∃ w ∈ rampGains g h p q, v ≤ w + η := by
  classical
  by_contra fail
  have bad (n : ℕ) : ∃ v ∈ approximateGains g h ρ K (Exhaustion.tolerance n),
      ∀ w ∈ rampGains g h p q, ¬v ≤ w+η := by
    by_contra! good
    exact fail ⟨Exhaustion.tolerance n, Exhaustion.positive n,by simpa using good⟩
  choose v hv avoid using bad
  obtain ⟨U,hU,vals,bounds⟩ := normalized v hv
  obtain ⟨Q,mass,err⟩ := Exhaustion.gauges g U hU bounds
  let F (n : ℕ) := Extended.gauged g (Q n) (U n)
  have hF (n) : TimePath.Smooth I (F n) := Extended.smooth_gauged g _ _
  have hs (n z) : realPair (F n z).2.1 (F n z).2.1 ≤ K := by
    change realPair ((Q n).rotate (U n).Φ z) ((Q n).rotate (U n).Φ z) ≤ _
    rw [(Q n).rotate_length]
    exact (hU n).spinBound z
  obtain ⟨φ,W,hW,hc,mw⟩ := limit F hF hs mass err
  obtain ⟨n,hn⟩ := (Extended.gain_eventually g hρ.1 (fun n => hF (φ n)) hW hc hη).exists
  rw [show Extended.gain g ρ (F (φ n)) = _ from Extended.gain_gauged g ρ (Q (φ n)) (U (φ n)),
    vals] at hn
  exact avoid (φ n) _ mw hn

end Submission.Obl.Weinstein__perturbedRampUpperLimit
