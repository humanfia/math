-- Adapted from this LOT tree, o060/x0158 at a6d1c42, SlabConclusion.lean.
import Submission.Obl.Weinstein__expandingSlabGainApproximation.SlabLorenz
import Submission.Obl.Weinstein__expandingSlabGainApproximation.SlabStrong

/-! # Entire approximate gains above the measurements on expanding finite slabs -/

noncomputable section
namespace Submission.Obl.Weinstein__expandingSlabGainApproximation.SlabApproximation

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.FloerContinuationData Submission.Lib.FiniteMorseApproximation
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__perturbedRampUpperLimit
open VariationHilbert ReferenceFlow MeasureTheory Set Filter
open scoped Manifold ContDiff Interval Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [I.Boundaryless]
  [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

local instance : IsFiniteMeasure g.vol := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g

set_option maxHeartbeats 500000 in
theorem upper (h : OneForm I (M := M)) {p q : ℝ} {ρ : ℝ → ℝ} (hρ : UnitRamp p q ρ)
    {K γ τ : ℝ} (hK : 0 ≤ K) (hγ : 0 < γ) (hτ : 0 < τ) :
    ∀ᶠ n : ℕ in atTop, ∀ b ∈ slabGains g h ρ K n, ∃ w ∈ approximateGains g h ρ K γ, b ≤ w+τ := by
  classical
  by_contra fail
  have bad (n : ℕ) : ∃ k ≥ n+2, ∃ b ∈ slabGains g h ρ K k, ∀ w ∈ approximateGains g h ρ K γ, ¬b ≤ w+τ := by
    by_contra! early
    apply fail
    filter_upwards [eventually_ge_atTop (n+2)] with k hk
    exact early k hk
  choose k hk b hb avoid using bad
  have grow : Tendsto k atTop atTop := tendsto_atTop_mono (fun n => (Nat.le_add_right n 2).trans (hk n)) tendsto_id
  let ε (n : ℕ) := accuracy (k n)
  have lim : Tendsto ε atTop (𝓝 0) := Exhaustion.tolerance_tendsto.comp grow
  let S (n : ℕ) := (n:ℝ)+1
  have hS (n : ℕ) : 1 ≤ S n := le_add_of_nonneg_left (Nat.cast_nonneg n)
  obtain ⟨C,_,norm⟩ := normalized g h hρ.1.continuous hK
  have pick (n : ℕ) : ∃ u : Cylinder I M, (∀ z, realPair (u.Φ z) (u.Φ z) ≤ K) ∧
      Observed g h ρ u K (ε n) (S n) ∧ u.gain g ρ = b n ∧ ∀ t, |t| ≤ S n →
      ‖PhysicalGain.row g u.smoothB.continuous t‖ ≤ C+Real.sqrt ((|t|+1)*K) := by
    obtain ⟨v,obs,val⟩ := witnesses g h ρ (hb n)
    have large : S n + 2 ≤ (k n:ℝ)+1 := by
      have hnr : (n:ℝ)+2 ≤ (k n:ℝ) := by exact_mod_cast hk n
      dsimp [S]
      linarith
    obtain ⟨w,cap,small,ev⟩ := extend g hρ.1.continuous obs (zero_le_one.trans (hS n)) large
    obtain ⟨u,full,obs',eu,bd⟩ := norm w (hS n) (Exhaustion.tolerance_le (k n)) cap small
    exact ⟨u,full,obs',eu.trans (ev.trans val),fun t ht => bd t (abs_le.mp ht)⟩
  choose U cap obs value bd using pick
  obtain ⟨Q,mass,small⟩ := gauges g h hρ.1.continuous hK U ε lim cap obs bd
  let F (n : ℕ) := Extended.gauged g (Q n) (U n)
  have hF n : TimePath.Smooth I (F n) := Extended.smooth_gauged g _ _
  have spin (n : ℕ) (z : ℝ × M) : realPair (F n z).2.1 (F n z).2.1 ≤ K :=
    ((Q n).rotate_length (U n).Φ z).le.trans (cap n z)
  obtain ⟨n,w,mem,le⟩ := compact_gain g h hρ hγ.le hτ F hF spin mass small (fun T hT => by
    filter_upwards [eventually_covered T] with n hn
    simpa only [F,KineticTests.gauged_kinetic] using! ((obs n).restrict g hρ.1.continuous hT hn).kinetic)
  apply avoid n w mem
  rwa [show Extended.gain g ρ (F n) = _ from Extended.gain_gauged g ρ (Q n) (U n),value] at le

end Submission.Obl.Weinstein__expandingSlabGainApproximation.SlabApproximation
