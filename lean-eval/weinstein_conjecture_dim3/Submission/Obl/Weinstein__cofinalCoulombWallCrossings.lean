import Mathlib
import ChallengeDeps
import Submission.Lib.ContactMonopole
import Submission.Lib.CoulombGalerkin
import Submission.Lib.CoulombTrialData
import Submission.Lib.FiniteMorseApproximation
import Submission.Lib.FramedMonopole
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.SampleTraceLimit
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.WallCrossingForces
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CrossingCutoff
set_option linter.unusedVariables false

/-!
# `Submission.Weinstein.cofinalCoulombWallCrossings`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/Weinstein__cofinalCoulombWallCrossings/`
belong to this obligation.
-/

open Submission.Obl.Weinstein__markedCoulombGalerkinWindows
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
open Submission.Obl.Weinstein__cofinalCoulombWallCrossings
open CoulombMetric CappedProfile Filter
open Submission.Lib.CoulombTrialData
open scoped Topology Gradient
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

set_option maxHeartbeats 1400000 in
theorem Submission.Weinstein.cofinalCoulombWallCrossings : ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (H : Type*) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ENat) : WithTop ENat) M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] (a : @LeanEval.Geometry.WeinsteinConjecture3DProblem.OneForm E H M _ _ _ _ _ I _) (da : @LeanEval.Geometry.WeinsteinConjecture3DProblem.TwoForm E H M _ _ _ _ _ I _) (c : Submission.Lib.ContactMonopole.BoxCover I M) (g : Submission.Lib.FramedMonopole.Background a c), LeanEval.Geometry.WeinsteinConjecture3DProblem.IsContactForm3 I a da → ∃ ε : ℝ, 0 < ε ∧ ∀ h : @LeanEval.Geometry.WeinsteinConjecture3DProblem.OneForm E H M _ _ _ _ _ I _, Submission.Lib.FramedMonopole.Frame.Small g.frame h ε → ∀ F : Finset ℚ, (∀ q ∈ F, 1 < (q : ℝ)) → ∀ J L δ : ℝ, 0 ≤ J → 0 < L → 0 < δ → δ ≤ 1 → ∃ τ : ℝ, 0 < τ ∧ ∀ η A U : ℝ, 0 < η → η ≤ τ → 5 ≤ A → 0 < U → ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∀ K : Submission.Lib.CoulombGalerkin.Wall A U κ, ∀ D B : ℝ, 0 ≤ D → 0 ≤ B → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∃ b : ℝ, 0 < b ∧ ∀ P : Submission.Lib.CoulombGalerkin.Model g h F L η K D B n, Submission.Lib.CoulombGalerkin.Model.Small g P b → ∀ (t : unitInterval) (p q : ↥F) (l v : ℝ) (y : P.family.Space), |l| ≤ J → |v| ≤ J → P.family.Crosses L t p q l v y → Submission.Lib.CoulombTrialData.ForcedCrossing g h (Submission.Lib.CoulombGalerkin.ramp (p.val : ℝ) (q.val : ℝ)) δ (l+δ) (v-δ) := by
  intro E _ _ _ H _ I M _ _ _ _ _ _ _ _ _ _ a da c g _
  refine ⟨1,zero_lt_one,?_⟩
  intro h _ F hF J L δ _ hL hδ _
  obtain ⟨τ,hτ,mag⟩ := wall_magnetic_scale g hδ
  refine ⟨τ,hτ,?_⟩
  intro η A U hη ητ hA _
  refine ⟨τ,hτ,?_⟩
  intro κ _ hκ K D B _ hB
  let p := modelTransition K
  have cap : SampleMagneticBound g p η δ :=
    fun n d μ s hμ hs => mag p hκ n d μ s (hμ.trans ητ) hs
  let r := fun q : ↥F => (q.val : ℝ)
  have hr (q : ↥F) : 1 ≤ r q := (hF q.val q.property).le
  let ε := fun n : ℕ => 1 / ((n : ℝ)+1)
  have εpos (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have εle (n : ℕ) : ε n ≤ 1 := by
    change 1 / ((n : ℝ)+1) ≤ 1
    apply (div_le_iff₀ (by positivity)).mpr
    simp
  have vanish : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose tol tolpos ctrl using fun n => native_morse_tolerance g n B (ε n) (εpos n) (εle n)
  let b := fun n => min (tol n) (ε n)
  have bpos (n : ℕ) : 0 < b n := lt_min (tolpos n) (εpos n)
  have shrink : Tendsto b atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds vanish (fun n => (bpos n).le) (fun n => min_le_right ..)
  let ramp := fun i j : ↥F => blend (r i) (r j)
  let cross := fun n i j l v => Nonempty (SampleTrace g h p η B (b n) n (ramp i j) l v)
  have cofinal := forced_cutoff g h ramp J hδ cross (by
    intro i j cut hc lo hi l v samples hl hv
    let tr := fun n => (samples n).2.2.some
    apply forced_of_sample_traces g h p (by linarith : 0 ≤ A) hB cap tr hc (shrink.comp hc) hl hv
      (vanish.comp hc) (fun n => εle (cut n))
    intro n
    apply ctrl (cut n) _ ((HarmonicWall.smooth_gradient (tr n).m_smooth).differentiable (by simp))
    intro d hd
    obtain ⟨grad,hess⟩ := (tr n).small d hd
    exact ⟨grad.trans (min_le_left ..),hess.trans (min_le_left ..)⟩)
  obtain ⟨n₀,hcut⟩ := eventually_atTop.mp cofinal
  refine ⟨n₀,fun n hn => ⟨b n,bpos n,?_⟩⟩
  intro P sm t i j l v y hl hv crosses
  exact hcut n hn i j l v hl hv
    (trace_of_presented_crossing P hr hL.le hη.le sm t i j l v y crosses)
