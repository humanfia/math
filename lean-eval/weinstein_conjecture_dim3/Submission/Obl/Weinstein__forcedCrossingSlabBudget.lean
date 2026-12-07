import Submission.Lib.ContactMonopole
import Submission.Lib.CoulombTrialData
import Submission.Lib.FiniteMorseApproximation
import Submission.Lib.FloerContinuationData
import Submission.Lib.FramedMonopole
import Submission.Obl.Weinstein__forcedCrossingSlabBudget.ForcedSlabMeasurement

/-- A uniform physical budget and shrinking magnetic error realize each bounded crossing on its expanding slab. -/
theorem Submission.Weinstein.forcedCrossingSlabBudget :
    ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (H : Type*) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ENat) : WithTop ENat) M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] (a : @LeanEval.Geometry.WeinsteinConjecture3DProblem.OneForm E H M _ _ _ _ _ I _) (da : @LeanEval.Geometry.WeinsteinConjecture3DProblem.TwoForm E H M _ _ _ _ _ I _) (c : Submission.Lib.ContactMonopole.BoxCover I M) (g : Submission.Lib.FramedMonopole.Background a c), LeanEval.Geometry.WeinsteinConjecture3DProblem.IsContactForm3 I a da → ∀ (h : @LeanEval.Geometry.WeinsteinConjecture3DProblem.OneForm E H M _ _ _ _ _ I _) (p q : ℝ) (ρ : ℝ → ℝ) (D : ℝ), Submission.Lib.FloerContinuationData.UnitRamp p q ρ → 0 ≤ D → ∃ (K : ℝ) (η : ℕ → ℝ), 0 ≤ K ∧ (∀ n : ℕ, 0 < η n) ∧ ∀ (n : ℕ) (δ l v : ℝ), 0 < δ → δ ≤ η n → |l| ≤ D → |v| ≤ D → Submission.Lib.CoulombTrialData.ForcedCrossing g h ρ δ l v → ∃ b ∈ Submission.Lib.FiniteMorseApproximation.slabGains g h ρ K n, v ≤ l + b := by
  intro E _ _ _ H _ I M _ _ _ _ _ _ _ _ _ _ a da c g _ h p q ρ D ramp _ 
  obtain ⟨K,hK,limit⟩ := Submission.Obl.Weinstein__forcedCrossingSlabBudget.forced_crossing_gain g h p q (2*D)
  choose η pos small measure using Submission.Obl.Weinstein__forcedCrossingSlabBudget.approx_gains_subset_slab g
  refine ⟨K,η,hK,pos,?_⟩
  intro n δ l v hδ tol hl hv cross
  have wide : Submission.Lib.CoulombTrialData.ForcedCrossing g h ρ (η n) l v := by
    obtain ⟨B,Φ,A,hB,hΦ,mag,spin,low,high,rate⟩ := cross
    exact ⟨B,Φ,A,hB,hΦ,fun t x j => (mag t x j).trans tol,spin,low,high,rate⟩
  have drop : l-v ≤ 2*D := by linarith only [(abs_le.mp hl).2,(abs_le.mp hv).1]
  obtain ⟨b,hb,le⟩ := limit ρ ramp l v (η n) (pos n).le (small n) drop wide
  exact ⟨b,measure n h ρ K hb,le⟩
