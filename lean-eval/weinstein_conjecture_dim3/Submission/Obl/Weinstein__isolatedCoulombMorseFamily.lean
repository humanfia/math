import Mathlib
import ChallengeDeps
import Submission.Lib.ContactMonopole
import Submission.Lib.FiniteMorseApproximation
import Submission.Lib.FloerContinuationData
import Submission.Lib.FramedFloerTransport
import Submission.Lib.FramedMonopole
import Submission.Obl.Weinstein__isolatedCoulombTrialBlocks
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison
import Submission.Obl.Weinstein__forcedCrossingSlabBudget
import Submission.Obl.Weinstein__unitCouplingGradingWindowBound.Spinor
import Submission.Obl.Weinstein__isolatedCoulombMorseFamily.ReadBlock

set_option linter.unusedVariables false

/-! An isolated Coulomb family with spatial and slab measurements on its own block. -/

open Submission.Lib.FramedMonopole
open Submission.Obl.Weinstein__isolatedCoulombMorseFamily

theorem Submission.Weinstein.isolatedCoulombMorseFamily : ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (H : Type*) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ENat) : WithTop ENat) M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] (a : @LeanEval.Geometry.WeinsteinConjecture3DProblem.OneForm E H M _ _ _ _ _ I _) (da : @LeanEval.Geometry.WeinsteinConjecture3DProblem.TwoForm E H M _ _ _ _ _ I _) (c : Submission.Lib.ContactMonopole.BoxCover I M) (g : Submission.Lib.FramedMonopole.Background a c), LeanEval.Geometry.WeinsteinConjecture3DProblem.IsContactForm3 I a da → ∃ ε : ℝ, 0 < ε ∧ ∀ h : @LeanEval.Geometry.WeinsteinConjecture3DProblem.OneForm E H M _ _ _ _ _ I _, Submission.Lib.FramedMonopole.Frame.Small g.frame h ε → ∀ e : ℤ, (e = 1 ∨ e = -1) → (∀ A : ℤ, ∃ R : ℝ, 1 ≤ R ∧ ∀ r : ℝ, R < r → Submission.Lib.FramedFloerTransport.ReducibleMargin g h r e A) → ∃ m : ℕ, ∀ i : ℤ, (∀ u : Submission.Lib.FramedMonopole.Configuration I M, Submission.Lib.FramedMonopole.Solves g 0 1 u → ∀ j : ℤ, Submission.Lib.FramedMonopole.HasGrading g 1 u j → |j| + (Submission.Lib.FramedMonopole.windowRank g 1 u 1 1 : ℤ) + (m : ℤ) < e * (Submission.Lib.FiniteMorseApproximation.grading e i)) → ∃ B : ℕ, ∀ F : Finset ℚ, (∀ q ∈ F, 1 < (q : ℝ) ∧ Submission.Lib.FramedFloerTransport.ReducibleMargin g h (q : ℝ) e (e * (Submission.Lib.FiniteMorseApproximation.grading e i) + (B : ℤ)) ∧ (∀ w : Submission.Lib.FramedMonopole.Configuration I M, Submission.Lib.FramedMonopole.Solves g h (q : ℝ) w → w.spinor ≠ 0 → Submission.Lib.FramedMonopole.inGap g (q : ℝ) w 1 0)) → ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∃ (K : ℝ) (ρ : ↥F → ↥F → ℝ → ℝ), 0 ≤ K ∧ (∀ p q : ↥F, Submission.Lib.FloerContinuationData.UnitRamp (p.val : ℝ) (q.val : ℝ) (ρ p q)) ∧ ∀ n : ℕ, ∃ H₀ C : ℝ, 0 ≤ H₀ ∧ 1 ≤ C ∧ ∀ L V : ℝ, 0 < L → 0 < V → ∃ P : Submission.Lib.FiniteMorseApproximation.Family ↥F, P.Isolated L C ∧ P.IndexTests L V H₀ e i ∧ P.Measured L H₀ C (Submission.Lib.FiniteMorseApproximation.grading e i) τ (fun q : ↥F => Submission.Lib.FiniteMorseApproximation.spatialValues g h (q.val : ℝ) (Submission.Lib.FiniteMorseApproximation.grading e i) K n) (fun p q : ↥F => Submission.Lib.FiniteMorseApproximation.slabGains g h (ρ p q) K n) := by
  classical
  intro E _ _ _ H _ I M _ _ _ _ _ _ _ _ _ _ a da c g ha
  obtain ⟨ε,hε,blocks⟩ := Submission.Weinstein.isolatedCoulombTrialBlocks E H I M a da c g ha
  refine ⟨ε,hε,?_⟩
  intro h hsmall e he _hfar
  refine ⟨3,?_⟩
  intro i hunit
  refine ⟨2,?_⟩
  intro F hF τ hτ hτ1
  have one (q : ↥F) := (hF q.val q.property).1
  obtain ⟨S,H₀,C,ρ,hS,hH,hC,hramp,block⟩ :=
    blocks h hsmall F (fun q hq => (hF q hq).1)
  obtain ⟨μ₀,N₀,hμ₀,unitCompare⟩ :=
    Submission.Weinstein.stationaryCoulombCutoffComparison E H I M a da c g ha
      0 1 S (τ/2) le_rfl hS (half_pos hτ)
  choose μ N hμ sampleCompare using fun q : ↥F =>
    Submission.Weinstein.stationaryCoulombCutoffComparison E H I M a da c g ha
      h (q.val : ℝ) S (τ/2) (one q).le hS (half_pos hτ)
  obtain ⟨μs,hμs,leμ⟩ := common_tolerance μ hμ
  choose budget η _hbudget hη evaluate using fun p q : ↥F =>
    Submission.Weinstein.forcedCrossingSlabBudget E H I M a da c g ha h
      (p.val : ℝ) (q.val : ℝ) (ρ p q) (H₀+C+3) (hramp p q) (by linarith)
  obtain ⟨Kc,hKc⟩ := (Set.finite_range (fun pq : ↥F × ↥F => budget pq.1 pq.2)).bddAbove
  obtain ⟨D,hD,hmass⟩ :=
    Submission.Obl.Weinstein__unitCouplingGradingWindowBound.stationary_spinor_mass g h
  let K := max (1+D) Kc
  have hK : 0 ≤ K := (by linarith : (0:ℝ) ≤ 1+D).trans (le_max_left ..)
  have cap (q : ↥F) (w : Configuration I M) (sol : Solves g h (q.val : ℝ) w) (x : M) :
      realPair (w.spinor x) (w.spinor x) ≤ K := by
    apply le_trans _ (le_max_left ..)
    have hr := one q
    have pos : 0 < 2 * (q.val : ℝ) := by linarith
    have bound := hmass (by linarith : 0 ≤ (q.val : ℝ)) sol x
    by_contra! large
    nlinarith [mul_pos pos (sub_pos.mpr large),
      mul_nonneg (show 0 ≤ 2 * (q.val : ℝ) - 1 by linarith) hD]
  refine ⟨K,ρ,hK,hramp,?_⟩
  intro n
  refine ⟨H₀,C,hH,hC,?_⟩
  intro L V hL hV
  obtain ⟨μc,hμc,leη⟩ := common_tolerance (fun pq : ↥F × ↥F => η pq.1 pq.2 n)
    (fun pq => hη pq.1 pq.2 n)
  let δ := min (min (τ/2) μ₀) (min μs μc)
  have hδ : 0 < δ := lt_min (lt_min (half_pos hτ) hμ₀) (lt_min hμs hμc)
  have small : δ ≤ τ/2 := (min_le_left ..).trans (min_le_left ..)
  have hδ1 : δ ≤ 1 := by linarith
  let threshold := fun R => max (N₀ R) (Finset.univ.sup (fun q : ↥F => N q R))
  obtain ⟨R,k,P,hR,hk,isolated,obs⟩ := block L V δ threshold hL hV hδ hδ1
  refine ⟨P,isolated,?_⟩
  apply read_block g h obs he small hunit
    (fun q => (hF q.val q.property).2.1)
    (fun q => (hF q.val q.property).2.2)
  · exact unitCompare R δ k hR hδ ((min_le_left ..).trans (min_le_right ..))
      ((le_max_left ..).trans hk)
  · intro q
    exact sampleCompare q R δ k hR hδ
      ((min_le_right ..).trans ((min_le_left ..).trans (leμ q)))
      ((Finset.le_sup (f := fun p : ↥F => N p R) (Finset.mem_univ q)).trans
        ((le_max_right ..).trans hk))
  · exact cap
  · intro p q l v hl hv forced
    have smallRamp : δ ≤ η p q n :=
      (min_le_right ..).trans ((min_le_right ..).trans (leη (p,q)))
    have left : |l+δ| ≤ H₀+C+3 := by
      obtain ⟨hl₁,hl₂⟩ := abs_le.mp hl
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have right : |v-δ| ≤ H₀+C+3 := by
      obtain ⟨hv₁,hv₂⟩ := abs_le.mp hv
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    obtain ⟨b,hb,inc⟩ := evaluate p q n δ (l+δ) (v-δ) hδ smallRamp left right forced
    have leK : budget p q ≤ K :=
      (hKc (show budget p q ∈ Set.range (fun pq : ↥F × ↥F => budget pq.1 pq.2) from
        ⟨(p,q), rfl⟩)).trans (le_max_right ..)
    exact ⟨b,slab_mono g h leK hb,by linarith⟩
