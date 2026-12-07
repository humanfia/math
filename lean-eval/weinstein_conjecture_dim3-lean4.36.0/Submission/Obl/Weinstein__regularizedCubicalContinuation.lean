import Mathlib
import ChallengeDeps
import Submission.Lib.ContactMonopole
import Submission.Lib.FloerContinuationData
import Submission.Lib.FloerStationaryApproximation
import Submission.Lib.FramedFloerTransport
import Submission.Lib.FramedMonopole
import Submission.Lib.FiniteMorseApproximation
import Submission.Obl.Weinstein__isolatedCoulombMorseFamily
import Submission.Obl.Weinstein__finiteBorelCriticalCrossings
import Submission.Obl.Weinstein__spatialDefectActionApproximation
import Submission.Obl.Weinstein__expandingSlabGainApproximation
import Submission.Obl.Weinstein__regularizedCubicalContinuation.Representatives
set_option linter.unusedVariables false

/-!
# `Submission.Weinstein.regularizedCubicalContinuation`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.Weinstein__regularizedCubicalContinuation`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/Weinstein__regularizedCubicalContinuation/`
belong to this obligation.
-/

namespace Submission.Obl.Weinstein__regularizedCubicalContinuation

open Submission.Lib.FiniteMorseApproximation Submission.Lib.FloerContinuationData

/-- Read the selected critical values and orbit costs in this same window. -/
theorem comparison_of_measurements {Q : Type*} (P : Family Q) (e i : ℤ)
    {L H C τ η : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hbudget : 3*τ < η)
    {S S' : Q → Set ℝ} {G G' : Q → Q → Set ℝ}
    (iso : P.Isolated L C) (selected : P.Selected L H C (grading e i) τ)
    (meas : P.Measured L H C (grading e i) τ S G)
    (stat : ∀ q, S q ⊆ Metric.thickening τ (S' q))
    (gain : ∀ p q b, b ∈ G p q → ∃ w ∈ G' p q, b ≤ w+τ) :
    CubicalComparison (2*i) S' (fun p q => insert (0:ℝ) (G' p q)) η := by
  obtain ⟨s, hs, x, points, crossings⟩ := selected
  let v (q : Q) := P.action L (s,P.sample q) (x q)
  have bounds (q : Q) : |v q| ≤ H+C+1 := (points q).2.1
  apply comparison_of_actions i v
  · intro q
    obtain ⟨a, ha, hbase⟩ := meas.endpoint s hs q (x q) (points q).1 (bounds q)
    obtain ⟨a', ha', hd⟩ := Metric.mem_thickening_iff.mp (stat q ha)
    apply Metric.mem_thickening_iff.mpr
    refine ⟨a', ha', ?_⟩
    rw [Real.dist_eq] at hd ⊢
    have hpos : 0 ≤ P.penalty L s (x q) :=
      mul_nonneg (Real.exp_pos _).le (iso.height_nonneg _)
    have hsmall := (points q).2.2
    obtain ⟨h₁,h₂⟩ := abs_le.mp hbase
    obtain ⟨h₃,h₄⟩ := abs_lt.mp hd
    change |P.base (P.sample q) (x q) + P.penalty L s (x q) - a'| < η
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · intro p q
    obtain ⟨y, hy⟩ := crossings p q
    have hq : |v q-τ| ≤ H+C+2 := by
      obtain ⟨h₁,h₂⟩ := abs_le.mp (bounds q)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    obtain ⟨b,hb,hstep⟩ := meas.cylinder s hs p q (v p) (v q-τ) y
      (by linarith [bounds p]) hq hy
    obtain ⟨w,hw,hcomp⟩ := gain p q b hb
    exact ⟨w, Set.mem_insert_of_mem _ hw, by linarith⟩

end Submission.Obl.Weinstein__regularizedCubicalContinuation

open Submission.Lib.FiniteMorseApproximation Submission.Lib.FloerContinuationData
open Submission.Lib.FloerStationaryApproximation Submission.Lib.FramedFloerTransport
open Submission.Obl.Weinstein__regularizedCubicalContinuation

theorem Submission.Weinstein.regularizedCubicalContinuation : ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (H : Type*) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ENat) : WithTop ENat) M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] (a : @LeanEval.Geometry.WeinsteinConjecture3DProblem.OneForm E H M _ _ _ _ _ I _) (da : @LeanEval.Geometry.WeinsteinConjecture3DProblem.TwoForm E H M _ _ _ _ _ I _) (c : Submission.Lib.ContactMonopole.BoxCover I M) (g : Submission.Lib.FramedMonopole.Background a c), LeanEval.Geometry.WeinsteinConjecture3DProblem.IsContactForm3 I a da → ∃ ε : ℝ, 0 < ε ∧ ∀ h : @LeanEval.Geometry.WeinsteinConjecture3DProblem.OneForm E H M _ _ _ _ _ I _, Submission.Lib.FramedMonopole.Frame.Small g.frame h ε → ∀ e : ℤ, (e = 1 ∨ e = -1) → (∀ A : ℤ, ∃ R : ℝ, 1 ≤ R ∧ ∀ r : ℝ, R < r → Submission.Lib.FramedFloerTransport.ReducibleMargin g h r e A) → ∃ (shift : ℤ) (m : ℕ), ∀ i : ℤ, (∀ u : Submission.Lib.FramedMonopole.Configuration I M, Submission.Lib.FramedMonopole.Solves g 0 1 u → ∀ j : ℤ, Submission.Lib.FramedMonopole.HasGrading g 1 u j → |j| + (Submission.Lib.FramedMonopole.windowRank g 1 u 1 1 : ℤ) + (m : ℤ) < e * (shift - e * (2 * i))) → ∃ B : ℕ, ∀ F : Finset ℚ, (∀ q ∈ F, 1 < (q : ℝ) ∧ Submission.Lib.FramedFloerTransport.ReducibleMargin g h (q : ℝ) e (e * (shift - e * (2 * i)) + (B : ℤ)) ∧ (∀ w : Submission.Lib.FramedMonopole.Configuration I M, Submission.Lib.FramedMonopole.Solves g h (q : ℝ) w → w.spinor ≠ 0 → Submission.Lib.FramedMonopole.inGap g (q : ℝ) w 1 0)) → ∀ η : ℝ, 0 < η → ∃ (K : ℝ) (ρ : ↥F → ↥F → ℝ → ℝ), 0 ≤ K ∧ (∀ p q : ↥F, Submission.Lib.FloerContinuationData.UnitRamp (p.val : ℝ) (q.val : ℝ) (ρ p q)) ∧ ∀ (δ : ↥F → ℝ) (γ : ↥F → ↥F → ℝ), (∀ q, 0 < δ q) → (∀ p q, 0 < γ p q) → Submission.Lib.FloerContinuationData.CubicalComparison (2 * i) (fun q : ↥F => Submission.Lib.FloerStationaryApproximation.approximateValues g h (q.val : ℝ) (shift - e * (2 * i)) K (δ q)) (fun p q : ↥F => insert (0 : ℝ) (Submission.Lib.FloerContinuationData.approximateGains g h (ρ p q) K (γ p q))) η := by
  classical
  intro E _ _ _ H _ I M _ _ _ _ _ _ _ _ _ _ a da c g contact
  obtain ⟨ε,hε,family⟩ := Submission.Weinstein.isolatedCoulombMorseFamily E H I M a da c g contact
  refine ⟨ε,hε,?_⟩
  intro h hsmall e he escape
  obtain ⟨m,hmode⟩ := family h hsmall e he escape
  refine ⟨shift e,m,?_⟩
  intro i unit
  obtain ⟨B,hB⟩ := hmode i unit
  refine ⟨B,?_⟩
  intro F sample η hη
  let d := grading e i
  let τ := min 1 (η/8)
  have hτ : 0 < τ := lt_min one_pos (by linarith)
  have ht₁ : τ ≤ 1 := min_le_left ..
  have hbudget : 3*τ < η := by linarith [show τ ≤ η/8 from min_le_right ..]
  obtain ⟨K,ρ,hK,hρ,models⟩ := hB F sample τ hτ ht₁
  refine ⟨K,ρ,hK,hρ,?_⟩
  intro δ γ posδ posγ
  have spatial : ∀ᶠ n : ℕ in Filter.atTop, ∀ q : ↥F,
      spatialValues g h (q.val:ℝ) d K n ⊆
      Metric.thickening τ (approximateValues g h (q.val:ℝ) d K (δ q)) := by
    apply Filter.eventually_all.mpr
    intro q
    obtain ⟨hr,hm,regular⟩ := sample q.val q.property
    have margin : ReducibleMargin g h (q.val:ℝ) e (e*d) := by
      intro u sol red
      obtain ⟨j,grade,large⟩ := hm u sol red
      refine ⟨j,grade,?_⟩
      change e*d+(B:ℤ)+_ < e*j at large
      omega
    exact Submission.Weinstein.spatialDefectActionApproximation E H I M a da c g contact
      h _ d e hr he margin regular K (δ q) τ hK (posδ q) hτ
  have slabs : ∀ᶠ n : ℕ in Filter.atTop, ∀ p q : ↥F, ∀ b ∈ slabGains g h (ρ p q) K n,
      ∃ w ∈ approximateGains g h (ρ p q) K (γ p q), b ≤ w+τ := by
    apply Filter.eventually_all.mpr
    intro p
    apply Filter.eventually_all.mpr
    intro q
    exact Submission.Weinstein.expandingSlabGainApproximation E H I M a da c g contact
      h _ _ _ (hρ p q) K (γ p q) τ hK (posγ p q) hτ
  obtain ⟨n,hstat,hgain⟩ := (spatial.and slabs).exists
  obtain ⟨H₀,C,hH,hC,atScale⟩ := models n
  obtain ⟨L,V,hL,hV,select⟩ := Submission.Weinstein.finiteBorelCriticalCrossings ↥F e i he
    H₀ C τ hH hC hτ ht₁
  obtain ⟨P,iso,tests,meas⟩ := atScale L V hL hV
  exact comparison_of_measurements P e i hτ ht₁ hbudget iso (select P iso tests) meas hstat hgain
