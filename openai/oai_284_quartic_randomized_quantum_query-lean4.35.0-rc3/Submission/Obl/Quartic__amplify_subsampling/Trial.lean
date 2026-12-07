import Submission.Obl.Quartic__grover_successful_state
import Submission.Obl.Quartic__coherent_algorithm_mixture
import Submission.Obl.Quartic__amplify_subsampling.TrialWeights
import Submission.Obl.Quartic__amplify_subsampling.Readout
import Submission.Obl.Quartic__amplify_subsampling.Mass

namespace Submission.Obl.Quartic__amplify_subsampling

open QueryComplexity

/-- A bounded random Grover length gives one direction-preserving trial. -/
theorem constant_trial : ∃ K : ℕ, 1 ≤ K ∧
    ∀ (n w c m : ℕ), 1 ≤ n → 2 ≤ m →
    ∀ (A : QuantumAlgorithm n w c) (label : QBasis n w → Fin m),
    ∃ (W q : ℕ) (B : QuantumAlgorithm n W q)
      (sample : QBasis n W → Option (Fin m)) (k : (Fin n → Bool) → ℝ),
      q ≤ K * (c + 1) * Nat.ceil (Real.sqrt (m : ℝ)) ∧
      ∀ x : Fin n → Bool, 0 ≤ k x ∧
        (∀ i : Fin m, (∑ s, if sample s = some i then Complex.normSq (B.finalState x s) else 0) =
          k x * (∑ s, if A.accept s = true ∧ label s = i then
            Complex.normSq (A.finalState x s) else 0)) ∧
        (∑ s, if sample s = none then Complex.normSq (B.finalState x s) else 0) =
          1 - k x * A.acceptProb x ∧
        (1 / (2 * (m : ℝ)) ≤ A.acceptProb x → 1 / 8 ≤ k x * A.acceptProb x) := by
  classical
  obtain ⟨K, hK, hmix⟩ := Submission.Quartic.coherent_algorithm_mixture
  refine ⟨3 * K, by omega, ?_⟩
  intro n w c m hn hm A label
  let M := Nat.ceil (Real.sqrt (m : ℝ))
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hMr : (0 : ℝ) < M := lt_of_lt_of_le (Real.sqrt_pos.2 hmpos) (Nat.le_ceil _)
  have hM : 0 < M := by exact_mod_cast hMr
  obtain ⟨a, b, hab, hg⟩ := Submission.Quartic.grover_successful_state n w c A
  choose G hG using hg
  let costs : Bool × Fin M → ℕ := fun j => (2 * trialLength j + 1) * c
  let branches : ∀ j : Bool × Fin M, QuantumAlgorithm n w (costs j) :=
    fun j => G (trialLength j)
  let weight : Bool × Fin M → ℝ := fun _ => Complex.normSq (trialAmplitude M)
  obtain ⟨W, q, B, read, hq, hread⟩ :=
    hmix (Bool × Fin M) n w (2 * M * c) hn costs branches weight
      (fun _ => Complex.normSq_nonneg _) (trialAmplitude_normalized hM)
      (fun j => trialLength_cost_bound j)
  let sample : QBasis n W → Option (Fin m) := fun u =>
    if A.accept (read u).2 = true then some (label (read u).2) else none
  let k : (Fin n → Bool) → ℝ := fun x => mixedFactor M (a x)
  have hlabel (x : Fin n → Bool) (i : Fin m) :
      (∑ s, if sample s = some i then Complex.normSq (B.finalState x s) else 0) =
        k x * (∑ s, if A.accept s = true ∧ label s = i then
          Complex.normSq (A.finalState x s) else 0) := by
    have he := readout_event_mass read (fun u => Complex.normSq (B.finalState x u))
      (fun js => weight js.1 * Complex.normSq ((branches js.1).finalState x js.2))
      (fun js => hread x js.1 js.2)
      (fun js => A.accept js.2 = true ∧ label js.2 = i)
    calc
      _ = ∑ u, if A.accept (read u).2 = true ∧ label (read u).2 = i then
          Complex.normSq (B.finalState x u) else 0 := by
        apply Finset.sum_congr rfl
        intro u _
        dsimp only [sample]
        by_cases h : A.accept (read u).2 = true
        · simp [h]
        · simp [h]
      _ = ∑ js : (Bool × Fin M) × QBasis n w,
          if A.accept js.2 = true ∧ label js.2 = i then
            weight js.1 * Complex.normSq ((branches js.1).finalState x js.2) else 0 := he
      _ = ∑ j : Bool × Fin M, (weight j * Complex.normSq (a x (trialLength j))) *
          (∑ s, if A.accept s = true ∧ label s = i then
            Complex.normSq (A.finalState x s) else 0) := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s _
        by_cases hs : A.accept s = true ∧ label s = i
        · simp only [hs.1, hs.2, and_self, ite_true, eq_self]
          change weight j * Complex.normSq ((G (trialLength j)).finalState x s) = _
          rw [hG (trialLength j) x s hs.1]
          ring
        · simp [hs]
      _ = k x * (∑ s, if A.accept s = true ∧ label s = i then
          Complex.normSq (A.finalState x s) else 0) := by
        rw [← Finset.sum_mul]
        congr 1
        exact trial_weighted_factor hM (a x) (hab x).1
  refine ⟨W, q, B, sample, k, ?_, ?_⟩
  · calc
      q ≤ K * (2 * M * c + 1) := hq
      _ ≤ K * (3 * (c + 1) * M) := Nat.mul_le_mul_left K (by nlinarith)
      _ = 3 * K * (c + 1) * Nat.ceil (Real.sqrt (m : ℝ)) := by dsimp [M]; ring
  · intro x
    refine ⟨mixedFactor_nonneg M (a x), hlabel x, ?_, ?_⟩
    · have htotal := option_mass_partition (fun s => Complex.normSq (B.finalState x s)) sample
      have hsum : (∑ i : Fin m, ∑ s, if sample s = some i then
          Complex.normSq (B.finalState x s) else 0) = k x * A.acceptProb x := by
        simp_rw [hlabel x]
        rw [← Finset.mul_sum, sum_joint_mass]
        rfl
      rw [hsum, finalState_mass] at htotal
      linarith
    · intro hthreshold
      have hp := event_mass_bounds A x (fun s => A.accept s = true)
      exact mixed_success_lower hm hp.1 hp.2 hthreshold (a x) (b x)
        (hab x).1 (hab x).2.1
        (fun t => ((hab x).2.2 t).1) (fun t => ((hab x).2.2 t).2)

end Submission.Obl.Quartic__amplify_subsampling
