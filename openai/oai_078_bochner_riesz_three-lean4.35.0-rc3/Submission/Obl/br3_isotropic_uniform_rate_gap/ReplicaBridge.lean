import Submission.Obl.br3_isotropic_uniform_rate_gap.ReplicaObservations

namespace Submission.Obl.br3_isotropic_uniform_rate_gap

open Finset Submission.Lib.BR3Transport

/-- The point observation of a finite table is its row-mass entropy. -/
theorem obs_ent_table_fst {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (q : I → J → ℝ) :
    Obs.ent (Function.uncurry q) Prod.fst = massEntropy (fun i => ∑ j, q i j) := by
  have hf (i : I) : fiberMass (Function.uncurry q) Prod.fst i = ∑ j, q i j := by
    unfold fiberMass
    simp only [Fintype.sum_prod_type, Function.uncurry_apply_pair]
    rw [sum_eq_single i]
    · simp
    · intro k hk hki
      simp [hki]
    · simp
  unfold Obs.ent massEntropy
  simp_rw [hf]
  simp only [Fintype.sum_prod_type, Function.uncurry_apply_pair, ← sum_mul,
    Real.negMulLog, mul_neg, neg_mul, sum_neg_distrib]

/-- The slope observation of a finite table is its column-mass entropy. -/
theorem obs_ent_table_snd {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (q : I → J → ℝ) :
    Obs.ent (Function.uncurry q) Prod.snd = massEntropy (fun j => ∑ i, q i j) := by
  have hf (j : J) : fiberMass (Function.uncurry q) Prod.snd j = ∑ i, q i j := by
    unfold fiberMass
    simp only [Fintype.sum_prod_type, Function.uncurry_apply_pair]
    apply sum_congr rfl
    intro i hi
    simp
  unfold Obs.ent massEntropy
  simp_rw [hf]
  simp only [Fintype.sum_prod_type, Function.uncurry_apply_pair]
  rw [sum_comm]
  simp only [← sum_mul, Real.negMulLog, mul_neg, neg_mul, sum_neg_distrib]

/-- Observing the whole pair gives the table's joint mass entropy. -/
theorem obs_ent_table_pair {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (q : I → J → ℝ) :
    Obs.ent (Function.uncurry q) (fun ij : I × J => (ij.1, ij.2)) =
      massEntropy (Function.uncurry q) := by
  have hf (ij : I × J) :
      fiberMass (Function.uncurry q) (fun ij : I × J => (ij.1, ij.2)) ij = q ij.1 ij.2 := by
    unfold fiberMass
    rw [sum_eq_single ij]
    · rcases ij with ⟨i, j⟩
      simp [Function.uncurry]
    · intro k hk hki
      simp [hki]
    · simp
  unfold Obs.ent massEntropy
  simp_rw [hf]
  simp only [Function.uncurry, Real.negMulLog, mul_neg, neg_mul]

/-- The observation and mass-table definitions of information agree exactly. -/
theorem obs_mutInf_table {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (q : I → J → ℝ) :
    Obs.mutInf (Function.uncurry q) Prod.fst Prod.snd = tableInformation q := by
  unfold Obs.mutInf tableInformation
  rw [obs_ent_table_fst, obs_ent_table_snd, obs_ent_table_pair]

/-- The point entropy under replication is the original point entropy. -/
theorem replicaLaw_obs_point_entropy {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] (q : I → J → ℝ) (μ : I → ℝ) (r : ℕ)
    (hrow : ∀ i, ∑ j, q i j = μ i) :
    Obs.ent (Function.uncurry (replicaLaw q μ r)) Prod.fst = massEntropy μ := by
  rw [obs_ent_table_fst]
  congr 1
  funext i
  exact replicaLaw_point_marginal q μ r hrow i

/-- The information budget for the conditional star, stated directly in the
observation-entropy interface. -/
theorem replicaLaw_obs_information_le {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (q : I → J → ℝ) (μ : I → ℝ) (ν : J → ℝ) (r : ℕ)
    (hq : ∀ i j, 0 ≤ q i j) (hprob : (∑ i, ∑ j, q i j) = 1)
    (hrow : ∀ i, ∑ j, q i j = μ i) (hcol : ∀ j, ∑ i, q i j = ν j) :
    Obs.mutInf (Function.uncurry (replicaLaw q μ r)) Prod.fst Prod.snd ≤
      r * Obs.mutInf (Function.uncurry q) Prod.fst Prod.snd := by
  rw [obs_mutInf_table, obs_mutInf_table]
  exact replicaLaw_information_le q μ ν r hq hprob hrow hcol

/-- The star retains most of the point entropy after revealing all replicas. -/
theorem replicaLaw_obs_conditional_point {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (q : I → J → ℝ) (μ : I → ℝ) (ν : J → ℝ) (r : ℕ)
    (hq : ∀ i j, 0 ≤ q i j) (hprob : (∑ i, ∑ j, q i j) = 1)
    (hrow : ∀ i, ∑ j, q i j = μ i) (hcol : ∀ j, ∑ i, q i j = ν j) :
    massEntropy μ - r * tableInformation q ≤
      Obs.condEnt (Function.uncurry (replicaLaw q μ r)) Prod.fst Prod.snd := by
  have hh := replicaLaw_point_conditional_entropy q μ ν r hq hprob hrow hcol
  unfold Obs.condEnt
  rw [obs_ent_table_pair, obs_ent_table_snd]
  exact hh

/-- Revealing all slope replicas leaves no more entropy in a one-replica
feature than revealing just its own slope did in the original pair law. -/
theorem replicaLaw_obs_conditional_feature_le {I J A : Type*} [Fintype I] [Fintype J]
    [DecidableEq J] [DecidableEq A] (q : I → J → ℝ) (μ : I → ℝ) (r : ℕ)
    (hq : ∀ i j, 0 ≤ q i j) (hprob : (∑ i, ∑ j, q i j) = 1)
    (hrow : ∀ i, ∑ j, q i j = μ i) (f : I → J → A) (j : Fin (r + 1)) :
    Obs.condEnt (Function.uncurry (replicaLaw q μ (r + 1)))
      (fun iv => f iv.1 (iv.2 j)) Prod.snd ≤
        Obs.condEnt (Function.uncurry q) (Function.uncurry f) Prod.snd := by
  classical
  have hμ (i : I) : 0 ≤ μ i := by rw [← hrow]; exact sum_nonneg fun v _ => hq i v
  have hμsum : (∑ i, μ i) = 1 := by simp_rw [← hrow]; exact hprob
  have hR (iv : I × (Fin (r + 1) → J)) :
      0 ≤ Function.uncurry (replicaLaw q μ (r + 1)) iv :=
    replicaLaw_nonneg q μ (r + 1) hq hμ iv.1 iv.2
  have hRsum : (∑ iv : I × (Fin (r + 1) → J),
      Function.uncurry (replicaLaw q μ (r + 1)) iv) = 1 := by
    rw [Fintype.sum_prod_type]
    exact replicaLaw_total q μ (r + 1) hrow hμsum
  have hi := Obs.mutInf_le_of_factor hR hRsum (fun iv => f iv.1 (iv.2 j))
    Prod.snd (fun iv => iv.2 j) (fun iv iv' h => congrFun h j)
  have hpair := replicaLaw_obs_entropy_coordinate q μ r hq hrow
    (fun i v => (f i v, v)) j
  have hsingle := replicaLaw_obs_entropy_coordinate q μ r hq hrow (fun _ v => v) j
  unfold Obs.condEnt
  unfold Obs.mutInf at hi
  have hh : Obs.ent (Function.uncurry (replicaLaw q μ (r + 1)))
      (fun iv => (f iv.1 (iv.2 j), iv.2)) -
      Obs.ent (Function.uncurry (replicaLaw q μ (r + 1))) Prod.snd ≤
      Obs.ent (Function.uncurry (replicaLaw q μ (r + 1)))
        (fun iv => (f iv.1 (iv.2 j), iv.2 j)) -
      Obs.ent (Function.uncurry (replicaLaw q μ (r + 1))) (fun iv => iv.2 j) := by
    linarith only [hi]
  rw [hpair, hsingle] at hh
  exact hh

end Submission.Obl.br3_isotropic_uniform_rate_gap
