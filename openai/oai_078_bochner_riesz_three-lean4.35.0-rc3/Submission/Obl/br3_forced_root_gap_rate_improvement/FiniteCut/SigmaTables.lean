-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/FiniteCut/SigmaTables.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

/-
Adapted from this LOT tree, obligation o133, session x0474, branch x0474,
commit 270e36b1bcdeda3392531c0a2273622a918162ae, file Submission/Obl/br3_critical_rate_exclusion_of_normal_strip_l2/SigmaTables.lean.
Earlier source attributions are preserved. Shared coordinate lemmas are
imported through aliases, and all packet systems are the accepted o110 type.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.Mixture

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut

open scoped BigOperators
open Submission.Lib.BR3PacketScore

section Sigma

variable {I : Type*} {O A : I → Type*} [Fintype I]
  [∀ j, Fintype (O j)] [∀ j, Fintype (A j)]

/-- Put a local table on the disjoint union of the actual finite alphabets. -/
noncomputable def sigmaTable (j : I) (p : O j → A j → ℝ)
    (o : (i : I) × O i) (a : (i : I) × A i) : ℝ := by
  classical
  exact if ho : o.1 = j then
    if ha : a.1 = j then p (ho ▸ o.2) (ha ▸ a.2) else 0 else 0

theorem sigmaTable_same (j : I) (p : O j → A j → ℝ) (o : O j) (a : A j) :
    sigmaTable j p ⟨j, o⟩ ⟨j, a⟩ = p o a := by
  simp [sigmaTable]

theorem sigmaTable_support (j : I) (p : O j → A j → ℝ)
    (o : (i : I) × O i) (a : (i : I) × A i) (h : sigmaTable j p o a ≠ 0) :
    o.1 = j ∧ a.1 = j := by
  classical
  unfold sigmaTable at h
  split_ifs at h with ho ha
  · exact ⟨ho, ha⟩
  all_goals exact (h rfl).elim

theorem sigmaTable_nonneg (j : I) (p : O j → A j → ℝ)
    (hp : ∀ o a, 0 ≤ p o a) (o : (i : I) × O i) (a : (i : I) × A i) :
    0 ≤ sigmaTable j p o a := by
  classical
  unfold sigmaTable
  split_ifs <;> first | exact hp _ _ | exact le_rfl

theorem sigmaTable_positive (j : I) (p : O j → A j → ℝ)
    (o : (i : I) × O i) (a : (i : I) × A i) (h : 0 < sigmaTable j p o a) :
    ∃ (o' : O j) (a' : A j), o = ⟨j, o'⟩ ∧ a = ⟨j, a'⟩ ∧ 0 < p o' a' := by
  obtain ⟨ho, ha⟩ := sigmaTable_support j p o a h.ne'
  obtain ⟨i, o⟩ := o
  obtain ⟨k, a⟩ := a
  dsimp only at ho ha
  subst i k
  exact ⟨o, a, rfl, rfl, by simpa only [sigmaTable_same] using h⟩

private theorem sum_sigma_single (j : I) (f : (i : I) × O i → ℝ)
    (hf : ∀ o, o.1 ≠ j → f o = 0) :
    (∑ o, f o) = ∑ o : O j, f ⟨j, o⟩ := by
  classical
  rw [Fintype.sum_sigma, Finset.sum_eq_single j]
  · intro i _ hi
    exact Finset.sum_eq_zero (fun o _ => hf ⟨i, o⟩ hi)
  · simp

theorem sigmaTable_sum_row (j : I) (p : O j → A j → ℝ) (o : O j) :
    (∑ a, sigmaTable j p ⟨j, o⟩ a) = ∑ a, p o a := by
  classical
  rw [sum_sigma_single j _ (fun a ha => ?_)]
  · simp only [sigmaTable_same]
  · simp [sigmaTable, ha]

theorem sigmaTable_sum_col (j : I) (p : O j → A j → ℝ) (a : A j) :
    (∑ o, sigmaTable j p o ⟨j, a⟩) = ∑ o, p o a := by
  classical
  rw [sum_sigma_single j _ (fun o ho => ?_)]
  · simp only [sigmaTable_same]
  · simp [sigmaTable, ho]

theorem sigmaTable_sum (j : I) (p : O j → A j → ℝ) :
    (∑ o, ∑ a, sigmaTable j p o a) = ∑ o, ∑ a, p o a := by
  classical
  rw [sum_sigma_single j _ (fun o ho => ?_)]
  · simp only [sigmaTable_sum_row]
  · exact Finset.sum_eq_zero (fun a _ => by simp [sigmaTable, ho])

/-- Unused rows and columns have no score cost. The local alphabets may
vary with the localizer and may be empty when its current mass is zero. -/
theorem packetScoreNat_sigmaTable (j : I) (p : O j → A j → ℝ)
    (m : ∀ i, O i → ℝ) (w : ∀ i, A i → ℝ) (ℓ : ℝ) :
    packetScoreNat (sigmaTable j p) (fun o => m o.1 o.2) (fun a => w a.1 a.2) ℓ =
      packetScoreNat p (m j) (w j) ℓ := by
  classical
  have hrow0 (o : (i : I) × O i) (ho : o.1 ≠ j) :
      (∑ a, sigmaTable j p o a) = 0 :=
    Finset.sum_eq_zero (fun a _ => by simp [sigmaTable, ho])
  have hobs : obsLogSum (sigmaTable j p) (fun o => m o.1 o.2) = obsLogSum p (m j) := by
    unfold obsLogSum rowMass
    rw [sum_sigma_single j _ (fun o ho => by rw [hrow0 o ho]; simp)]
    simp only [sigmaTable_sum_row]
  have hdouble (f : ((i : I) × O i) → ((i : I) × A i) → ℝ)
      (hz : ∀ o a, sigmaTable j p o a = 0 → f o a = 0) :
      (∑ o, ∑ a, f o a) = ∑ o : O j, ∑ a : A j, f ⟨j, o⟩ ⟨j, a⟩ := by
    rw [sum_sigma_single j _ (fun o ho => ?_)]
    · apply Finset.sum_congr rfl
      intro o _
      exact sum_sigma_single j _ (fun a ha => hz _ a (by simp [sigmaTable, ha]))
    · exact Finset.sum_eq_zero (fun a _ => hz o a (by simp [sigmaTable, ho]))
  have hcond : condLogSum (sigmaTable j p) (fun o => m o.1 o.2) =
      condLogSum p (m j) := by
    unfold condLogSum colMass
    rw [hdouble _ (fun o a h => by rw [h]; simp)]
    simp only [sigmaTable_same, sigmaTable_sum_col]
  unfold packetScoreNat
  rw [hobs, hcond, hdouble _ (fun o a h => by rw [h]; simp)]
  simp only [sigmaTable_same]

/-- Exact score of the dependent union of local tests. The current
localizer entropy survives even when every local test has its own size. -/
theorem packetScoreNat_sigma_mixture
    (μ : I → ℝ) (p : ∀ j, O j → A j → ℝ)
    (hμ : ∀ j, 0 ≤ μ j) (hp : ∀ j o a, 0 ≤ p j o a)
    (hprob : ∀ j, μ j ≠ 0 → (∑ o, ∑ a, p j o a) = 1)
    (m : ∀ j, O j → ℝ) (w : ∀ j, A j → ℝ) (ℓ : ℝ) :
    packetScoreNat (mixtureTable μ (fun j => sigmaTable j (p j)))
      (fun o => m o.1 o.2) (fun a => w a.1 a.2) ℓ =
      (∑ j, Real.negMulLog (μ j)) + ∑ j, μ j * packetScoreNat (p j) (m j) (w j) ℓ := by
  rw [packetScoreNat_mixture μ (fun j => sigmaTable j (p j)) Sigma.fst Sigma.fst hμ
    (fun j => sigmaTable_nonneg j (p j) (hp j))
    (fun j hj => (sigmaTable_sum j (p j)).trans (hprob j hj))
    (fun j o a h => sigmaTable_support j (p j) o a h)]
  simp_rw [packetScoreNat_sigmaTable]

end Sigma

end Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut
