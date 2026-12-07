import Submission.Obl.k4_contact_shifted_quadratic_candidates.FiniteHistory
import Submission.Obl.k4_contact_shifted_quadratic_candidates.PrunedParent

namespace Submission.Obl.k4_contact_shifted_quadratic_candidates

open Set MeasureTheory
open scoped ENNReal

noncomputable section

scoped instance variableEntryHistoryFintype (M : ℕ → ℕ) (h : ℕ) :
    Fintype (VariableEntryHistory M h) :=
  inferInstanceAs (Fintype ((r : Fin (h + 1)) → Fin (M r.val)))

theorem card_variableEntryHistory_const (M h : ℕ) :
    Fintype.card (VariableEntryHistory (fun _ => M) h) = M ^ (h + 1) := by
  change Fintype.card (Fin (h + 1) → Fin M) = _
  simp

/-- The original label and entry history at the root of a history node. -/
def historyRoot (n M : ℕ → ℕ)
    (parent : (h : ℕ) → Fin (n (h + 1)) → Fin (n h)) :
    (h : ℕ) → Fin (n h) → VariableEntryHistory M h →
      Fin (n 0) × VariableEntryHistory M 0
  | 0, i, u => (i, u)
  | h + 1, i, u => historyRoot n M parent h (parent h i) (historyPrefix u)

/-- Complete descendant history incidences lie in their original root. -/
theorem historyEvent_subset_root {α : Type*} (n M : ℕ → ℕ)
    (parent : (h : ℕ) → Fin (n (h + 1)) → Fin (n h))
    (piece : (h : ℕ) → Fin (n h) → Fin (M h) → Set α)
    (J : (h : ℕ) → Fin (n h) → Set ℝ)
    (hJ : ∀ h i, J (h + 1) i ⊆ J h (parent h i)) :
    ∀ h i u, historyPiece n M parent piece h i u ×ˢ J h i ⊆
      historyPiece n M parent piece 0 (historyRoot n M parent h i u).1
        (historyRoot n M parent h i u).2 ×ˢ J 0 (historyRoot n M parent h i u).1 := by
  intro h
  induction h with
  | zero => exact fun i u => subset_refl _
  | succ h ih =>
    intro i u
    exact (Set.prod_mono (historyPiece_subset_parent n M parent piece h i u) (hJ h i)).trans
      (ih (parent h i) (historyPrefix u))

/-- The original time/assignment uniqueness identifies the parent of the
next successful entry, giving full finite-history coverage. -/
theorem exists_historyPiece_of_success {α : Type*} (n M : ℕ → ℕ)
    (parent : (h : ℕ) → Fin (n (h + 1)) → Fin (n h))
    (piece : (h : ℕ) → Fin (n h) → Fin (M h) → Set α)
    (A : (h : ℕ) → Fin (n h) → Set α) (J : (h : ℕ) → Fin (n h) → Set ℝ)
    (hpiece : ∀ h i u, piece h i u ⊆ A h i)
    (hnest : ∀ h i, A (h + 1) i ⊆ A h (parent h i) ∧ J (h + 1) i ⊆ J h (parent h i))
    (p : α × ℝ) (m : ℕ)
    (hunique : ∀ h ≤ m, ∀ i i', p ∈ A h i ×ˢ J h i → p ∈ A h i' ×ˢ J h i' → i = i')
    (hsuccess : ∀ h ≤ m, ∃ i u, p ∈ piece h i u ×ˢ J h i) :
    ∃ i u, p ∈ historyPiece n M parent piece m i u ×ˢ J m i := by
  induction m with
  | zero =>
    obtain ⟨i, u, hu⟩ := hsuccess 0 le_rfl
    let hist : VariableEntryHistory M 0 := fun r => by
      have hr : r = 0 := Fin.eq_zero r
      subst r
      exact u
    exact ⟨i, hist, hu⟩
  | succ m ih =>
    obtain ⟨ip, v, hv⟩ := ih (fun h hh => hunique h (by omega))
      (fun h hh => hsuccess h (by omega))
    obtain ⟨i, u, hu⟩ := hsuccess (m + 1) le_rfl
    have hpar : parent m i = ip := hunique m (by omega) _ _
      ⟨(hnest m i).1 (hpiece _ _ _ hu.1), (hnest m i).2 hu.2⟩
      ⟨hpiece _ _ _ ((historyPiece_subset_current n M parent piece m ip v) hv.1), hv.2⟩
    let hist : VariableEntryHistory M (m + 1) := Fin.lastCases u v
    have hlast : hist (Fin.last (m + 1)) = u := Fin.lastCases_last
    have hpref : historyPrefix hist = v := by
      funext r
      dsimp only [historyPrefix, hist]
      exact Fin.lastCases_castSucc r
    refine ⟨i, hist, ?_, hu.2⟩
    change p.1 ∈ piece (m + 1) i (hist (Fin.last (m + 1))) ∩
      historyPiece n M parent piece m (parent m i) (historyPrefix hist)
    rw [hlast, hpref, hpar]
    exact ⟨hu.1, hv.1⟩

def FiniteForestNode (n : ℕ → ℕ) (M m : ℕ) :=
  Σ h : Fin (m + 1), Fin (n h) × VariableEntryHistory (fun _ => M) h

scoped instance finiteForestNodeFintype (n : ℕ → ℕ) (M m : ℕ) : Fintype (FiniteForestNode n M m) :=
  inferInstanceAs (Fintype (Σ h : Fin (m + 1), Fin (n h) × VariableEntryHistory (fun _ => M) h))

/-- Only entry histories multiply the original reference budget. Original
labels at a depth still have their single full-prior budget. -/
theorem finite_forest_reference_budget (n : ℕ → ℕ) (M m : ℕ) (hM : 1 ≤ M)
    (reference : (h : ℕ) → Fin (n h) → ℝ≥0∞)
    (hbudget : ∀ h ≤ m, ∑ i, reference h i ≤ 1) :
    (∑ a : FiniteForestNode n M m, reference a.1 a.2.1) ≤
      ((m + 1 : ℕ) : ℝ≥0∞) * (M : ℝ≥0∞) ^ (m + 1) := by
  change (∑ a : (Σ h : Fin (m + 1), Fin (n h) × VariableEntryHistory (fun _ => M) h),
    reference a.1 a.2.1) ≤ _
  rw [Fintype.sum_sigma]
  calc
    _ ≤ ∑ _h : Fin (m + 1), (M : ℝ≥0∞) ^ (m + 1) := by
      apply Finset.sum_le_sum
      intro h _
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, card_variableEntryHistory_const, nsmul_eq_mul]
      rw [← Finset.mul_sum]
      calc
        _ ≤ ((M ^ (h.val + 1) : ℕ) : ℝ≥0∞) := by
          simpa only [mul_one] using mul_le_mul' le_rfl (hbudget h (by omega))
        _ ≤ (M : ℝ≥0∞) ^ (m + 1) := by
          exact_mod_cast Nat.pow_le_pow_right hM (Nat.add_le_add_right (by omega : h.val ≤ m) 1)
    _ = _ := by simp [nsmul_eq_mul]

end

end Submission.Obl.k4_contact_shifted_quadratic_candidates
