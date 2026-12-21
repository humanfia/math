import Submission.Obl.k4_contact_shifted_quadratic_candidates.AffinePalette
import Submission.Obl.k4_contact_shifted_quadratic_candidates.NestedLabels

namespace Submission.Obl.k4_contact_shifted_quadratic_candidates

open Set MeasureTheory

noncomputable section

/-- A finite history stores only affine-entry choices. Original ancestor
labels are determined by the prescribed parent maps and are never counted as
additional history choices. -/
def VariableEntryHistory (M : ℕ → ℕ) (h : ℕ) := (r : Fin (h + 1)) → Fin (M r.val)

def historyPrefix {M : ℕ → ℕ} {h : ℕ} (u : VariableEntryHistory M (h + 1)) :
    VariableEntryHistory M h := fun r => u r.castSucc

theorem entryHistory_ext {M : ℕ → ℕ} {h : ℕ} {u v : VariableEntryHistory M (h + 1)}
    (hprefix : historyPrefix u = historyPrefix v)
    (hlast : u (Fin.last (h + 1)) = v (Fin.last (h + 1))) : u = v := by
  funext r
  refine Fin.lastCases hlast (fun s => ?_) r
  exact congrFun hprefix s

/-- All earlier fitted memberships are retained as trajectory conditions. -/
def historyPiece {α : Type*} (n M : ℕ → ℕ)
    (parent : (h : ℕ) → Fin (n (h + 1)) → Fin (n h))
    (piece : (h : ℕ) → Fin (n h) → Fin (M h) → Set α) :
    (h : ℕ) → Fin (n h) → VariableEntryHistory M h → Set α
  | 0, i, u => piece 0 i (u 0)
  | h + 1, i, u => piece (h + 1) i (u (Fin.last (h + 1))) ∩
      historyPiece n M parent piece h (parent h i) (historyPrefix u)

theorem historyPiece_subset_current {α : Type*} (n M : ℕ → ℕ)
    (parent : (h : ℕ) → Fin (n (h + 1)) → Fin (n h))
    (piece : (h : ℕ) → Fin (n h) → Fin (M h) → Set α)
    (h : ℕ) (i : Fin (n h)) (u : VariableEntryHistory M h) :
    historyPiece n M parent piece h i u ⊆ piece h i (u (Fin.last h)) := by
  cases h with
  | zero => exact subset_refl _
  | succ h => exact inter_subset_left

theorem historyPiece_subset_parent {α : Type*} (n M : ℕ → ℕ)
    (parent : (h : ℕ) → Fin (n (h + 1)) → Fin (n h))
    (piece : (h : ℕ) → Fin (n h) → Fin (M h) → Set α)
    (h : ℕ) (i : Fin (n (h + 1))) (u : VariableEntryHistory M (h + 1)) :
    historyPiece n M parent piece (h + 1) i u ⊆
      historyPiece n M parent piece h (parent h i) (historyPrefix u) :=
  inter_subset_right

theorem measurableSet_historyPiece {α : Type*} [MeasurableSpace α]
    (n M : ℕ → ℕ) (parent : (h : ℕ) → Fin (n (h + 1)) → Fin (n h))
    (piece : (h : ℕ) → Fin (n h) → Fin (M h) → Set α)
    (hmeas : ∀ h i u, MeasurableSet (piece h i u)) :
    ∀ h i u, MeasurableSet (historyPiece n M parent piece h i u) := by
  intro h
  induction h with
  | zero => exact fun i u => hmeas 0 i (u 0)
  | succ h ih =>
    exact fun i u => (hmeas (h + 1) i (u (Fin.last (h + 1)))).inter
      (ih (parent h i) (historyPrefix u))

/-- Distinct entry histories of one original label are disjoint. -/
theorem pairwiseDisjoint_historyPiece {α : Type*} (n M : ℕ → ℕ)
    (parent : (h : ℕ) → Fin (n (h + 1)) → Fin (n h))
    (piece : (h : ℕ) → Fin (n h) → Fin (M h) → Set α)
    (hdisj : ∀ h i, Pairwise (fun u v => Disjoint (piece h i u) (piece h i v))) :
    ∀ h i, Pairwise (fun u v => Disjoint (historyPiece n M parent piece h i u)
      (historyPiece n M parent piece h i v)) := by
  intro h
  induction h with
  | zero =>
    intro i u v huv
    apply hdisj 0 i
    intro heq
    apply huv
    funext r
    have hr : r = 0 := Fin.eq_zero r
    subst r
    exact heq
  | succ h ih =>
    intro i u v huv
    by_cases hlast : u (Fin.last (h + 1)) = v (Fin.last (h + 1))
    · have hp : historyPrefix u ≠ historyPrefix v := fun heq =>
        huv (entryHistory_ext heq hlast)
      exact (ih (parent h i) hp).mono inter_subset_right inter_subset_right
    · exact (hdisj (h + 1) i hlast).mono inter_subset_left inter_subset_left

/-- Refinement preserves same-block disjointness of the full assignments. -/
theorem historyPiece_disjoint_same_block {α J : Type*} (n M : ℕ → ℕ)
    (parent : (h : ℕ) → Fin (n (h + 1)) → Fin (n h))
    (piece : (h : ℕ) → Fin (n h) → Fin (M h) → Set α)
    (hpiece : ∀ h i, Pairwise (fun u v => Disjoint (piece h i u) (piece h i v)))
    (A : (h : ℕ) → Fin (n h) → Set α)
    (hsub : ∀ h i u, piece h i u ⊆ A h i)
    (j : (h : ℕ) → Fin (n h) → J)
    (hdisj : ∀ h i i', i ≠ i' → j h i = j h i' → Disjoint (A h i) (A h i'))
    (h : ℕ) (z z' : Fin (n h) × VariableEntryHistory M h) (hne : z ≠ z')
    (hblock : j h z.1 = j h z'.1) :
    Disjoint (historyPiece n M parent piece h z.1 z.2)
      (historyPiece n M parent piece h z'.1 z'.2) := by
  by_cases hi : z.1 = z'.1
  · have hu : z.2 ≠ z'.2 := fun heq => hne (Prod.ext hi heq)
    simpa only [hi] using pairwiseDisjoint_historyPiece n M parent piece hpiece h z.1 hu
  · exact (hdisj h z.1 z'.1 hi hblock).mono
      ((historyPiece_subset_current n M parent piece h z.1 z.2).trans (hsub h _ _))
      ((historyPiece_subset_current n M parent piece h z'.1 z'.2).trans (hsub h _ _))

/-- Original fitted-ancestor membership and simultaneous affine success
suffice for finite-history coverage. No nesting of the original fitted B sets
is assumed. -/
theorem historyPiece_covers_point {α : Type*} (n M : ℕ → ℕ)
    (parent : (h : ℕ) → Fin (n (h + 1)) → Fin (n h))
    (piece : (h : ℕ) → Fin (n h) → Fin (M h) → Set α)
    (B : (h : ℕ) → Fin (n h) → Set α)
    (J : (h : ℕ) → Fin (n h) → Set ℝ) (m : ℕ) (p : α × ℝ)
    (hsuccess : ∀ h ≤ m, ∀ i, p ∈ B h i ×ˢ J h i → ∃ u, p.1 ∈ piece h i u)
    (hparent : ∀ h < m, ∀ i, p ∈ B (h + 1) i ×ˢ J (h + 1) i →
      p ∈ B h (parent h i) ×ˢ J h (parent h i)) :
    ∀ h ≤ m, ∀ i, p ∈ B h i ×ˢ J h i →
      ∃ u, p ∈ historyPiece n M parent piece h i u ×ˢ J h i := by
  intro h
  induction h with
  | zero =>
    intro hm i hi
    obtain ⟨u, hu⟩ := hsuccess 0 hm i hi
    let hist : VariableEntryHistory M 0 := fun r => by
      have hr : r = 0 := Fin.eq_zero r
      subst r
      exact u
    exact ⟨hist, hu, hi.2⟩
  | succ h ih =>
    intro hm i hi
    obtain ⟨u, hu⟩ := hsuccess (h + 1) hm i hi
    obtain ⟨v, hv⟩ := ih (by omega) (parent h i) (hparent h (by omega) i hi)
    let hist : VariableEntryHistory M (h + 1) := Fin.lastCases u v
    have hlast : hist (Fin.last (h + 1)) = u := Fin.lastCases_last
    have hpref : historyPrefix hist = v := by
      funext r
      dsimp only [historyPrefix, hist]
      exact Fin.lastCases_castSucc r
    refine ⟨hist, ?_, hi.2⟩
    change p.1 ∈ piece (h + 1) i (hist (Fin.last (h + 1))) ∩
      historyPiece n M parent piece h (parent h i) (historyPrefix hist)
    rw [hlast, hpref]
    exact ⟨hu, hv.1⟩

end

end Submission.Obl.k4_contact_shifted_quadratic_candidates
