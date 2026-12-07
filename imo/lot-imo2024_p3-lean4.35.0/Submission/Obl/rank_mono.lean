import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.rank_mono`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.rank_mono`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/rank_mono/`
belong to this obligation.
-/

namespace Submission.Obl.rank_mono

/-- If `s < s'` are consecutive occurrences of `b`, then the occurrences of `b`
up to time `s'` are those up to time `s` together with `s'`. -/
private lemma filter_range_eq_insert {w : ℕ → ℕ} {b s s' : ℕ} (hss' : s < s')
    (hws : w s = b) (hws' : w s' = b)
    (hmid : ∀ u : ℕ, s < u → u < s' → w u ≠ b) :
    Finset.filter (fun i : ℕ => w i = b) (Finset.range (s' + 1)) =
      insert s' (Finset.filter (fun i : ℕ => w i = b) (Finset.range (s + 1))) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
  constructor
  · rintro ⟨hx, hxb⟩
    rcases lt_or_ge x (s + 1) with hxlt | hxge
    · exact Or.inr ⟨hxlt, hxb⟩
    · rcases lt_or_eq_of_le (show x ≤ s' by omega) with hxlt' | hxeq
      · exact absurd hxb (hmid x (by omega) hxlt')
      · exact Or.inl hxeq
  · rintro (hxeq | ⟨hxlt, hxb⟩)
    · exact ⟨by omega, hxeq ▸ hws'⟩
    · exact ⟨by omega, hxb⟩

/-- If `s < s'` are consecutive occurrences of `b`, the count of `b` grows by
exactly one from time `s` to time `s'`. -/
private lemma filter_card_step {w : ℕ → ℕ} {b s s' : ℕ} (hss' : s < s')
    (hws : w s = b) (hws' : w s' = b)
    (hmid : ∀ u : ℕ, s < u → u < s' → w u ≠ b) :
    (Finset.filter (fun i : ℕ => w i = b) (Finset.range (s' + 1))).card =
      (Finset.filter (fun i : ℕ => w i = b) (Finset.range (s + 1))).card + 1 := by
  have hfilter := filter_range_eq_insert hss' hws hws' hmid
  have hnot : s' ∉ Finset.filter (fun i : ℕ => w i = b) (Finset.range (s + 1)) := by
    intro hmem
    rw [Finset.mem_filter, Finset.mem_range] at hmem
    omega
  rw [hfilter, Finset.card_insert_of_notMem hnot]

end Submission.Obl.rank_mono

theorem Submission.rank_mono : ∀ (C : ℕ) (c w : ℕ → ℕ), 0 < C → (∀ m : ℕ, 0 < w m ∧ w m ≤ C) → (∀ m : ℕ, w (m + 1) = ((Finset.Icc 1 C).filter (fun j : ℕ => (Finset.filter (fun i : ℕ => w i = w m) (Finset.range (m + 1))).card + c (w m) ≤ (Finset.filter (fun i : ℕ => w i = j) (Finset.range (m + 1))).card + c j)).card) → (∀ (b s s' : ℕ), s < s' → w s = b → w s' = b → (∀ u : ℕ, s < u → u < s' → w u ≠ b) → ∀ (j : ℕ), 1 ≤ j → j ≤ C → (Finset.filter (fun i : ℕ => w i = b) (Finset.range (s + 1))).card + c b + 1 ≤ (Finset.filter (fun i : ℕ => w i = j) (Finset.range (s' + 1))).card + c j → (Finset.filter (fun i : ℕ => w i = b) (Finset.range (s + 1))).card + c b ≤ (Finset.filter (fun i : ℕ => w i = j) (Finset.range (s + 1))).card + c j) → ∀ (b s s' : ℕ), s < s' → w s = b → w s' = b → (∀ u : ℕ, s < u → u < s' → w u ≠ b) → w (s' + 1) ≤ w (s + 1) := by
  intro C c w hC hw hR hnj b s s' hss' hws hws' hmid
  -- the count of `b` grows by exactly one between the consecutive occurrences
  have hstep : (Finset.filter (fun i : ℕ => w i = b) (Finset.range (s' + 1))).card =
      (Finset.filter (fun i : ℕ => w i = b) (Finset.range (s + 1))).card + 1 :=
    Submission.Obl.rank_mono.filter_card_step hss' hws hws' hmid
  -- the level-`(e+1)` set at time `s'` is contained in the level-`e` set at time `s`
  have hsub : (Finset.Icc 1 C).filter (fun j : ℕ =>
        (Finset.filter (fun i : ℕ => w i = w s') (Finset.range (s' + 1))).card + c (w s') ≤
          (Finset.filter (fun i : ℕ => w i = j) (Finset.range (s' + 1))).card + c j)
      ⊆ (Finset.Icc 1 C).filter (fun j : ℕ =>
        (Finset.filter (fun i : ℕ => w i = w s) (Finset.range (s + 1))).card + c (w s) ≤
          (Finset.filter (fun i : ℕ => w i = j) (Finset.range (s + 1))).card + c j) := by
    intro j hj
    rw [Finset.mem_filter] at hj ⊢
    obtain ⟨hjI, hjle⟩ := hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hjI).1
    have hjC : j ≤ C := (Finset.mem_Icc.mp hjI).2
    -- rewrite the count at `s'` of `w s' = b` as the count of `b` at `s`, plus one
    have hcount_s' : (Finset.filter (fun i : ℕ => w i = w s') (Finset.range (s' + 1))).card =
        (Finset.filter (fun i : ℕ => w i = b) (Finset.range (s' + 1))).card :=
      congrArg Finset.card (Finset.filter_congr (fun i _ => by rw [hws']))
    have hjle' : (Finset.filter (fun i : ℕ => w i = b) (Finset.range (s + 1))).card + c b + 1 ≤
        (Finset.filter (fun i : ℕ => w i = j) (Finset.range (s' + 1))).card + c j := by
      rw [hcount_s'] at hjle
      rw [hstep, hws'] at hjle
      omega
    have hconcl : (Finset.filter (fun i : ℕ => w i = b) (Finset.range (s + 1))).card + c b ≤
        (Finset.filter (fun i : ℕ => w i = j) (Finset.range (s + 1))).card + c j :=
      hnj b s s' hss' hws hws' hmid j hj1 hjC hjle'
    refine ⟨hjI, ?_⟩
    have hcount_s : (Finset.filter (fun i : ℕ => w i = w s) (Finset.range (s + 1))).card =
        (Finset.filter (fun i : ℕ => w i = b) (Finset.range (s + 1))).card :=
      congrArg Finset.card (Finset.filter_congr (fun i _ => by rw [hws]))
    rw [hcount_s, hws]
    exact hconcl
  rw [hR s', hR s]
  exact Finset.card_le_card hsub
