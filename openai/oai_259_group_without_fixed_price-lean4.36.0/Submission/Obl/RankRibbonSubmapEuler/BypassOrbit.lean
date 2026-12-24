import Mathlib

namespace Submission.Obl.RankRibbonSubmapEuler

open Equiv

variable {D : Type*}

/-- Bypassing a distinguished point compresses a first-return orbit segment and
preserves the avoidance of any subset of the remaining points. -/
theorem compress_orbit_removeNone (σ : Perm (Option D)) (S : Set D)
    (a b : D) (n : ℕ)
    (he : (σ ^ (n + 1)) (some a) = some b)
    (ha : ∀ j < n, (σ ^ (j + 1)) (some a) ∉ some '' S) :
    ∃ m : ℕ, (σ.removeNone ^ (m + 1)) a = b ∧
      ∀ j < m, (σ.removeNone ^ (j + 1)) a ∉ S := by
  classical
  induction n using Nat.strong_induction_on generalizing a b with
  | ind n ih =>
    have step (t : ℕ) : (σ ^ (t + 1)) (some a) = (σ ^ t) (σ (some a)) := by
      rw [pow_succ, Perm.mul_apply]
    cases hs : σ (some a) with
    | some c =>
      have hr : σ.removeNone a = c :=
        Option.some.inj ((σ.removeNone_some ⟨c, hs⟩).trans hs)
      cases n with
      | zero =>
        have hcb : c = b := by simpa [hs] using he
        exact ⟨0, by simpa [hr, hcb], by simp⟩
      | succ n =>
        have ht : (σ ^ (n + 1)) (some c) = some b := by
          simpa only [step, hs] using he
        have hav : ∀ j < n, (σ ^ (j + 1)) (some c) ∉ some '' S := by
          intro j hj
          have hh := ha (j + 1) (by omega)
          simpa only [step, hs] using hh
        obtain ⟨m, hm, hma⟩ := ih n (by omega) c b ht hav
        have hstart : c ∉ S := by
          intro hc
          apply ha 0 (by omega)
          exact ⟨c, hc, by simpa [hs]⟩
        refine ⟨m + 1, ?_, ?_⟩
        · simpa only [pow_succ, Perm.mul_apply, hr] using hm
        · intro j hj
          cases j with
          | zero => simpa only [Nat.zero_add, pow_one, hr] using hstart
          | succ j =>
            simpa only [pow_succ, Perm.mul_apply, hr] using hma j (by omega)
    | none =>
      have hnone : σ none ≠ none := by
        intro hn
        have h := σ.injective (hn.trans hs.symm)
        exact Option.some_ne_none a h.symm
      obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hnone
      have hr : σ.removeNone a = c := Option.some.inj ((σ.removeNone_none hs).trans hc)
      cases n with
      | zero => simp [hs] at he
      | succ n =>
        cases n with
        | zero =>
          have hcb : c = b := by simpa [pow_succ, Perm.mul_apply, hs, hc] using he
          exact ⟨0, by simpa [hr, hcb], by simp⟩
        | succ n =>
          have ht : (σ ^ (n + 1)) (some c) = some b := by
            simpa only [step, hs, pow_succ, Perm.mul_apply, hc] using he
          have hav : ∀ j < n, (σ ^ (j + 1)) (some c) ∉ some '' S := by
            intro j hj
            have hh := ha (j + 2) (by omega)
            simpa only [step, hs, pow_succ, Perm.mul_apply, hc] using hh
          obtain ⟨m, hm, hma⟩ := ih n (by omega) c b ht hav
          have hstart : c ∉ S := by
            intro hcs
            apply ha 1 (by omega)
            exact ⟨c, hcs, by simp [pow_succ, Perm.mul_apply, hs, hc]⟩
          refine ⟨m + 1, ?_, ?_⟩
          · simpa only [pow_succ, Perm.mul_apply, hr] using hm
          · intro j hj
            cases j with
            | zero => simpa only [Nat.zero_add, pow_one, hr] using hstart
            | succ j =>
              simpa only [pow_succ, Perm.mul_apply, hr] using hma j (by omega)

end Submission.Obl.RankRibbonSubmapEuler
