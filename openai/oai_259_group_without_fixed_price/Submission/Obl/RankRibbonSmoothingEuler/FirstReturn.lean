import Submission.Obl.RankRibbonSmoothingEuler.Hypermap
import Submission.Obl.RankRibbonSubmapEuler.BypassOrbit

set_option autoImplicit false

namespace Submission.Obl.RankRibbonSmoothingEuler

open Equiv

variable {A I : Type*}

/-- Removing an unretained distinguished point preserves an exact first-return map. -/
theorem firstReturn_removeNone (σ : Perm (Option A)) (e : I ↪ A) (θ : Perm I)
    (h : ∀ i, ∃ m : ℕ, 0 < m ∧ (σ ^ m) (some (e i)) = some (e (θ i)) ∧
      ∀ t : ℕ, 0 < t → t < m → ¬ ∃ j, some (e j) = (σ ^ t) (some (e i))) :
    ∀ i, ∃ m : ℕ, 0 < m ∧ (σ.removeNone ^ m) (e i) = e (θ i) ∧
      ∀ t : ℕ, 0 < t → t < m → ¬ ∃ j, e j = (σ.removeNone ^ t) (e i) := by
  intro i
  obtain ⟨m, hm, he, ha⟩ := h i
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  have avoid : ∀ j < n, (σ ^ (j + 1)) (some (e i)) ∉ some '' Set.range e := by
    intro j hj ⟨x, ⟨k, hk⟩, hx⟩
    exact ha (j + 1) (by omega) (by omega) ⟨k, (congrArg some hk).trans hx⟩
  obtain ⟨k, hk, hav⟩ := Submission.Obl.RankRibbonSubmapEuler.compress_orbit_removeNone
    σ (Set.range e) (e i) (e (θ i)) n he avoid
  refine ⟨k + 1, by omega, hk, ?_⟩
  intro t ht htk hj
  obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  exact hav u (by omega) hj

end Submission.Obl.RankRibbonSmoothingEuler
