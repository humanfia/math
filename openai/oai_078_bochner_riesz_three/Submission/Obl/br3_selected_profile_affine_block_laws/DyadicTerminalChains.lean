/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/DyadicTerminalChains.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit d0db9c033091c297f2c2d84711a88e0052aebd62.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/DyadicTerminalChains.lean. Written in this workspace; all nested original attributions retained below.
Relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.DyadicDensity

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Filter Topology

def terminalDyadicIndex : DyadicTimeIndex := ⟨0, Fin.last (dyadicMenuSize 0)⟩

theorem terminalDyadicIndex_time : dyadicIndexTime terminalDyadicIndex = 1 := by
  exact dyadicMenuTime_last 0

theorem terminalDyadicIndex_observation (n : ℕ) :
    dyadicObservationIndex terminalDyadicIndex n = Fin.last (dyadicMenuSize n) := by
  apply Fin.ext
  simp [dyadicObservationIndex, terminalDyadicIndex, dyadicMenuEmbed, dyadicMenuSize]

/-- Every fixed dyadic time can be joined to the ACTUAL terminal index
by a fixed finite chain with arbitrarily short adjacent time increments.
The endpoint identities are identities of indices, not only of limits. -/
theorem exists_dyadic_chain_to_terminal (q : DyadicTimeIndex)
    (hq : dyadicIndexTime q < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, 0 < k ∧ ∃ Q : Fin (k + 1) → DyadicTimeIndex,
      StrictMono (fun j => dyadicIndexTime (Q j)) ∧ Q 0 = q ∧
      Q (Fin.last k) = terminalDyadicIndex ∧
      ∀ j : Fin k, dyadicIndexTime (Q j.succ) - dyadicIndexTime (Q j.castSucc) < ε := by
  classical
  obtain ⟨N, hNε, hNq⟩ := ((dyadic_spacing_tendsto.eventually (gt_mem_nhds hε)).and
    (eventually_ge_atTop q.1)).exists
  let first := dyadicMenuEmbed hNq q.2
  have hfirst : dyadicMenuTime N first = dyadicIndexTime q := dyadicMenuTime_embed hNq q.2
  have hfirstlt : first.val < dyadicMenuSize N := by
    have hh : dyadicMenuTime N first < dyadicMenuTime N (Fin.last (dyadicMenuSize N)) := by
      rw [dyadicMenuTime_last, hfirst]
      exact hq
    exact (dyadicMenuTime_strictMono N).lt_iff_lt.mp hh
  let k := dyadicMenuSize N - first.val
  have hk : 0 < k := Nat.sub_pos_iff_lt.mpr hfirstlt
  let F : Fin (k + 1) → DyadicTimeIndex := fun j =>
    ⟨N, ⟨first.val + j.val, by dsimp only [k] at j ⊢; omega⟩⟩
  have hF0 : dyadicIndexTime (F 0) = dyadicIndexTime q := by
    change dyadicMenuTime N ⟨first.val + 0, _⟩ = _
    convert hfirst using 1
  have hFlast : dyadicIndexTime (F (Fin.last k)) = 1 := by
    have heq : first.val + k = dyadicMenuSize N := by dsimp only [k]; omega
    change dyadicMenuTime N ⟨first.val + k, _⟩ = _
    convert dyadicMenuTime_last N using 1
    apply congrArg (dyadicMenuTime N)
    apply Fin.ext
    exact heq
  have hFmono : StrictMono (fun j => dyadicIndexTime (F j)) := by
    intro i j hij
    apply dyadicMenuTime_strictMono N
    change first.val + i.val < first.val + j.val
    exact Nat.add_lt_add_left hij first.val
  have hstep (j : Fin k) : dyadicIndexTime (F j.succ) - dyadicIndexTime (F j.castSucc) < ε := by
    calc
      _ = 1 / (2 : ℝ) ^ N := by
        dsimp only [F, dyadicIndexTime, dyadicMenuTime]
        simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one,
          dyadicMenu_card, Nat.cast_pow, Nat.cast_ofNat]
        ring
      _ < ε := hNε
  let Q := Function.update (Function.update F 0 q) (Fin.last k) terminalDyadicIndex
  have hne : (0 : Fin (k + 1)) ≠ Fin.last k := by
    intro hh
    have hv := congrArg Fin.val hh
    simp only [Fin.val_zero, Fin.val_last] at hv
    omega
  have htimes (j : Fin (k + 1)) : dyadicIndexTime (Q j) = dyadicIndexTime (F j) := by
    by_cases hjlast : j = Fin.last k
    · subst j
      simp only [Q, Function.update_self, terminalDyadicIndex_time, hFlast]
    by_cases hj0 : j = 0
    · subst j
      simp only [Q, Function.update_of_ne hne, Function.update_self, hF0]
    · simp only [Q, Function.update_of_ne hjlast, Function.update_of_ne hj0]
  refine ⟨k, hk, Q, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    change dyadicIndexTime (Q i) < dyadicIndexTime (Q j)
    rw [htimes i, htimes j]
    exact hFmono hij
  · simp only [Q, Function.update_of_ne hne, Function.update_self]
  · exact Function.update_self _ _ _
  · intro j
    rw [htimes, htimes]
    exact hstep j

end Submission.Obl.br3_selected_profile_affine_block_laws
