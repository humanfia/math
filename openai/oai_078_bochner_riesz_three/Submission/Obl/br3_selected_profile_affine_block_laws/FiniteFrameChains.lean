/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/FiniteFrameChains.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit d0db9c033091c297f2c2d84711a88e0052aebd62.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/FiniteFrameChains.lean. Written in this workspace; all nested original attributions retained below.
Relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.AngleChains

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology

/- The finite-to-natural chain adapter follows the construction in this LOT tree,
o134/x0483 6828efc7086ce6b31582ecb65ae76b1edce06341, DyadicChainMinimality.lean. -/
theorem fin_chain_angle_event_tendsto_zero {Ω : ℕ → Type*} [∀ l, Fintype (Ω l)]
    {k : ℕ} {d ν : ℝ} (ρ : ℕ → ℝ) (hρ : ∀ l, 0 < ρ l)
    (hρlim : Tendsto ρ atTop (𝓝 0)) (hν : 0 < ν)
    (p : ∀ l, Ω l → ℝ) (hp : ∀ l ω, 0 ≤ p l ω)
    (frame : ∀ l, Fin (k + 1) → Ω l → ℂ)
    (hunit : ∀ l ω, 0 < p l ω → ∀ j, ‖frame l j ω‖ = 1)
    (hpair : ∀ j : Fin k, Tendsto (fun l => ∑ ω,
      if (ρ l) ^ (d + ν) ≤ |(frame l j.succ ω * star (frame l j.castSucc ω)).im|
      then p l ω else 0) atTop (𝓝 0)) :
    Tendsto (fun l => ∑ ω,
      if (ρ l) ^ d ≤ |(frame l (Fin.last k) ω * star (frame l 0 ω)).im|
      then p l ω else 0) atTop (𝓝 0) := by
  let node : ℕ → Fin (k + 1) := fun v => ⟨min v k, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hnode0 : node 0 = 0 := by apply Fin.ext; simp [node]
  have hnodek : node k = Fin.last k := by apply Fin.ext; simp [node]
  have hnodej (j : Fin k) : node j.val = j.castSucc := by
    apply Fin.ext
    simp only [node, Fin.val_mk, Fin.val_castSucc, min_eq_left (Nat.le_of_lt j.isLt)]
  have hnodej' (j : Fin k) : node (j.val + 1) = j.succ := by
    apply Fin.ext
    simp only [node, Fin.val_mk, Fin.val_succ, min_eq_left (Nat.succ_le_of_lt j.isLt)]
  let frames := fun l v => frame l (node v)
  have hpairs (v : ℕ) (hv : v ∈ range k) : Tendsto (fun l => ∑ ω,
      if (ρ l) ^ (d + ν) ≤ |(frames l (v + 1) ω * star (frames l v ω)).im|
      then p l ω else 0) atTop (𝓝 0) := by
    let j : Fin k := ⟨v, mem_range.mp hv⟩
    have hj : node v = j.castSucc := hnodej j
    have hj' : node (v + 1) = j.succ := hnodej' j
    dsimp only [frames]
    simpa only [hj, hj'] using hpair j
  have hh := finite_chain_angle_event_tendsto_zero k ρ hρ hρlim hν p hp frames
    (fun l ω hω v _ => hunit l ω hω (node v)) hpairs
  simpa only [frames, hnode0, hnodek] using hh

end Submission.Obl.br3_selected_profile_affine_block_laws
