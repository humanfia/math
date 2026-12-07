/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/FiniteCoreUpperTransfer.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit d0db9c033091c297f2c2d84711a88e0052aebd62.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/FiniteCoreUpperTransfer.lean. Written in this workspace; all nested original attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 3bbce5cd8932204e7691f3a4f7847bd12acee9b6.
Source: Submission/Obl/br3_transport_of_cap_bounds/FiniteCoreUpperTransfer.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.NormalizedFiniteCore

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset
open Submission.Lib.BR3FiniteCore
open scoped Classical

variable {Ω S T : Type*} [Fintype Ω] [DecidableEq S] [DecidableEq T]

/-- Upper conditional cell bounds need only a floor on their parent.
The child upper bound is charged to the original law on the allowed event. -/
theorem finiteCoreNormalizedLaw_conditional_upper
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (A H : Finset Ω) (hAH : A ⊆ H)
    (hM : 0 < setMass p A) (FB : Ω → T) (g : T → S) {δ u : ℝ} (hδ : 0 < δ) (hu : 0 ≤ u)
    (hfloor : ∀ a, fiberIn p A (fun ω => g (FB ω)) a = 0 ∨
      δ * fiberIn p univ (fun ω => g (FB ω)) a ≤ fiberIn p A (fun ω => g (FB ω)) a)
    (hallowed : ∀ ω ∈ H, 0 < p ω → fiberIn p univ FB (FB ω) ≤
      u * fiberIn p univ (fun ω => g (FB ω)) (g (FB ω))) (b : T) :
    fiberIn (finiteCoreNormalizedLaw p A) univ FB b ≤
      (u / δ) * fiberIn (finiteCoreNormalizedLaw p A) univ (fun ω => g (FB ω)) (g b) := by
  simp_rw [finiteCoreNormalizedLaw_fiber]
  by_cases hpos : 0 < fiberIn p A FB b
  · obtain ⟨ω, hωA, hωb, hωp⟩ := exists_of_fiberIn_pos hpos
    have hsource := hallowed ω (hAH hωA) hωp
    rw [hωb] at hsource
    have hcoarse : 0 < fiberIn p A (fun ω => g (FB ω)) (g b) :=
      hpos.trans_le (fiberIn_le_fiberIn_comp hp A FB g b)
    have hf := (hfloor (g b)).resolve_left hcoarse.ne'
    have hret := (fiberIn_mono hp (subset_univ A) FB b).trans hsource
    have hmul : δ * fiberIn p A FB b ≤ u * fiberIn p A (fun ω => g (FB ω)) (g b) := by
      calc
        _ ≤ δ * (u * fiberIn p univ (fun ω => g (FB ω)) (g b)) :=
          mul_le_mul_of_nonneg_left hret hδ.le
        _ = u * (δ * fiberIn p univ (fun ω => g (FB ω)) (g b)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hf hu
    have hbound : fiberIn p A FB b ≤ (u / δ) * fiberIn p A (fun ω => g (FB ω)) (g b) := by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hδ).mpr
      simpa only [mul_comm] using hmul
    calc
      _ ≤ ((u / δ) * fiberIn p A (fun ω => g (FB ω)) (g b)) / setMass p A :=
        div_le_div_of_nonneg_right hbound hM.le
      _ = _ := by ring
  · have hzero : fiberIn p A FB b = 0 := le_antisymm (le_of_not_gt hpos) (fiberIn_nonneg hp _ _ _)
    rw [hzero, zero_div]
    exact mul_nonneg (div_nonneg hu hδ.le) (div_nonneg (fiberIn_nonneg hp _ _ _) hM.le)

/-- When at least half the law is retained, original unconditional cell
upper bounds cost at most two after normalization. -/
theorem finiteCoreNormalizedLaw_unconditional_upper
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (A H : Finset Ω) (hAH : A ⊆ H)
    (hM : 1 / 2 ≤ setMass p A) (F : Ω → S) {u : ℝ} (hu : 0 ≤ u)
    (hallowed : ∀ ω ∈ H, 0 < p ω → fiberIn p univ F (F ω) ≤ u) (b : S) :
    fiberIn (finiteCoreNormalizedLaw p A) univ F b ≤ 2 * u := by
  rw [finiteCoreNormalizedLaw_fiber]
  have hMpos : 0 < setMass p A := by linarith only [hM]
  by_cases hpos : 0 < fiberIn p A F b
  · obtain ⟨ω, hωA, hωb, hωp⟩ := exists_of_fiberIn_pos hpos
    have hsource := hallowed ω (hAH hωA) hωp
    rw [hωb] at hsource
    have hret := (fiberIn_mono hp (subset_univ A) F b).trans hsource
    apply (div_le_iff₀ hMpos).mpr
    nlinarith [mul_nonneg hu (show 0 ≤ 2 * setMass p A - 1 by linarith only [hM])]
  · have hzero : fiberIn p A F b = 0 := le_antisymm (le_of_not_gt hpos) (fiberIn_nonneg hp _ _ _)
    rw [hzero, zero_div]
    positivity

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
