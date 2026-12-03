/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/FiniteCorePrefixRatios.lean.
Relocated to o210 by x0839; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 0211b4b5bccfbde80fb73c6ea0561f61f94ebdfa.
Source: Submission/Obl/br3_transport_of_cap_bounds/FiniteCorePrefixRatios.lean. All previous attributions retained below.
Relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.NormalizedFiniteCore

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset
open Submission.Lib.BR3FiniteCore
open scoped Classical

/-- All normalized conditional prefix probabilities on retained children
remain between `delta` and `delta⁻¹` times their ORIGINAL conditional
probabilities. The overall retained mass cancels exactly. -/
theorem finiteCoreNormalizedLaw_prefix_ratio
    {Ω S T : Type*} [Fintype Ω] [DecidableEq S] [DecidableEq T]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (A : Finset Ω) (hM : 0 < setMass p A)
    (FB : Ω → T) (g : T → S) {δ : ℝ} (hδ : 0 < δ)
    (hfloorA : ∀ a, fiberIn p A (fun ω => g (FB ω)) a = 0 ∨
      δ * fiberIn p univ (fun ω => g (FB ω)) a ≤ fiberIn p A (fun ω => g (FB ω)) a)
    (hfloorB : ∀ b, fiberIn p A FB b = 0 ∨ δ * fiberIn p univ FB b ≤ fiberIn p A FB b)
    (b : T) (hb : 0 < fiberIn p A FB b) :
    δ * (fiberIn p univ FB b / fiberIn p univ (fun ω => g (FB ω)) (g b)) ≤
      fiberIn (finiteCoreNormalizedLaw p A) univ FB b /
        fiberIn (finiteCoreNormalizedLaw p A) univ (fun ω => g (FB ω)) (g b) ∧
    fiberIn (finiteCoreNormalizedLaw p A) univ FB b /
        fiberIn (finiteCoreNormalizedLaw p A) univ (fun ω => g (FB ω)) (g b) ≤
      δ⁻¹ * (fiberIn p univ FB b / fiberIn p univ (fun ω => g (FB ω)) (g b)) := by
  have hcoarse : 0 < fiberIn p A (fun ω => g (FB ω)) (g b) :=
    hb.trans_le (fiberIn_le_fiberIn_comp hp A FB g b)
  have horig : 0 < fiberIn p univ (fun ω => g (FB ω)) (g b) :=
    hcoarse.trans_le (fiberIn_mono hp (subset_univ A) _ _)
  obtain ⟨hlo, hhi⟩ := prefix_ratio_of_floors hp univ A (subset_univ A) FB g hδ hfloorA hfloorB b hb
  simp_rw [finiteCoreNormalizedLaw_fiber, div_div_div_cancel_right₀ hM.ne']
  constructor
  · rw [← mul_div_assoc]
    apply (div_le_div_iff₀ horig hcoarse).mpr
    simpa only [mul_assoc] using hlo
  · rw [inv_mul_eq_div, div_div]
    apply (div_le_div_iff₀ hcoarse (mul_pos horig hδ)).mpr
    nlinarith only [hhi]

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
