/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/FiniteCorePrefixBounds.lean.
Relocated to o210 by x0839; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 0211b4b5bccfbde80fb73c6ea0561f61f94ebdfa.
Source: Submission/Obl/br3_transport_of_cap_bounds/FiniteCorePrefixBounds.lean. All previous attributions retained below.
Relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.FiniteCorePrefixRatios

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset
open Submission.Lib.BR3FiniteCore
open scoped Classical

variable {Ω S T : Type*} [Fintype Ω] [DecidableEq S] [DecidableEq T]

/-- A finite collection of children of one parent has total ORIGINAL
mass at most that parent's mass. The child alphabet need not be finite. -/
theorem finiteCore_children_mass_le (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (FB : Ω → T) (g : T → S) (a : S) (B : Finset T) (hB : ∀ b ∈ B, g b = a) :
    (∑ b ∈ B, fiberIn p univ FB b) ≤ fiberIn p univ (fun ω => g (FB ω)) a := by
  rw [← finiteCore_pullback_mass]
  unfold setMass fiberIn
  apply sum_le_sum_of_subset_of_nonneg _ (fun ω _ _ => hp ω)
  intro ω hω
  simp only [mem_filter] at hω ⊢
  exact ⟨hω.1, hB (FB ω) hω.2⟩

/-- Surprises are only required on the allowed event. Each retained
positive child has a witness there, so the original child lower bounds
already control the retained support, with NO marginal-floor factor. -/
theorem finiteCore_retained_child_count
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (A H : Finset Ω) (hAH : A ⊆ H)
    (FB : Ω → T) (g : T → S) {l : ℝ}
    (hlower : ∀ ω ∈ H, 0 < p ω → l * fiberIn p univ (fun ω => g (FB ω)) (g (FB ω)) ≤
      fiberIn p univ FB (FB ω))
    (a : S) (ha : 0 < fiberIn p A (fun ω => g (FB ω)) a)
    (B : Finset T) (hB : ∀ b ∈ B, g b = a ∧ 0 < fiberIn p A FB b) :
    (B.card : ℝ) * l ≤ 1 := by
  have hparent : 0 < fiberIn p univ (fun ω => g (FB ω)) a :=
    ha.trans_le (fiberIn_mono hp (subset_univ A) _ _)
  have hsum : (B.card : ℝ) * l * fiberIn p univ (fun ω => g (FB ω)) a ≤
      ∑ b ∈ B, fiberIn p univ FB b := by
    calc
      _ = ∑ b ∈ B, l * fiberIn p univ (fun ω => g (FB ω)) a := by
        rw [sum_const, nsmul_eq_mul]
        ring
      _ ≤ _ := by
        apply sum_le_sum
        intro b hb
        obtain ⟨ω, hωA, hωb, hωp⟩ := exists_of_fiberIn_pos (hB b hb).2
        have h := hlower ω (hAH hωA) hωp
        simpa only [hωb, (hB b hb).1] using h
  have hle := hsum.trans (finiteCore_children_mass_le p hp FB g a B (fun b hb => (hB b hb).1))
  exact (mul_le_mul_iff_left₀ hparent).mp (by simpa only [one_mul] using hle)

/-- Original conditional child bounds on the allowed event transfer to
normalized retained conditional probabilities through simultaneous floors. -/
theorem finiteCoreNormalizedLaw_child_bounds
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (A H : Finset Ω) (hAH : A ⊆ H)
    (hM : 0 < setMass p A) (FB : Ω → T) (g : T → S) {δ l u : ℝ}
    (hδ : 0 < δ)
    (hfloorA : ∀ a, fiberIn p A (fun ω => g (FB ω)) a = 0 ∨
      δ * fiberIn p univ (fun ω => g (FB ω)) a ≤ fiberIn p A (fun ω => g (FB ω)) a)
    (hfloorB : ∀ b, fiberIn p A FB b = 0 ∨ δ * fiberIn p univ FB b ≤ fiberIn p A FB b)
    (hallowed : ∀ ω ∈ H, 0 < p ω →
      l ≤ fiberIn p univ FB (FB ω) / fiberIn p univ (fun ω => g (FB ω)) (g (FB ω)) ∧
      fiberIn p univ FB (FB ω) / fiberIn p univ (fun ω => g (FB ω)) (g (FB ω)) ≤ u)
    (b : T) (hb : 0 < fiberIn p A FB b) :
    δ * l ≤ fiberIn (finiteCoreNormalizedLaw p A) univ FB b /
        fiberIn (finiteCoreNormalizedLaw p A) univ (fun ω => g (FB ω)) (g b) ∧
      fiberIn (finiteCoreNormalizedLaw p A) univ FB b /
        fiberIn (finiteCoreNormalizedLaw p A) univ (fun ω => g (FB ω)) (g b) ≤ δ⁻¹ * u := by
  obtain ⟨ω, hωA, hωb, hωp⟩ := exists_of_fiberIn_pos hb
  have hbds := hallowed ω (hAH hωA) hωp
  rw [hωb] at hbds
  obtain ⟨hlo, hhi⟩ := finiteCoreNormalizedLaw_prefix_ratio p hp A hM FB g hδ hfloorA hfloorB b hb
  exact ⟨(mul_le_mul_of_nonneg_left hbds.1 hδ.le).trans hlo,
    hhi.trans (mul_le_mul_of_nonneg_left hbds.2 (inv_nonneg.mpr hδ.le))⟩

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
