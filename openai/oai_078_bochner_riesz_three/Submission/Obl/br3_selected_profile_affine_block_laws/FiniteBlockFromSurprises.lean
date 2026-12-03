/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/FiniteBlockFromSurprises.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 4f318fa8331db569ae5f96df32cb75d5695cb7c0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/FiniteBlockFromSurprises.lean. All previous attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit da27b5af5206a058c799239a7ad1481cef0c0847.
Source: Submission/Obl/br3_transport_of_cap_bounds/FiniteBlockFromSurprises.lean.
Relocated into o080 PhysicalProfile; prior provenance retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.FiniteBlockFromPrefixes
import Submission.Obl.br3_selected_profile_affine_block_laws.RawObservationSurprise

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile.FiniteBlocks

open Finset
open Submission.Lib.BR3FiniteCore
open Submission.Lib.BR3PacketFinite.Information (fiberMass)
open scoped Classical

variable {np nl : ℕ}

theorem coordinate_surprise_mass_bounds (p : Fin np → Fin nl → ℝ)
    (hp : ∀ P θ, 0 ≤ p P θ) {ρ a η δ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (Q : Fin np → Fin nl → ℝ) (ω : Fin np × Fin nl) (hω : 0 < p ω.1 ω.2)
    (hbin : |rawObservationSurprise ρ (Function.uncurry p) Prod.snd
      (fun u => bin δ (Q u.1 u.2)) ω - a| ≤ η) :
    ρ ^ (a + η) * labelMarginal p ω.2 ≤ colMass p ω.2 (fun P => bin δ (Q P ω.2)) (bin δ (Q ω.1 ω.2)) ∧
      colMass p ω.2 (fun P => bin δ (Q P ω.2)) (bin δ (Q ω.1 ω.2)) ≤ ρ ^ (a - η) * labelMarginal p ω.2 := by
  have hb := rawObservationSurprise_mass_bounds (Function.uncurry p) (fun u => hp u.1 u.2)
    hρ hρ1 Prod.snd (fun u => bin δ (Q u.1 u.2)) ω hω hbin
  have hparent : fiberMass (Function.uncurry p) Prod.snd ω.2 = labelMarginal p ω.2 := by
    rw [← finiteCore_fiberIn_eq_information]
    exact fiberIn_label_table p ω.2
  have hjoint : fiberMass (Function.uncurry p) (fun u => (u.2, bin δ (Q u.1 u.2)))
      (ω.2, bin δ (Q ω.1 ω.2)) = colMass p ω.2 (fun P => bin δ (Q P ω.2)) (bin δ (Q ω.1 ω.2)) := by
    rw [← finiteCore_fiberIn_eq_information]
    exact fiberIn_coordinate_table p (fun P θ => bin δ (Q P θ)) ω.2 (bin δ (Q ω.1 ω.2))
  rw [hparent, hjoint] at hb
  exact hb

theorem parameter_surprise_mass_bounds (p : Fin np → Fin nl → ℝ)
    (hp : ∀ P θ, 0 ≤ p P θ) (hp1 : ∑ P, ∑ θ, p P θ = 1)
    {ρ a η δ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (parameter : Fin nl → ℝ) (ω : Fin np × Fin nl) (hω : 0 < p ω.1 ω.2)
    (hbin : |rawObservationSurprise ρ (Function.uncurry p) (fun _ => ())
      (fun u => bin δ (parameter u.2)) ω - a| ≤ η) :
    ρ ^ (a + η) ≤ fiberIn (labelMarginal p) univ (fun θ => bin δ (parameter θ)) (bin δ (parameter ω.2)) ∧
      fiberIn (labelMarginal p) univ (fun θ => bin δ (parameter θ)) (bin δ (parameter ω.2)) ≤ ρ ^ (a - η) := by
  have hb := rawObservationSurprise_mass_bounds (Function.uncurry p) (fun u => hp u.1 u.2)
    hρ hρ1 (fun _ => ()) (fun u => bin δ (parameter u.2)) ω hω hbin
  have hparent : fiberMass (Function.uncurry p) (fun _ => ()) () = 1 := by
    simpa only [Submission.Lib.BR3PacketFinite.Information.fiberMass, ite_true,
      Fintype.sum_prod_type, Function.uncurry_apply_pair] using hp1
  have hjoint : fiberMass (Function.uncurry p) (fun u => ((), bin δ (parameter u.2)))
      ((), bin δ (parameter ω.2)) =
      fiberIn (labelMarginal p) univ (fun θ => bin δ (parameter θ)) (bin δ (parameter ω.2)) := by
    have heq : fiberMass (Function.uncurry p) (fun u => ((), bin δ (parameter u.2)))
        ((), bin δ (parameter ω.2)) =
        fiberMass (Function.uncurry p) (fun u => bin δ (parameter u.2)) (bin δ (parameter ω.2)) := by
      unfold Submission.Lib.BR3PacketFinite.Information.fiberMass
      apply sum_congr rfl
      intro u _
      by_cases hb : bin δ (parameter u.2) = bin δ (parameter ω.2) <;>
        simp only [Prod.mk.injEq, hb, true_and, and_true, and_false, ite_true, ite_false]
    rw [heq, ← finiteCore_fiberIn_eq_information]
    exact fiberIn_label_observation_table p (fun θ => bin δ (parameter θ)) (bin δ (parameter ω.2))
  simpa only [hparent, hjoint, mul_one] using hb

lemma blockPrefixDepth_last {N : ℕ} (hN : 0 < N) : blockPrefixDepth N (Fin.last N) = 1 := by
  unfold blockPrefixDepth
  simp only [Fin.val_last]
  exact div_self (Nat.cast_ne_zero.mpr hN.ne')

lemma blockPrefixRadius_last (ρ : ℝ) {N : ℕ} (hN : 0 < N) :
    blockPrefixRadius ρ N (Fin.last N) = ρ := by
  rw [blockPrefixRadius, blockPrefixDepth_last hN, Real.rpow_one]

private lemma surprise_prefix_power {ρ : ℝ} (hρ : 0 < ρ) (N : ℕ) (k : Fin (N + 1)) (a η : ℝ) :
    ρ ^ (a * blockPrefixDepth N k - η) = ρ ^ (-η) * (blockPrefixRadius ρ N k) ^ a := by
  rw [blockPrefixRadius, ← Real.rpow_mul hρ.le, ← Real.rpow_add hρ]
  congr 1
  ring

/-- The actual sampled surprises of a finite fixed prefix menu supply
ALL original mass bands used by the finite BlockLaw factory. Integer
child alphabets are recoded internally, with no alphabet-size premise. -/
theorem originalBlockPrefixBands_of_surprises (p : Fin np → Fin nl → ℝ)
    (hp : ∀ P θ, 0 ≤ p P θ) (hp1 : ∑ P, ∑ θ, p P θ = 1)
    {ρ η : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) {N : ℕ} (hN : 0 < N)
    (Q : Fin np → Fin nl → Fin 4 → ℝ) (H : Finset (Fin np × Fin nl)) (rate : Fin 4 → ℝ)
    (parameter : Fin 2 → Fin nl → ℝ) (dimension : Fin 2 → ℝ)
    (hcoord : ∀ j k ω, ω ∈ H → 0 < p ω.1 ω.2 →
      |rawObservationSurprise ρ (Function.uncurry p) Prod.snd
        (fun u => bin (blockPrefixRadius ρ N k) (Q u.1 u.2 j)) ω - rate j * blockPrefixDepth N k| ≤ η)
    (hparameter : ∀ j k ω, ω ∈ H → 0 < p ω.1 ω.2 →
      |rawObservationSurprise ρ (Function.uncurry p) (fun _ => ())
        (fun u => bin (blockPrefixRadius ρ N k) (parameter j u.2)) ω - dimension j * blockPrefixDepth N k| ≤ η) :
    OriginalBlockPrefixBands p ρ Q H rate parameter dimension N (ρ ^ (-η)) η := by
  refine {
    coordinate_upper := ?_
    parameter_upper := ?_
    coordinate_lower := ?_ }
  · intro j k ω hH hω
    have hb := (coordinate_surprise_mass_bounds p hp hρ hρ1 (fun P θ => Q P θ j) ω hω
      (hcoord j k ω hH hω)).2
    rw [surprise_prefix_power hρ] at hb
    exact hb
  · intro j k ω hH hω
    have hb := (parameter_surprise_mass_bounds p hp hp1 hρ hρ1 (parameter j) ω hω
      (hparameter j k ω hH hω)).2
    rw [surprise_prefix_power hρ] at hb
    exact hb
  · intro j ω hH hω
    have hb := hcoord j (Fin.last N) ω hH hω
    rw [blockPrefixRadius_last ρ hN, blockPrefixDepth_last hN, mul_one] at hb
    exact (coordinate_surprise_mass_bounds p hp hρ hρ1 (fun P θ => Q P θ j) ω hω hb).1

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile.FiniteBlocks
