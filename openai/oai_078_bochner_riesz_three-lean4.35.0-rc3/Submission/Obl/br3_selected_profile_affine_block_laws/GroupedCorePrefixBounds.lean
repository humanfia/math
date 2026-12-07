/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/GroupedCorePrefixBounds.lean.
Relocated to o210 by x0839; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 0211b4b5bccfbde80fb73c6ea0561f61f94ebdfa.
Source: Submission/Obl/br3_transport_of_cap_bounds/GroupedCorePrefixBounds.lean. All previous attributions retained below.
Relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.FiniteGroupedBlockCore
import Submission.Obl.br3_selected_profile_affine_block_laws.FiniteCoreUpperTransfer
import Submission.Obl.br3_selected_profile_affine_block_laws.FiniteCorePrefixBounds

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile.FiniteBlocks.FiniteGroupedBlockCore

open Finset
open Submission.Lib.BR3FiniteCore
open scoped Classical

variable {np nl k : ℕ} {S ι : Type} [DecidableEq S] [Fintype ι]
  {V : ι → Type} [∀ i, DecidableEq (V i)]
  {p : Fin np → Fin nl → ℝ} {C : Fin k → (Fin np × Fin nl) → S}
  {F : ∀ i, (Fin np × Fin nl) → V i} {H : Finset (Fin np × Fin nl)} {v δ : ℝ}

noncomputable def law (R : FiniteGroupedBlockCore p C F H v δ) : Fin np → Fin nl → ℝ :=
  normalizedPairCoreLaw p R.retained

lemma mass_pos (R : FiniteGroupedBlockCore p C F H v δ) :
    0 < setMass (Function.uncurry p) R.retained := by linarith only [R.mass_half]

lemma law_nonneg (R : FiniteGroupedBlockCore p C F H v δ) (hp : ∀ P θ, 0 ≤ p P θ) :
    ∀ P θ, 0 ≤ R.law P θ := normalizedPairCoreLaw_nonneg hp R.retained R.mass_pos

lemma law_total (R : FiniteGroupedBlockCore p C F H v δ) : ∑ P, ∑ θ, R.law P θ = 1 :=
  normalizedPairCoreLaw_total p R.retained R.mass_pos

lemma law_pos_iff (R : FiniteGroupedBlockCore p C F H v δ) (P : Fin np) (θ : Fin nl) :
    0 < R.law P θ ↔ (P, θ) ∈ R.retained ∧ 0 < p P θ := by
  unfold law normalizedPairCoreLaw finiteCoreNormalizedLaw
  rw [div_pos_iff_of_pos_right R.mass_pos]
  by_cases h : (P, θ) ∈ R.retained <;>
    simp only [h, ite_true, ite_false, true_and, false_and, lt_self_iff_false, Function.uncurry_apply_pair]

/-- The original label is positive on every positive retained column. -/
lemma original_label_pos (R : FiniteGroupedBlockCore p C F H v δ) (hp : ∀ P θ, 0 ≤ p P θ)
    (θ : Fin nl) (hθ : 0 < labelMarginal R.law θ) : 0 < labelMarginal p θ := by
  rw [← fiberIn_label_table] at hθ
  obtain ⟨ω, _, hωθ, hωp⟩ := exists_of_fiberIn_pos hθ
  have hpω := ((R.law_pos_iff ω.1 ω.2).mp hωp).2
  have h := Submission.Lib.BR3PacketFinite.Information.fiber_mass_pos (Function.uncurry p)
    (fun ω => hp ω.1 ω.2) Prod.snd ω hpω
  rw [← finiteCore_fiberIn_eq_information, hωθ, fiberIn_label_table] at h
  exact h

/-- Any joint coordinate-prefix upper bound transfers with only the
label floor; its raw alphabet may be infinite or vector valued. -/
theorem coordinate_prefix_upper {T : Type*} [DecidableEq T]
    (R : FiniteGroupedBlockCore p C F H v δ) (hp : ∀ P θ, 0 ≤ p P θ)
    (hδ : 0 < δ) {u : ℝ} (hu : 0 ≤ u) (G : Fin np → Fin nl → T)
    (hallowed : ∀ ω ∈ H, 0 < p ω.1 ω.2 →
      colMass p ω.2 (fun P => G P ω.2) (G ω.1 ω.2) ≤ u * labelMarginal p ω.2)
    (θ : Fin nl) (b : T) :
    colMass R.law θ (fun P => G P θ) b ≤ (u / δ) * labelMarginal R.law θ := by
  have hfloor : ∀ t, fiberIn (Function.uncurry p) R.retained Prod.snd t = 0 ∨
      δ * fiberIn (Function.uncurry p) univ Prod.snd t ≤
        fiberIn (Function.uncurry p) R.retained Prod.snd t := by
    intro t
    simpa only [fiberIn_label_table] using R.label_floor t
  have hsource : ∀ ω ∈ H, 0 < Function.uncurry p ω →
      fiberIn (Function.uncurry p) univ (fun ω => (ω.2, G ω.1 ω.2)) (ω.2, G ω.1 ω.2) ≤
        u * fiberIn (Function.uncurry p) univ Prod.snd ω.2 := by
    intro ω hω hpos
    simpa only [fiberIn_coordinate_table, fiberIn_label_table] using hallowed ω hω hpos
  have h := finiteCoreNormalizedLaw_conditional_upper (Function.uncurry p)
    (fun ω => hp ω.1 ω.2) R.retained H R.subset R.mass_pos
    (fun ω => (ω.2, G ω.1 ω.2)) Prod.fst hδ hu hfloor hsource (θ, b)
  change fiberIn (Function.uncurry R.law) univ (fun ω => (ω.2, G ω.1 ω.2)) (θ, b) ≤
    (u / δ) * fiberIn (Function.uncurry R.law) univ Prod.snd θ at h
  simpa only [fiberIn_coordinate_table, fiberIn_label_table] using h

theorem parameter_prefix_upper {T : Type*} [DecidableEq T]
    (R : FiniteGroupedBlockCore p C F H v δ) (hp : ∀ P θ, 0 ≤ p P θ)
    {u : ℝ} (hu : 0 ≤ u) (G : Fin nl → T)
    (hallowed : ∀ ω ∈ H, 0 < p ω.1 ω.2 →
      fiberIn (labelMarginal p) univ G (G ω.2) ≤ u) (b : T) :
    fiberIn (labelMarginal R.law) univ G b ≤ 2 * u := by
  have hsource : ∀ ω ∈ H, 0 < Function.uncurry p ω →
      fiberIn (Function.uncurry p) univ (fun ω => G ω.2) (G ω.2) ≤ u := by
    intro ω hω hpos
    simpa only [fiberIn_label_observation_table] using hallowed ω hω hpos
  have h := finiteCoreNormalizedLaw_unconditional_upper (Function.uncurry p)
    (fun ω => hp ω.1 ω.2) R.retained H R.subset R.mass_half (fun ω => G ω.2) hu hsource b
  change fiberIn (Function.uncurry R.law) univ (fun ω => G ω.2) b ≤ _ at h
  simpa only [fiberIn_label_observation_table] using h

/-- Simultaneous tested prefix floors give original-to-retained
conditional probability ratios on this SAME group-product law. -/
theorem tested_prefix_ratio (R : FiniteGroupedBlockCore p C F H v δ)
    (hp : ∀ P θ, 0 ≤ p P θ) (hδ : 0 < δ) (i j : ι) (decode : V j → V i)
    (hfactor : ∀ ω, F i ω = decode (F j ω)) (b : V j)
    (hb : 0 < fiberIn (Function.uncurry p) R.retained (F j) b) :
    δ * (fiberIn (Function.uncurry p) univ (F j) b /
      fiberIn (Function.uncurry p) univ (F i) (decode b)) ≤
        fiberIn (Function.uncurry R.law) univ (F j) b /
          fiberIn (Function.uncurry R.law) univ (F i) (decode b) ∧
    fiberIn (Function.uncurry R.law) univ (F j) b /
      fiberIn (Function.uncurry R.law) univ (F i) (decode b) ≤
        δ⁻¹ * (fiberIn (Function.uncurry p) univ (F j) b /
          fiberIn (Function.uncurry p) univ (F i) (decode b)) := by
  have heq : (fun ω => decode (F j ω)) = F i := funext (fun ω => (hfactor ω).symm)
  have hfloor : ∀ a, fiberIn (Function.uncurry p) R.retained (fun ω => decode (F j ω)) a = 0 ∨
      δ * fiberIn (Function.uncurry p) univ (fun ω => decode (F j ω)) a ≤
        fiberIn (Function.uncurry p) R.retained (fun ω => decode (F j ω)) a := by
    simpa only [heq] using R.prefix_floor i
  have h := finiteCoreNormalizedLaw_prefix_ratio (Function.uncurry p) (fun ω => hp ω.1 ω.2)
    R.retained R.mass_pos (F j) decode hδ hfloor (R.prefix_floor j) b hb
  change δ * (fiberIn (Function.uncurry p) univ (F j) b /
      fiberIn (Function.uncurry p) univ (fun ω => decode (F j ω)) (decode b)) ≤
        fiberIn (Function.uncurry R.law) univ (F j) b /
          fiberIn (Function.uncurry R.law) univ (fun ω => decode (F j ω)) (decode b) ∧
    fiberIn (Function.uncurry R.law) univ (F j) b /
      fiberIn (Function.uncurry R.law) univ (fun ω => decode (F j ω)) (decode b) ≤
        δ⁻¹ * (fiberIn (Function.uncurry p) univ (F j) b /
          fiberIn (Function.uncurry p) univ (fun ω => decode (F j ω)) (decode b)) at h
  simpa only [heq] using h

/-- Joint group support counts use ORIGINAL lower masses, with no extra
inverse floor or inverse original coarse-cell probability. -/
theorem support_bound {T : Type*} [DecidableEq T]
    (R : FiniteGroupedBlockCore p C F H v δ) (hp : ∀ P θ, 0 ≤ p P θ)
    {ρ a κ : ℝ} (hρ : 0 < ρ) (G : Fin np → Fin nl → T)
    (hallowed : ∀ ω ∈ H, 0 < p ω.1 ω.2 →
      ρ ^ (a + κ) * labelMarginal p ω.2 ≤ colMass p ω.2 (fun P => G P ω.2) (G ω.1 ω.2))
    (θ : Fin nl) (hθ : 0 < labelMarginal R.law θ) :
    (((univ.filter (fun P => 0 < R.law P θ)).image (fun P => G P θ)).card : ℝ) ≤
      ρ ^ (-a - κ) := by
  let B := (univ.filter (fun P => 0 < R.law P θ)).image (fun P => G P θ)
  have hlam := R.original_label_pos hp θ hθ
  have hlower : ∀ b ∈ B, ρ ^ (a + κ) * labelMarginal p θ ≤ colMass p θ (fun P => G P θ) b := by
    intro b hb
    obtain ⟨P, hP, rfl⟩ := mem_image.mp hb
    obtain ⟨hPA, hpPA⟩ := (R.law_pos_iff P θ).mp (mem_filter.mp hP).2
    exact hallowed (P, θ) (R.subset hPA) hpPA
  have hsub : B ⊆ univ.image (fun P => G P θ) := image_subset_image (filter_subset _ _)
  have hsum : (∑ b ∈ B, colMass p θ (fun P => G P θ) b) ≤ labelMarginal p θ :=
    (sum_le_sum_of_subset_of_nonneg hsub (fun b _ _ => colMass_nonneg hp θ _ b)).trans_eq
      (sum_colMass_image p θ _)
  have hcard : (B.card : ℝ) * ρ ^ (a + κ) ≤ 1 := by
    have h := (sum_le_sum (fun b hb => hlower b hb)).trans hsum
    simp only [sum_const, nsmul_eq_mul] at h
    exact (mul_le_mul_iff_left₀ hlam).mp (by simpa only [one_mul, mul_assoc] using h)
  have hdiv : (B.card : ℝ) ≤ 1 / ρ ^ (a + κ) := (le_div_iff₀ (Real.rpow_pos_of_pos hρ _)).mpr hcard
  have heq : 1 / ρ ^ (a + κ) = ρ ^ (-a - κ) := by
    rw [one_div, ← Real.rpow_neg hρ.le]
    congr 1
    ring
  simpa only [heq] using hdiv

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile.FiniteBlocks.FiniteGroupedBlockCore
