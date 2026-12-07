/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/FiniteBlockPrefixCaps.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit d0db9c033091c297f2c2d84711a88e0052aebd62.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/FiniteBlockPrefixCaps.lean. Written in this workspace; all nested original attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 1b85da7461792b52846f51f5ea9054f641124932.
Source: Submission/Obl/br3_transport_of_cap_bounds/FiniteBlockPrefixCaps.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.FiniteBlockCore
import Submission.Obl.br3_selected_profile_affine_block_laws.FiniteCoreUpperTransfer
import Submission.Obl.br3_selected_profile_affine_block_laws.FiniteScaleMenus

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile.FiniteBlocks

open Finset
open Submission.Lib.BR3FiniteCore
open scoped Classical

namespace FiniteBlockCore

variable {np nl : ℕ} {p : Fin np → Fin nl → ℝ} {ρ v δ : ℝ}
  {Q : Fin np → Fin nl → Fin 4 → ℝ} {H : Finset (Fin np × Fin nl)}

noncomputable def law (R : FiniteBlockCore p ρ Q H v δ) : Fin np → Fin nl → ℝ :=
  normalizedPairCoreLaw p R.retained

lemma mass_pos (R : FiniteBlockCore p ρ Q H v δ) : 0 < setMass (Function.uncurry p) R.retained := by
  linarith only [R.mass_half]

lemma law_nonneg (R : FiniteBlockCore p ρ Q H v δ) (hp : ∀ P θ, 0 ≤ p P θ) :
    ∀ P θ, 0 ≤ R.law P θ := normalizedPairCoreLaw_nonneg hp R.retained R.mass_pos

lemma law_total (R : FiniteBlockCore p ρ Q H v δ) : ∑ P, ∑ θ, R.law P θ = 1 :=
  normalizedPairCoreLaw_total p R.retained R.mass_pos

lemma law_pos_iff (R : FiniteBlockCore p ρ Q H v δ) (P : Fin np) (θ : Fin nl) :
    0 < R.law P θ ↔ (P, θ) ∈ R.retained ∧ 0 < p P θ := by
  unfold law normalizedPairCoreLaw finiteCoreNormalizedLaw
  rw [div_pos_iff_of_pos_right R.mass_pos]
  by_cases h : (P, θ) ∈ R.retained <;> simp only [h, ite_true, ite_false, true_and, false_and,
    lt_self_iff_false, Function.uncurry_apply_pair]

lemma original_label_pos (R : FiniteBlockCore p ρ Q H v δ) (hp : ∀ P θ, 0 ≤ p P θ)
    (θ : Fin nl) (hθ : 0 < labelMarginal R.law θ) : 0 < labelMarginal p θ := by
  rw [← fiberIn_label_table] at hθ
  obtain ⟨ω, _, hωθ, hωp⟩ := exists_of_fiberIn_pos hθ
  have hpω := ((R.law_pos_iff ω.1 ω.2).mp hωp).2
  have h := Submission.Lib.BR3PacketFinite.Information.fiber_mass_pos (Function.uncurry p)
    (fun ω => hp ω.1 ω.2) Prod.snd ω hpω
  rw [← finiteCore_fiberIn_eq_information, hωθ, fiberIn_label_table] at h
  exact h

/-- All coordinate-prefix upper bounds transfer using ONLY the actual
label floor. Every child is compared with the original law on H. -/
theorem coordinate_prefix_upper (R : FiniteBlockCore p ρ Q H v δ)
    (hp : ∀ P θ, 0 ≤ p P θ) (hδ : 0 < δ) {u : ℝ} (hu : 0 ≤ u)
    (F : Fin np → Fin nl → ℤ)
    (hallowed : ∀ ω ∈ H, 0 < p ω.1 ω.2 →
      colMass p ω.2 (fun P => F P ω.2) (F ω.1 ω.2) ≤ u * labelMarginal p ω.2)
    (θ : Fin nl) (b : ℤ) :
    colMass R.law θ (fun P => F P θ) b ≤ (u / δ) * labelMarginal R.law θ := by
  have hfloor : ∀ t, fiberIn (Function.uncurry p) R.retained Prod.snd t = 0 ∨
      δ * fiberIn (Function.uncurry p) univ Prod.snd t ≤
        fiberIn (Function.uncurry p) R.retained Prod.snd t := by
    intro t
    simpa only [fiberIn_label_table] using R.label_floor t
  have hsource : ∀ ω ∈ H, 0 < Function.uncurry p ω →
      fiberIn (Function.uncurry p) univ (fun ω => (ω.2, F ω.1 ω.2)) (ω.2, F ω.1 ω.2) ≤
        u * fiberIn (Function.uncurry p) univ Prod.snd ω.2 := by
    intro ω hω hpos
    simpa only [fiberIn_coordinate_table, fiberIn_label_table] using hallowed ω hω hpos
  have h := finiteCoreNormalizedLaw_conditional_upper (Function.uncurry p)
    (fun ω => hp ω.1 ω.2) R.retained H R.subset R.mass_pos
    (fun ω => (ω.2, F ω.1 ω.2)) Prod.fst hδ hu hfloor hsource (θ, b)
  change fiberIn (Function.uncurry R.law) univ (fun ω => (ω.2, F ω.1 ω.2)) (θ, b) ≤
    (u / δ) * fiberIn (Function.uncurry R.law) univ Prod.snd θ at h
  simpa only [fiberIn_coordinate_table, fiberIn_label_table] using h

/-- Unconditional label-prefix upper bounds cost at most two because
this same final core has mass at least one half. -/
theorem parameter_prefix_upper (R : FiniteBlockCore p ρ Q H v δ)
    (hp : ∀ P θ, 0 ≤ p P θ) {u : ℝ} (hu : 0 ≤ u) (F : Fin nl → ℤ)
    (hallowed : ∀ ω ∈ H, 0 < p ω.1 ω.2 →
      fiberIn (labelMarginal p) univ F (F ω.2) ≤ u) (b : ℤ) :
    fiberIn (labelMarginal R.law) univ F b ≤ 2 * u := by
  have hsource : ∀ ω ∈ H, 0 < Function.uncurry p ω →
      fiberIn (Function.uncurry p) univ (fun ω => F ω.2) (F ω.2) ≤ u := by
    intro ω hω hpos
    simpa only [fiberIn_label_observation_table] using hallowed ω hω hpos
  have h := finiteCoreNormalizedLaw_unconditional_upper (Function.uncurry p)
    (fun ω => hp ω.1 ω.2) R.retained H R.subset R.mass_half (fun ω => F ω.2) hu hsource b
  change fiberIn (Function.uncurry R.law) univ (fun ω => F ω.2) b ≤ _ at h
  simpa only [fiberIn_label_observation_table] using h

/-- Coordinate cell bounds on a fixed finite scale menu control every
interval in the unit range, for every positive or null label column. -/
theorem coordinate_interval_upper {I : Type*} [Fintype I]
    (R : FiniteBlockCore p ρ Q H v δ) (hp : ∀ P θ, 0 ≤ p P θ) (hδ : 0 < δ) (hρ : 0 < ρ)
    (radius : I → ℝ) (hradius : ∀ k, 0 < radius k) {A C a : ℝ}
    (hA : 0 ≤ A) (hC : 1 ≤ C) (ha : 0 ≤ a) (ha1 : a ≤ 1) (j : Fin 4)
    (hcover : ∀ ℓ, ρ ≤ ℓ → ℓ ≤ 1 → ∃ k, ℓ ≤ radius k ∧ radius k ≤ C * ℓ)
    (hallowed : ∀ k ω, ω ∈ H → 0 < p ω.1 ω.2 →
      colMass p ω.2 (fun P => bin (radius k) (Q P ω.2 j)) (bin (radius k) (Q ω.1 ω.2 j)) ≤
        A * (radius k) ^ a * labelMarginal p ω.2)
    (θ : Fin nl) (z ℓ : ℝ) (hρℓ : ρ ≤ ℓ) (hℓ1 : ℓ ≤ 1) :
    (∑ P ∈ univ.filter (fun P => |Q P θ j - z| ≤ ℓ), R.law P θ) ≤
      3 * (A / δ) * C * ℓ ^ a * labelMarginal R.law θ := by
  have hprefix (k : I) (b : ℤ) :
      fiberIn (fun P => R.law P θ) univ (fun P => ⌊Q P θ j / radius k⌋) b ≤
        (A / δ) * (radius k) ^ a * labelMarginal R.law θ := by
    have h := R.coordinate_prefix_upper hp hδ (mul_nonneg hA (Real.rpow_nonneg (hradius k).le a))
      (fun P θ => bin (radius k) (Q P θ j)) (hallowed k) θ b
    change colMass R.law θ (fun P => bin (radius k) (Q P θ j)) b ≤ _
    convert h using 1 <;> ring
  exact interval_mass_le_of_prefix_bounds (fun P => R.law P θ) (fun P => R.law_nonneg hp P θ)
    (fun P => Q P θ j) radius hρ hC (div_nonneg hA hδ.le) ha ha1
    (labelMarginal_nonneg (R.law_nonneg hp) θ) hcover hprefix z ℓ hρℓ hℓ1

/-- The same finite menu controls a parameter marginal, with only the
constant-two cost of normalizing the common core. -/
theorem parameter_interval_upper {I : Type*} [Fintype I]
    (R : FiniteBlockCore p ρ Q H v δ) (hp : ∀ P θ, 0 ≤ p P θ) (hρ : 0 < ρ)
    (radius : I → ℝ) (hradius : ∀ k, 0 < radius k) {A C a : ℝ}
    (hA : 0 ≤ A) (hC : 1 ≤ C) (ha : 0 ≤ a) (ha1 : a ≤ 1) (parameter : Fin nl → ℝ)
    (hcover : ∀ ℓ, ρ ≤ ℓ → ℓ ≤ 1 → ∃ k, ℓ ≤ radius k ∧ radius k ≤ C * ℓ)
    (hallowed : ∀ k ω, ω ∈ H → 0 < p ω.1 ω.2 →
      fiberIn (labelMarginal p) univ (fun θ => bin (radius k) (parameter θ))
        (bin (radius k) (parameter ω.2)) ≤ A * (radius k) ^ a)
    (z ℓ : ℝ) (hρℓ : ρ ≤ ℓ) (hℓ1 : ℓ ≤ 1) :
    (∑ θ ∈ univ.filter (fun θ => |parameter θ - z| ≤ ℓ), labelMarginal R.law θ) ≤
      6 * A * C * ℓ ^ a := by
  have hprefix (k : I) (b : ℤ) :
      fiberIn (labelMarginal R.law) univ (fun θ => ⌊parameter θ / radius k⌋) b ≤
        (2 * A) * (radius k) ^ a * 1 := by
    have h := R.parameter_prefix_upper hp (mul_nonneg hA (Real.rpow_nonneg (hradius k).le a))
      (fun θ => bin (radius k) (parameter θ)) (hallowed k) b
    change fiberIn (labelMarginal R.law) univ (fun θ => bin (radius k) (parameter θ)) b ≤ _
    calc
      _ ≤ 2 * (A * (radius k) ^ a) := h
      _ = _ := by ring
  have h := interval_mass_le_of_prefix_bounds (labelMarginal R.law) (labelMarginal_nonneg (R.law_nonneg hp))
    parameter radius hρ hC (mul_nonneg (by norm_num) hA) ha ha1 (by norm_num : (0 : ℝ) ≤ 1)
    hcover hprefix z ℓ hρℓ hℓ1
  change setMass (labelMarginal R.law) (univ.filter (fun θ => |parameter θ - z| ≤ ℓ)) ≤ _
  calc
    _ ≤ 3 * (2 * A) * C * ℓ ^ a * 1 := h
    _ = _ := by ring

/-- Original lower masses on the allowed event bound the number of
occupied full-precision coordinate bins in the retained law. No marginal
floor or inverse coarse-cell mass enters this support estimate. -/
theorem support_bound (R : FiniteBlockCore p ρ Q H v δ)
    (hp : ∀ P θ, 0 ≤ p P θ) (hρ : 0 < ρ) {a κ : ℝ} (j : Fin 4)
    (hallowed : ∀ ω ∈ H, 0 < p ω.1 ω.2 →
      ρ ^ (a + κ) * labelMarginal p ω.2 ≤
        colMass p ω.2 (fun P => bin ρ (Q P ω.2 j)) (bin ρ (Q ω.1 ω.2 j)))
    (θ : Fin nl) (hθ : 0 < labelMarginal R.law θ) :
    (((univ.filter (fun P => 0 < R.law P θ)).image (fun P => bin ρ (Q P θ j))).card : ℝ) ≤
      ρ ^ (-a - κ) := by
  let B := (univ.filter (fun P => 0 < R.law P θ)).image (fun P => bin ρ (Q P θ j))
  have hlam := R.original_label_pos hp θ hθ
  have hlower : ∀ b ∈ B, ρ ^ (a + κ) * labelMarginal p θ ≤
      colMass p θ (fun P => bin ρ (Q P θ j)) b := by
    intro b hb
    obtain ⟨P, hP, rfl⟩ := mem_image.mp hb
    obtain ⟨hPA, hpPA⟩ := (R.law_pos_iff P θ).mp (mem_filter.mp hP).2
    exact hallowed (P, θ) (R.subset hPA) hpPA
  have hsub : B ⊆ univ.image (fun P => bin ρ (Q P θ j)) := image_subset_image (filter_subset _ _)
  have hsum : (∑ b ∈ B, colMass p θ (fun P => bin ρ (Q P θ j)) b) ≤ labelMarginal p θ := by
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun b _ _ => colMass_nonneg hp θ _ b)).trans_eq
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

end FiniteBlockCore
end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile.FiniteBlocks
