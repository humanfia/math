/-
Written by session x0839 for o210, from the supplied paper (Section 7, "One finite
affine-block law", Lemma 7.2 and the bounds (rate-one-label-product),
(rate-parameter-bounds), (rate-coordinate-support), (rate-joint-child-mass)) and
Mathlib, on top of the finite grouped core of this tree (`FiniteGroupedBlockCore`,
`GroupedCorePrefixBounds`, relocated from o134/x0483, written there by x0145).

The exact finite law of o210's frozen block-law family, at one precision `ρ` and one
loss `κ`, is built from one original finite pair law, its two small divergences, and
original surprise bands on a common event of mass at least `3/4`:
* grouped coordinate bands (upper and lower) at a fixed mesh of depths,
* time and normal parameter upper bands at the same mesh,
* when the middle clocks are tied, conditional upper bands between the dyadic
  squares of the label pair at the mesh levels.
Grouped products use the finite grouped core; caps and support counts at every scale
come from the mesh with loss `ρ^(-1/N)`; dyadic caps at every pair of levels come
from the mesh levels.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.GroupedCorePrefixBounds
import Submission.Obl.br3_selected_profile_affine_block_laws.FrozenBlockTools
import Submission.Obl.br3_selected_profile_affine_block_laws.BlockInterface

namespace Submission.Obl.br3_selected_profile_affine_block_laws.FrozenBlocks

open Finset
open Submission.Lib.BR3FiniteCore
open Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
open Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile.FiniteBlocks

open scoped Classical

/-- The grouped full-precision bin codes of the frozen shear. -/
noncomputable def frozenGroupCode {np nl n : ℕ} (r : Fin 4 → Fin n) (ρ : ℝ)
    (y : Fin np → Fin 4 → ℝ) (g e : Fin nl → ℝ) : Fin n → (Fin np × Fin nl) → (Fin 4 → ℤ) :=
  fun i ω => groupBins r i ρ (frozenShear (y ω.1) (g ω.2) (e ω.2))

/-- The dyadic squares of the label pair at the mesh levels. -/
noncomputable def frozenSquareCode {np nl : ℕ} (ρ : ℝ) (N : ℕ) (g e : Fin nl → ℝ) :
    Fin (N + 1) → (Fin np × Fin nl) → ℤ × ℤ :=
  fun k ω => dyadicSquare (meshLevel ρ N k) (g ω.2) (e ω.2)

/-- Original surprise bands of the frozen block law on a common event `H`. -/
structure FrozenBlockBands {np nl n : ℕ} (p : Fin np → Fin nl → ℝ) (ρ : ℝ)
    (y : Fin np → Fin 4 → ℝ) (g e : Fin nl → ℝ) (H : Finset (Fin np × Fin nl))
    (r : Fin 4 → Fin n) (A : Fin n → ℝ) (s σ : ℝ) (N : ℕ) (K η : ℝ) : Prop where
  group_upper : ∀ (i : Fin n) (k : Fin (N + 1)) (ω : Fin np × Fin nl), ω ∈ H → 0 < p ω.1 ω.2 →
    colMass p ω.2 (fun P => groupBins r i (blockPrefixRadius ρ N k) (frozenShear (y P) (g ω.2) (e ω.2)))
        (groupBins r i (blockPrefixRadius ρ N k) (frozenShear (y ω.1) (g ω.2) (e ω.2))) ≤
      K * blockPrefixRadius ρ N k ^ A i * labelMarginal p ω.2
  group_lower : ∀ (i : Fin n) (k : Fin (N + 1)) (ω : Fin np × Fin nl), ω ∈ H → 0 < p ω.1 ω.2 →
    ρ ^ η * blockPrefixRadius ρ N k ^ A i * labelMarginal p ω.2 ≤
      colMass p ω.2 (fun P => groupBins r i (blockPrefixRadius ρ N k) (frozenShear (y P) (g ω.2) (e ω.2)))
        (groupBins r i (blockPrefixRadius ρ N k) (frozenShear (y ω.1) (g ω.2) (e ω.2)))
  time_upper : ∀ (k : Fin (N + 1)) (ω : Fin np × Fin nl), ω ∈ H → 0 < p ω.1 ω.2 →
    fiberIn (labelMarginal p) univ (fun θ => bin (blockPrefixRadius ρ N k) (g θ))
        (bin (blockPrefixRadius ρ N k) (g ω.2)) ≤ K * blockPrefixRadius ρ N k ^ s
  normal_upper : ∀ (k : Fin (N + 1)) (ω : Fin np × Fin nl), ω ∈ H → 0 < p ω.1 ω.2 →
    fiberIn (labelMarginal p) univ (fun θ => bin (blockPrefixRadius ρ N k) (e θ))
        (bin (blockPrefixRadius ρ N k) (e ω.2)) ≤ K * blockPrefixRadius ρ N k ^ σ
  tied_upper : r 1 = r 2 → ∀ (k₀ k₁ : Fin (N + 1)), k₀ ≤ k₁ →
    ∀ ω : Fin np × Fin nl, ω ∈ H → 0 < p ω.1 ω.2 →
      fiberIn (labelMarginal p) univ (fun θ => dyadicSquare (meshLevel ρ N k₁) (g θ) (e θ))
          (dyadicSquare (meshLevel ρ N k₁) (g ω.2) (e ω.2)) ≤
        K * ρ ^ (s * (blockPrefixDepth N k₁ - blockPrefixDepth N k₀)) *
          fiberIn (labelMarginal p) univ (fun θ => dyadicSquare (meshLevel ρ N k₀) (g θ) (e θ))
            (dyadicSquare (meshLevel ρ N k₀) (g ω.2) (e ω.2))

/-! ### Numerical facts -/

theorem rpow_neg_le_rpow_neg {ρ a b : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (h : a ≤ b) :
    ρ ^ (-a) ≤ ρ ^ (-b) :=
  Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (neg_le_neg h)

theorem one_le_rpow_neg {ρ a : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (ha : 0 ≤ a) : 1 ≤ ρ ^ (-a) :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1.le (neg_nonpos.mpr ha)

theorem exp_eta_log {ρ η : ℝ} (hρ : 0 < ρ) : Real.exp (η * Real.log (1 / ρ)) = ρ ^ (-η) := by
  rw [Real.rpow_def_of_pos hρ, one_div, Real.log_inv]
  congr 1
  ring

/-- A mesh radius at most `ρ^(-1/N)` times `ℓ`, raised to an exponent in `[0,4]`. -/
theorem radius_rpow_le {ρ η ℓ R a : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) {N : ℕ} (hN : 0 < N)
    (hNη : 1 / (N : ℝ) ≤ η) (hℓ : 0 < ℓ) (hR : R ≤ ρ ^ (-(1 / (N : ℝ))) * ℓ) (hR0 : 0 < R)
    (ha : 0 ≤ a) (ha4 : a ≤ 4) :
    R ^ a ≤ ρ ^ (-(4 * η)) * ℓ ^ a := by
  have hstretch0 : 0 ≤ ρ ^ (-(1 / (N : ℝ))) := Real.rpow_nonneg hρ.le _
  calc R ^ a ≤ (ρ ^ (-(1 / (N : ℝ))) * ℓ) ^ a := Real.rpow_le_rpow hR0.le hR ha
    _ = (ρ ^ (-(1 / (N : ℝ)))) ^ a * ℓ ^ a := Real.mul_rpow hstretch0 hℓ.le
    _ = ρ ^ (-(a * (1 / (N : ℝ)))) * ℓ ^ a := by
        rw [← Real.rpow_mul hρ.le]
        congr 2
        ring
    _ ≤ ρ ^ (-(4 * η)) * ℓ ^ a := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hℓ.le _)
        apply rpow_neg_le_rpow_neg hρ hρ1
        have h1 : 0 ≤ 1 / (N : ℝ) := by positivity
        nlinarith only [ha, ha4, hNη, h1]

/-- The reciprocal form of `radius_rpow_le`, for a mesh radius below `ℓ`. -/
theorem radius_rpow_neg_le {ρ η ℓ R a : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) {N : ℕ} (hN : 0 < N)
    (hNη : 1 / (N : ℝ) ≤ η) (hℓ : 0 < ℓ) (hR : ℓ ≤ ρ ^ (-(1 / (N : ℝ))) * R) (hR0 : 0 < R)
    (ha : 0 ≤ a) (ha4 : a ≤ 4) :
    R ^ (-a) ≤ ρ ^ (-(4 * η)) * ℓ ^ (-a) := by
  have hpos : 0 < ρ ^ (1 / (N : ℝ)) := Real.rpow_pos_of_pos hρ _
  have hinv : ρ ^ (1 / (N : ℝ)) * ρ ^ (-(1 / (N : ℝ))) = 1 := by
    rw [← Real.rpow_add hρ, add_neg_cancel, Real.rpow_zero]
  have hlow : ρ ^ (1 / (N : ℝ)) * ℓ ≤ R := by
    calc ρ ^ (1 / (N : ℝ)) * ℓ ≤ ρ ^ (1 / (N : ℝ)) * (ρ ^ (-(1 / (N : ℝ))) * R) :=
          mul_le_mul_of_nonneg_left hR hpos.le
      _ = R := by rw [← mul_assoc, hinv, one_mul]
  have hlow0 : 0 < ρ ^ (1 / (N : ℝ)) * ℓ := mul_pos hpos hℓ
  calc R ^ (-a) ≤ (ρ ^ (1 / (N : ℝ)) * ℓ) ^ (-a) :=
        Real.rpow_le_rpow_of_nonpos hlow0 hlow (neg_nonpos.mpr ha)
    _ = (ρ ^ (1 / (N : ℝ))) ^ (-a) * ℓ ^ (-a) := Real.mul_rpow hpos.le hℓ.le
    _ = ρ ^ (-(a * (1 / (N : ℝ)))) * ℓ ^ (-a) := by
        rw [← Real.rpow_mul hρ.le]
        congr 2
        ring
    _ ≤ ρ ^ (-(4 * η)) * ℓ ^ (-a) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hℓ.le _)
        apply rpow_neg_le_rpow_neg hρ hρ1
        have h1 : 0 ≤ 1 / (N : ℝ) := by positivity
        nlinarith only [ha, ha4, hNη, h1]

/-! ### Rewriting the frozen sums -/

theorem groupBins_family_eq_iff {n : ℕ} (r : Fin 4 → Fin n) (ρ : ℝ) (x : Fin 4 → ℝ)
    (t : Fin 4 → ℤ) :
    (fun i => groupBins r i ρ x) = (fun i j => if r j = i then t j else 0) ↔
      ∀ j, ⌊x j / ρ⌋ = t j := by
  constructor
  · intro h j
    have h' := congrFun (congrFun h (r j)) j
    simpa only [groupBins, ite_true] using h'
  · intro h
    funext i j
    by_cases hj : r j = i
    · simp only [groupBins, hj, ite_true]
      exact h j
    · simp only [groupBins, hj, ite_false]

theorem groupBins_eq_iff {n : ℕ} (r : Fin 4 → Fin n) (i : Fin n) (ρ : ℝ) (x : Fin 4 → ℝ)
    (t : Fin 4 → ℤ) :
    groupBins r i ρ x = (fun j => if r j = i then t j else 0) ↔
      ∀ j, r j = i → ⌊x j / ρ⌋ = t j := by
  constructor
  · intro h j hj
    have h' := congrFun h j
    simpa only [groupBins, hj, ite_true] using h'
  · intro h
    funext j
    by_cases hj : r j = i
    · simp only [groupBins, hj, ite_true]
      exact h j hj
    · simp only [groupBins, hj, ite_false]

/-! ### Parameter caps at every scale -/

/-- Interval caps of one label parameter at every scale from parameter bands at the
mesh, through the core with no inverse floor. -/
theorem parameter_caps {np nl k : ℕ} {S ι : Type} [DecidableEq S] [Fintype ι]
    {V : ι → Type} [∀ i, DecidableEq (V i)]
    {p : Fin np → Fin nl → ℝ} {C : Fin k → (Fin np × Fin nl) → S}
    {F : ∀ i, (Fin np × Fin nl) → V i} {H : Finset (Fin np × Fin nl)} {v δ : ℝ}
    (R : FiniteGroupedBlockCore p C F H v δ) (hp : ∀ P θ, 0 ≤ p P θ)
    {ρ η κ d : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (hη : 0 < η) (hκ : 3 * η ≤ κ)
    (h6 : 6 ≤ ρ ^ (-η)) {N : ℕ} (hN : 0 < N) (hNη : 1 / (N : ℝ) ≤ η)
    (hd : 0 ≤ d) (hd1 : d ≤ 1) (par : Fin nl → ℝ)
    (hband : ∀ (k : Fin (N + 1)) (ω : Fin np × Fin nl), ω ∈ H → 0 < p ω.1 ω.2 →
      fiberIn (labelMarginal p) univ (fun θ => bin (blockPrefixRadius ρ N k) (par θ))
        (bin (blockPrefixRadius ρ N k) (par ω.2)) ≤ ρ ^ (-η) * blockPrefixRadius ρ N k ^ d)
    (t ℓ : ℝ) (hρℓ : ρ ≤ ℓ) :
    ∑ θ ∈ univ.filter (fun θ => |par θ - t| ≤ ℓ), labelMarginal R.law θ ≤ ρ ^ (-κ) * ℓ ^ d := by
  have hν : ∀ θ, 0 ≤ labelMarginal R.law θ := labelMarginal_nonneg (R.law_nonneg hp)
  have hℓ : 0 < ℓ := hρ.trans_le hρℓ
  have hκ1 : 1 ≤ ρ ^ (-κ) := one_le_rpow_neg hρ hρ1 (by linarith only [hη, hκ])
  by_cases hℓ1 : ℓ ≤ 1
  · obtain ⟨k₀, hk₁, hk₂⟩ := blockPrefixRadius_cover hρ hρ1 hN hρℓ hℓ1
    set Rr := blockPrefixRadius ρ N k₀ with hRr
    have hRr0 : 0 < Rr := blockPrefixRadius_pos hρ N k₀
    have hsum := sum_le_sum_fibers (univ.filter (fun θ => |par θ - t| ≤ ℓ)) univ
      (subset_univ _) (labelMarginal R.law) hν (fun θ => bin Rr (par θ)) (lineBins Rr t)
      (fun θ hθ => floor_mem_lineBins hRr0 hk₁ (mem_filter.mp hθ).2)
    have hbin : ∀ b ∈ lineBins Rr t,
        ∑ θ ∈ univ.filter (fun θ => bin Rr (par θ) = b), labelMarginal R.law θ ≤
          2 * (ρ ^ (-η) * Rr ^ d) := by
      intro b _
      exact R.parameter_prefix_upper hp (by positivity) (fun θ => bin Rr (par θ))
        (fun ω hω hpos => hband k₀ ω hω hpos) b
    have hcard := card_lineBins_le Rr t
    have hRd : Rr ^ d ≤ ρ ^ (-(4 * η)) * ℓ ^ d := by
      have h := radius_rpow_le hρ hρ1 hN hNη hℓ hk₂ hRr0 hd (by linarith only [hd1])
      exact h
    calc ∑ θ ∈ univ.filter (fun θ => |par θ - t| ≤ ℓ), labelMarginal R.law θ
        ≤ ∑ b ∈ lineBins Rr t, 2 * (ρ ^ (-η) * Rr ^ d) := hsum.trans (sum_le_sum hbin)
      _ = (lineBins Rr t).card * (2 * (ρ ^ (-η) * Rr ^ d)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ 3 * (2 * (ρ ^ (-η) * Rr ^ d)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast hcard
      _ ≤ ρ ^ (-κ) * ℓ ^ d := by
          -- 6 ρ^{-η} R^d ≤ ρ^{-η} ρ^{-η} R^d with R^d ≤ ρ^{-d/N} ℓ^d ≤ ρ^{-η} ℓ^d
          have hRd' : Rr ^ d ≤ ρ ^ (-η) * ℓ ^ d := by
            have hstretch0 : 0 ≤ ρ ^ (-(1 / (N : ℝ))) := Real.rpow_nonneg hρ.le _
            calc Rr ^ d ≤ (ρ ^ (-(1 / (N : ℝ))) * ℓ) ^ d := Real.rpow_le_rpow hRr0.le hk₂ hd
              _ = (ρ ^ (-(1 / (N : ℝ)))) ^ d * ℓ ^ d := Real.mul_rpow hstretch0 hℓ.le
              _ = ρ ^ (-(d * (1 / (N : ℝ)))) * ℓ ^ d := by
                  rw [← Real.rpow_mul hρ.le]
                  congr 2
                  ring
              _ ≤ ρ ^ (-η) * ℓ ^ d := by
                  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hℓ.le _)
                  apply rpow_neg_le_rpow_neg hρ hρ1
                  have h1 : 0 ≤ 1 / (N : ℝ) := by positivity
                  nlinarith only [hd, hd1, hNη, h1]
          have hA : 0 ≤ ρ ^ (-η) := Real.rpow_nonneg hρ.le _
          have hL : 0 ≤ ℓ ^ d := Real.rpow_nonneg hℓ.le _
          have h3 : ρ ^ (-η) * ρ ^ (-η) * ρ ^ (-η) ≤ ρ ^ (-κ) := by
            rw [← Real.rpow_add hρ, ← Real.rpow_add hρ]
            exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith only [hκ])
          calc 3 * (2 * (ρ ^ (-η) * Rr ^ d)) = 6 * ρ ^ (-η) * Rr ^ d := by ring
            _ ≤ ρ ^ (-η) * ρ ^ (-η) * (ρ ^ (-η) * ℓ ^ d) := by
                apply mul_le_mul (mul_le_mul_of_nonneg_right h6 hA) hRd'
                  (Real.rpow_nonneg hRr0.le _) (mul_nonneg hA hA)
            _ = (ρ ^ (-η) * ρ ^ (-η) * ρ ^ (-η)) * ℓ ^ d := by ring
            _ ≤ ρ ^ (-κ) * ℓ ^ d := mul_le_mul_of_nonneg_right h3 hL
  · have hℓ1' : 1 ≤ ℓ := (lt_of_not_ge hℓ1).le
    have hpow : 1 ≤ ℓ ^ d := Real.one_le_rpow hℓ1' hd
    calc ∑ θ ∈ univ.filter (fun θ => |par θ - t| ≤ ℓ), labelMarginal R.law θ
        ≤ ∑ θ, labelMarginal R.law θ :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun θ _ _ => hν θ)
      _ = 1 := by
          rw [sum_labelMarginal R.law_total]
      _ ≤ ρ ^ (-κ) * ℓ ^ d := by nlinarith only [hκ1, hpow]

/-! ### Grouped coordinate caps and support counts at every scale -/

section Grouped

variable {np nl n k : ℕ} {S ι : Type} [DecidableEq S] [Fintype ι]
  {V : ι → Type} [∀ i, DecidableEq (V i)]
  {p : Fin np → Fin nl → ℝ} {C : Fin k → (Fin np × Fin nl) → S}
  {F : ∀ i, (Fin np × Fin nl) → V i} {H : Finset (Fin np × Fin nl)} {v δ : ℝ}

/-- Box caps of one coordinate group at every scale `ℓ ≥ ρ`, from upper bands at the
mesh, through the core with the label floor only. -/
theorem group_caps (R : FiniteGroupedBlockCore p C F H v δ) (hp : ∀ P θ, 0 ≤ p P θ)
    (hδ : 0 < δ) {ρ η κ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (hη : 0 < η) (hκ : 7 * η ≤ κ)
    (h81 : 81 ≤ ρ ^ (-η)) (hδη : ρ ^ η ≤ δ) {N : ℕ} (hN : 0 < N) (hNη : 1 / (N : ℝ) ≤ η)
    (r : Fin 4 → Fin n) (i : Fin n) {a : ℝ} (ha : 0 ≤ a) (ha4 : a ≤ 4)
    (Q : Fin np → Fin nl → Fin 4 → ℝ)
    (hband : ∀ (k : Fin (N + 1)) (ω : Fin np × Fin nl), ω ∈ H → 0 < p ω.1 ω.2 →
      colMass p ω.2 (fun P => groupBins r i (blockPrefixRadius ρ N k) (Q P ω.2))
          (groupBins r i (blockPrefixRadius ρ N k) (Q ω.1 ω.2)) ≤
        ρ ^ (-η) * blockPrefixRadius ρ N k ^ a * labelMarginal p ω.2)
    (θ : Fin nl) (t : Fin 4 → ℝ) (ℓ : ℝ) (hρℓ : ρ ≤ ℓ) :
    ∑ P ∈ univ.filter (fun P => ∀ j, r j = i → |Q P θ j - t j| ≤ ℓ), R.law P θ ≤
      ρ ^ (-κ) * ℓ ^ a * labelMarginal R.law θ := by
  have hlaw := R.law_nonneg hp
  have hν : 0 ≤ labelMarginal R.law θ := labelMarginal_nonneg hlaw θ
  have hℓ : 0 < ℓ := hρ.trans_le hρℓ
  have hκ1 : 1 ≤ ρ ^ (-κ) := one_le_rpow_neg hρ hρ1 (by linarith only [hη, hκ])
  by_cases hℓ1 : ℓ ≤ 1
  · obtain ⟨k₀, hk₁, hk₂⟩ := blockPrefixRadius_cover hρ hρ1 hN hρℓ hℓ1
    set Rr := blockPrefixRadius ρ N k₀ with hRr
    have hRr0 : 0 < Rr := blockPrefixRadius_pos hρ N k₀
    set u := ρ ^ (-η) * Rr ^ a with hu
    have hu0 : 0 ≤ u := by positivity
    have hsum := sum_le_sum_fibers (univ.filter (fun P => ∀ j, r j = i → |Q P θ j - t j| ≤ ℓ))
      univ (subset_univ _) (fun P => R.law P θ) (fun P => hlaw P θ)
      (fun P => groupBins r i Rr (Q P θ)) (boxBins r i Rr t)
      (fun P hP => groupBins_mem_boxBins r i hRr0 hk₁ t (Q P θ) (mem_filter.mp hP).2)
    have hbin : ∀ b ∈ boxBins r i Rr t,
        ∑ P ∈ univ.filter (fun P => groupBins r i Rr (Q P θ) = b), R.law P θ ≤
          (u / δ) * labelMarginal R.law θ := by
      intro b _
      exact R.coordinate_prefix_upper hp hδ hu0 (fun P θ => groupBins r i Rr (Q P θ))
        (fun ω hω hpos => hband k₀ ω hω hpos) θ b
    have hcard := card_boxBins_le r i Rr t
    have hRa := radius_rpow_le hρ hρ1 hN hNη hℓ hk₂ hRr0 ha ha4
    have hudiv : u / δ ≤ ρ ^ (-η) * ρ ^ (-η) * Rr ^ a := by
      rw [div_le_iff₀ hδ]
      have hinv : ρ ^ (-η) * ρ ^ η = 1 := by
        rw [← Real.rpow_add hρ, neg_add_cancel, Real.rpow_zero]
      calc u = ρ ^ (-η) * Rr ^ a * 1 := by rw [hu, mul_one]
        _ = ρ ^ (-η) * Rr ^ a * (ρ ^ (-η) * ρ ^ η) := by rw [hinv]
        _ ≤ ρ ^ (-η) * Rr ^ a * (ρ ^ (-η) * δ) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_left hδη (by positivity)
        _ = ρ ^ (-η) * ρ ^ (-η) * Rr ^ a * δ := by ring
    have hA : 0 ≤ ρ ^ (-η) := Real.rpow_nonneg hρ.le _
    have hL : 0 ≤ ℓ ^ a := Real.rpow_nonneg hℓ.le _
    have hconst : 81 * (ρ ^ (-η) * ρ ^ (-η) * (ρ ^ (-(4 * η)) * ℓ ^ a)) ≤ ρ ^ (-κ) * ℓ ^ a := by
      have h7 : ρ ^ (-η) * ρ ^ (-η) * ρ ^ (-η) * ρ ^ (-(4 * η)) ≤ ρ ^ (-κ) := by
        rw [← Real.rpow_add hρ, ← Real.rpow_add hρ, ← Real.rpow_add hρ]
        exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith only [hκ])
      have h4 : 0 ≤ ρ ^ (-(4 * η)) := Real.rpow_nonneg hρ.le _
      calc 81 * (ρ ^ (-η) * ρ ^ (-η) * (ρ ^ (-(4 * η)) * ℓ ^ a))
          ≤ ρ ^ (-η) * (ρ ^ (-η) * ρ ^ (-η) * (ρ ^ (-(4 * η)) * ℓ ^ a)) :=
            mul_le_mul_of_nonneg_right h81 (by positivity)
        _ = (ρ ^ (-η) * ρ ^ (-η) * ρ ^ (-η) * ρ ^ (-(4 * η))) * ℓ ^ a := by ring
        _ ≤ ρ ^ (-κ) * ℓ ^ a := mul_le_mul_of_nonneg_right h7 hL
    calc ∑ P ∈ univ.filter (fun P => ∀ j, r j = i → |Q P θ j - t j| ≤ ℓ), R.law P θ
        ≤ ∑ b ∈ boxBins r i Rr t, (u / δ) * labelMarginal R.law θ := hsum.trans (sum_le_sum hbin)
      _ = (boxBins r i Rr t).card * ((u / δ) * labelMarginal R.law θ) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ 81 * ((u / δ) * labelMarginal R.law θ) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg (div_nonneg hu0 hδ.le) hν)
          exact_mod_cast hcard
      _ ≤ 81 * ((ρ ^ (-η) * ρ ^ (-η) * (ρ ^ (-(4 * η)) * ℓ ^ a)) * labelMarginal R.law θ) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply mul_le_mul_of_nonneg_right _ hν
          exact hudiv.trans (mul_le_mul_of_nonneg_left hRa (mul_nonneg hA hA))
      _ = (81 * (ρ ^ (-η) * ρ ^ (-η) * (ρ ^ (-(4 * η)) * ℓ ^ a))) * labelMarginal R.law θ := by ring
      _ ≤ ρ ^ (-κ) * ℓ ^ a * labelMarginal R.law θ := mul_le_mul_of_nonneg_right hconst hν
  · have hℓ1' : 1 ≤ ℓ := (lt_of_not_ge hℓ1).le
    have hpow : 1 ≤ ℓ ^ a := Real.one_le_rpow hℓ1' ha
    calc ∑ P ∈ univ.filter (fun P => ∀ j, r j = i → |Q P θ j - t j| ≤ ℓ), R.law P θ
        ≤ ∑ P, R.law P θ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun P _ _ => hlaw P θ)
      _ = 1 * 1 * labelMarginal R.law θ := by rw [one_mul, one_mul]; rfl
      _ ≤ ρ ^ (-κ) * ℓ ^ a * labelMarginal R.law θ :=
          mul_le_mul_of_nonneg_right (mul_le_mul hκ1 hpow zero_le_one (by linarith only [hκ1])) hν

/-- Support counts of one coordinate group at every scale `ρ ≤ ℓ ≤ 1`, from lower
bands at the mesh. -/
theorem group_support (R : FiniteGroupedBlockCore p C F H v δ) (hp : ∀ P θ, 0 ≤ p P θ)
    {ρ η κ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (hη : 0 < η) (hκ : 6 * η ≤ κ)
    (h16 : 16 ≤ ρ ^ (-η)) {N : ℕ} (hN : 0 < N) (hNη : 1 / (N : ℝ) ≤ η)
    (r : Fin 4 → Fin n) (i : Fin n) {a : ℝ} (ha : 0 ≤ a) (ha4 : a ≤ 4)
    (Q : Fin np → Fin nl → Fin 4 → ℝ)
    (hband : ∀ (k : Fin (N + 1)) (ω : Fin np × Fin nl), ω ∈ H → 0 < p ω.1 ω.2 →
      ρ ^ η * blockPrefixRadius ρ N k ^ a * labelMarginal p ω.2 ≤
        colMass p ω.2 (fun P => groupBins r i (blockPrefixRadius ρ N k) (Q P ω.2))
          (groupBins r i (blockPrefixRadius ρ N k) (Q ω.1 ω.2)))
    (θ : Fin nl) (hθ : 0 < labelMarginal R.law θ) (ℓ : ℝ) (hρℓ : ρ ≤ ℓ) (hℓ1 : ℓ ≤ 1) :
    (((univ.filter (fun P => 0 < R.law P θ)).image (fun P => groupBins r i ℓ (Q P θ))).card : ℝ) ≤
      ρ ^ (-κ) * ℓ ^ (-a) := by
  have hℓ : 0 < ℓ := hρ.trans_le hρℓ
  obtain ⟨k₀, hk₁, hk₂⟩ := blockPrefixRadius_cover_below hρ hρ1 hN hρℓ hℓ1
  set Rr := blockPrefixRadius ρ N k₀ with hRr
  have hRr0 : 0 < Rr := blockPrefixRadius_pos hρ N k₀
  set Sθ := univ.filter (fun P => 0 < R.law P θ)
  have hsub : Sθ.image (fun P => groupBins r i ℓ (Q P θ)) ⊆
      (Sθ.image (fun P => groupBins r i Rr (Q P θ))).biUnion (coarseBins r i Rr ℓ) := by
    intro b hb
    obtain ⟨P, hP, rfl⟩ := mem_image.mp hb
    exact mem_biUnion.mpr ⟨groupBins r i Rr (Q P θ), mem_image_of_mem _ hP,
      groupBins_mem_coarseBins r i hRr0 hk₁ (Q P θ)⟩
  have hcard : (Sθ.image (fun P => groupBins r i ℓ (Q P θ))).card ≤
      16 * (Sθ.image (fun P => groupBins r i Rr (Q P θ))).card := by
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    calc ∑ b ∈ Sθ.image (fun P => groupBins r i Rr (Q P θ)), (coarseBins r i Rr ℓ b).card
        ≤ ∑ _b ∈ Sθ.image (fun P => groupBins r i Rr (Q P θ)), 16 :=
          sum_le_sum (fun b _ => card_coarseBins_le r i Rr ℓ b)
      _ = 16 * (Sθ.image (fun P => groupBins r i Rr (Q P θ))).card := by
          rw [sum_const, smul_eq_mul, mul_comm]
  have hd := blockPrefixDepth_bounds hN k₀
  have hfine := R.support_bound hp (a := a * blockPrefixDepth N k₀) (κ := η) hρ
    (fun P θ => groupBins r i Rr (Q P θ)) (fun ω hω hpos => by
      have h := hband k₀ ω hω hpos
      have heq : ρ ^ (a * blockPrefixDepth N k₀ + η) = ρ ^ η * Rr ^ a := by
        rw [hRr, blockPrefixRadius, ← Real.rpow_mul hρ.le, ← Real.rpow_add hρ]
        congr 1
        ring
      rw [heq]
      exact h) θ hθ
  have heq2 : ρ ^ (-(a * blockPrefixDepth N k₀) - η) = ρ ^ (-η) * Rr ^ (-a) := by
    rw [hRr, blockPrefixRadius, ← Real.rpow_mul hρ.le, ← Real.rpow_add hρ]
    congr 1
    ring
  have hRa := radius_rpow_neg_le hρ hρ1 hN hNη hℓ hk₂ hRr0 ha ha4
  have hA : 0 ≤ ρ ^ (-η) := Real.rpow_nonneg hρ.le _
  have hL : 0 ≤ ℓ ^ (-a) := Real.rpow_nonneg hℓ.le _
  calc ((Sθ.image (fun P => groupBins r i ℓ (Q P θ))).card : ℝ)
      ≤ 16 * ((Sθ.image (fun P => groupBins r i Rr (Q P θ))).card : ℝ) := by exact_mod_cast hcard
    _ ≤ 16 * (ρ ^ (-η) * Rr ^ (-a)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        rw [← heq2]
        exact hfine
    _ ≤ 16 * (ρ ^ (-η) * (ρ ^ (-(4 * η)) * ℓ ^ (-a))) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul_of_nonneg_left hRa hA
    _ ≤ ρ ^ (-η) * (ρ ^ (-η) * (ρ ^ (-(4 * η)) * ℓ ^ (-a))) :=
        mul_le_mul_of_nonneg_right h16 (by positivity)
    _ = (ρ ^ (-η) * ρ ^ (-η) * ρ ^ (-(4 * η))) * ℓ ^ (-a) := by ring
    _ ≤ ρ ^ (-κ) * ℓ ^ (-a) := by
        apply mul_le_mul_of_nonneg_right _ hL
        rw [← Real.rpow_add hρ, ← Real.rpow_add hρ]
        exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith only [hκ])

end Grouped

/-! ### Dyadic joint parameter caps at every pair of levels -/

theorem rpow_eq_two_rpow {ρ : ℝ} (hρ : 0 < ρ) (x : ℝ) :
    ρ ^ x = (2 : ℝ) ^ (-(Real.logb 2 (1 / ρ)) * x) := by
  have hρ' : ρ = (2 : ℝ) ^ (-(Real.logb 2 (1 / ρ))) := by
    rw [Real.rpow_neg (by norm_num), two_rpow_logb_inv hρ, one_div, inv_inv]
  conv_lhs => rw [hρ']
  rw [← Real.rpow_mul (by norm_num)]

theorem sqSum_eq_fiberIn {nl : ℕ} (ν g e : Fin nl → ℝ) (b : ℕ) (θ : Fin nl) :
    ∑ θ' ∈ univ.filter (fun θ' => ⌊g θ' * 2 ^ b⌋ = ⌊g θ * 2 ^ b⌋ ∧ ⌊e θ' * 2 ^ b⌋ = ⌊e θ * 2 ^ b⌋),
        ν θ' =
      fiberIn ν univ (fun θ' => dyadicSquare b (g θ') (e θ')) (dyadicSquare b (g θ) (e θ)) := by
  unfold fiberIn
  apply sum_congr _ (fun _ _ => rfl)
  ext θ'
  simp only [mem_filter, mem_univ, true_and, dyadicSquare_eq_iff]

theorem sqMass_anti {nl : ℕ} {ν : Fin nl → ℝ} (hν : ∀ θ, 0 ≤ ν θ) (g e : Fin nl → ℝ)
    {b b' : ℕ} (h : b ≤ b') (θ : Fin nl) :
    fiberIn ν univ (fun θ' => dyadicSquare b' (g θ') (e θ')) (dyadicSquare b' (g θ) (e θ)) ≤
      fiberIn ν univ (fun θ' => dyadicSquare b (g θ') (e θ')) (dyadicSquare b (g θ) (e θ)) := by
  unfold fiberIn
  apply sum_le_sum_of_subset_of_nonneg _ (fun θ' _ _ => hν θ')
  intro θ' hθ'
  simp only [mem_filter, mem_univ, true_and] at hθ' ⊢
  exact dyadicSquare_eq_of_eq h hθ'

section Tied

variable {np nl k : ℕ} {S : Type} [DecidableEq S]
  {p : Fin np → Fin nl → ℝ} {C : Fin k → (Fin np × Fin nl) → S}
  {H : Finset (Fin np × Fin nl)} {v δ : ℝ}

/-- The dyadic joint caps of the label pair at every pair of levels `b₀ ≤ b₁` with
`ρ 2^b₁ ≤ 1`, from conditional bands between the mesh levels, through the prefix
floors of the core. -/
theorem tied_caps {ρ : ℝ} {N : ℕ} {g e : Fin nl → ℝ}
    (R : FiniteGroupedBlockCore p C (frozenSquareCode (np := np) ρ N g e) H v δ)
    (hp : ∀ P θ, 0 ≤ p P θ) (hδ : 0 < δ) {η κ s : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 < η) (hκ : 5 * η ≤ κ) (h2 : 2 ≤ ρ ^ (-η)) (hδη : ρ ^ η ≤ δ)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hN : 0 < N) (hNη : 1 / (N : ℝ) ≤ η)
    (hband : ∀ (k₀ k₁ : Fin (N + 1)), k₀ ≤ k₁ → ∀ ω : Fin np × Fin nl, ω ∈ H → 0 < p ω.1 ω.2 →
      fiberIn (labelMarginal p) univ (fun θ => dyadicSquare (meshLevel ρ N k₁) (g θ) (e θ))
          (dyadicSquare (meshLevel ρ N k₁) (g ω.2) (e ω.2)) ≤
        ρ ^ (-η) * ρ ^ (s * (blockPrefixDepth N k₁ - blockPrefixDepth N k₀)) *
          fiberIn (labelMarginal p) univ (fun θ => dyadicSquare (meshLevel ρ N k₀) (g θ) (e θ))
            (dyadicSquare (meshLevel ρ N k₀) (g ω.2) (e ω.2)))
    (θ : Fin nl) (b₀ b₁ : ℕ) (hb : b₀ ≤ b₁) (hb₁ : ρ * 2 ^ b₁ ≤ 1) :
    ∑ θ' ∈ univ.filter (fun θ' => ⌊g θ' * 2 ^ b₁⌋ = ⌊g θ * 2 ^ b₁⌋ ∧ ⌊e θ' * 2 ^ b₁⌋ = ⌊e θ * 2 ^ b₁⌋),
        labelMarginal R.law θ' ≤
      ρ ^ (-κ) * 2 ^ (s * (b₀ - b₁ : ℝ)) *
        ∑ θ' ∈ univ.filter (fun θ' => ⌊g θ' * 2 ^ b₀⌋ = ⌊g θ * 2 ^ b₀⌋ ∧ ⌊e θ' * 2 ^ b₀⌋ = ⌊e θ * 2 ^ b₀⌋),
          labelMarginal R.law θ' := by
  set ν := labelMarginal R.law with hνdef
  have hν : ∀ θ, 0 ≤ ν θ := labelMarginal_nonneg (R.law_nonneg hp)
  rw [sqSum_eq_fiberIn, sqSum_eq_fiberIn]
  set sq := fun (b : ℕ) (θ : Fin nl) =>
    fiberIn ν univ (fun θ' => dyadicSquare b (g θ') (e θ')) (dyadicSquare b (g θ) (e θ)) with hsq
  change sq b₁ θ ≤ ρ ^ (-κ) * 2 ^ (s * (b₀ - b₁ : ℝ)) * sq b₀ θ
  have hsq0 : ∀ b θ, 0 ≤ sq b θ := fun b θ => fiberIn_nonneg hν _ _ _
  set T := Real.logb 2 (1 / ρ) with hT
  have hT0 : 0 < T := logb_inv_pos hρ hρ1
  -- the scale constraint `b₁ ≤ T`
  have hb₁T : (b₁ : ℝ) ≤ T := by
    have h2b : (2 : ℝ) ^ (b₁ : ℝ) ≤ (2 : ℝ) ^ T := by
      rw [two_rpow_logb_inv hρ, Real.rpow_natCast, le_div_iff₀ hρ]
      linarith only [hb₁]
    exact (Real.rpow_le_rpow_left_iff (by norm_num)).mp h2b
  -- `1 ≤ T η` from `2 ≤ ρ^(-η)`
  have key : ∀ x : ℝ, ρ ^ x = (2 : ℝ) ^ (-T * x) := fun x => rpow_eq_two_rpow hρ x
  have hTη : 1 ≤ T * η := by
    have h := h2
    rw [key, show -T * -η = T * η by ring] at h
    have h' : (2 : ℝ) ^ (1 : ℝ) ≤ (2 : ℝ) ^ (T * η) := by rw [Real.rpow_one]; exact h
    exact (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp h'
  have hfac : 0 ≤ ρ ^ (-κ) * 2 ^ (s * (b₀ - b₁ : ℝ)) := by positivity
  -- reduce to a label of positive mass in the finer square
  by_cases hzero : sq b₁ θ = 0
  · rw [hzero]
    exact mul_nonneg hfac (hsq0 b₀ θ)
  obtain ⟨θ₁, hθ₁mem, hθ₁pos⟩ : ∃ θ₁ ∈ univ.filter
      (fun θ' => dyadicSquare b₁ (g θ') (e θ') = dyadicSquare b₁ (g θ) (e θ)), 0 < ν θ₁ := by
    by_contra hcon
    push Not at hcon
    exact hzero (sum_eq_zero (fun θ' hθ' => le_antisymm (hcon θ' hθ') (hν θ')))
  have hsame₁ : dyadicSquare b₁ (g θ₁) (e θ₁) = dyadicSquare b₁ (g θ) (e θ) :=
    (mem_filter.mp hθ₁mem).2
  have hsame : ∀ b ≤ b₁, sq b θ₁ = sq b θ := by
    intro b hb'
    have h := dyadicSquare_eq_of_eq hb' hsame₁
    simp only [hsq, h]
  rw [← hsame b₁ le_rfl, ← hsame b₀ hb]
  clear hzero hθ₁mem hsame₁ hsame
  -- a retained pair with label θ₁
  obtain ⟨P₁, -, hP₁⟩ : ∃ P ∈ (univ : Finset (Fin np)), 0 < R.law P θ₁ := by
    by_contra hcon
    push Not at hcon
    have : ν θ₁ = 0 := by
      rw [hνdef]
      exact sum_eq_zero (fun P _ => le_antisymm (hcon P (mem_univ P)) (R.law_nonneg hp P θ₁))
    linarith only [this, hθ₁pos]
  obtain ⟨hret, hpP⟩ := (R.law_pos_iff P₁ θ₁).mp hP₁
  -- the mesh levels around b₀ and b₁
  set lev := meshLevel ρ N with hlev
  have hlev_le : ∀ k, (lev k : ℝ) ≤ blockPrefixDepth N k * T := fun k => meshLevel_le hρ hρ1 hN k
  have hlev_gt : ∀ k, blockPrefixDepth N k * T < lev k + 1 := fun k => lt_meshLevel_add_one k
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hdepth_succ : ∀ (k k' : Fin (N + 1)), (k' : ℕ) = k + 1 →
      blockPrefixDepth N k' = blockPrefixDepth N k + 1 / N := by
    intro k k' h
    unfold blockPrefixDepth
    rw [h]
    push_cast
    field_simp
  have hTN : T / N ≤ T * η := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hNη hT0.le
  set A₁ := univ.filter (fun k : Fin (N + 1) => lev k ≤ b₁) with hA₁
  have hA₁ne : A₁.Nonempty := ⟨0, by simp [hA₁, hlev, meshLevel_zero]⟩
  set k₁ := A₁.max' hA₁ne with hk₁
  have hk₁mem : lev k₁ ≤ b₁ := (mem_filter.mp (A₁.max'_mem hA₁ne)).2
  have hk₁max : ∀ k, lev k ≤ b₁ → k ≤ k₁ :=
    fun k hk => A₁.le_max' k (mem_filter.mpr ⟨mem_univ k, hk⟩)
  set A₀ := univ.filter (fun k : Fin (N + 1) => b₀ ≤ lev k) with hA₀
  have hlast : b₀ ≤ lev (Fin.last N) := by
    rw [hlev, meshLevel_last hN]
    exact hb.trans (Nat.le_floor hb₁T)
  have hA₀ne : A₀.Nonempty := ⟨Fin.last N, mem_filter.mpr ⟨mem_univ _, hlast⟩⟩
  set k₀ := A₀.min' hA₀ne with hk₀
  have hk₀mem : b₀ ≤ lev k₀ := (mem_filter.mp (A₀.min'_mem hA₀ne)).2
  have hk₀min : ∀ k, b₀ ≤ lev k → k₀ ≤ k :=
    fun k hk => A₀.min'_le k (mem_filter.mpr ⟨mem_univ k, hk⟩)
  -- `b₁` is below the next mesh level
  have hb₁up : (b₁ : ℝ) ≤ blockPrefixDepth N k₁ * T + T / N := by
    by_cases hlt : (k₁ : ℕ) < N
    · let k' : Fin (N + 1) := ⟨k₁ + 1, by omega⟩
      have hnot : ¬ lev k' ≤ b₁ := by
        intro h
        have := hk₁max k' h
        rw [Fin.le_iff_val_le_val] at this
        simp only [k'] at this
        omega
      have h1 : (b₁ : ℝ) < lev k' := by exact_mod_cast not_le.mp hnot
      have h2 := hlev_le k'
      rw [hdepth_succ k₁ k' rfl] at h2
      have h3 : (blockPrefixDepth N k₁ + 1 / N) * T = blockPrefixDepth N k₁ * T + T / N := by ring
      linarith only [h1, h2, h3]
    · have hk₁N : (k₁ : ℕ) = N := by omega
      have hd1 : blockPrefixDepth N k₁ = 1 := by
        unfold blockPrefixDepth
        rw [hk₁N]
        field_simp
      rw [hd1]
      have : 0 ≤ T / N := div_nonneg hT0.le hNr.le
      linarith only [hb₁T, this]
  -- `b₀` is above the previous mesh level
  have hb₀down : blockPrefixDepth N k₀ * T - T / N - 1 ≤ (b₀ : ℝ) := by
    by_cases hpos : 0 < (k₀ : ℕ)
    · let k' : Fin (N + 1) := ⟨k₀ - 1, by omega⟩
      have hnot : ¬ b₀ ≤ lev k' := by
        intro h
        have := hk₀min k' h
        rw [Fin.le_iff_val_le_val] at this
        simp only [k'] at this
        omega
      have h1 : (lev k' : ℝ) < b₀ := by exact_mod_cast not_le.mp hnot
      have h2 := hlev_gt k'
      have hsucc := hdepth_succ k' k₀ (by simp only [k']; omega)
      have h3 : blockPrefixDepth N k₀ * T = blockPrefixDepth N k' * T + T / N := by
        rw [hsucc]; ring
      linarith only [h1, h2, h3]
    · have hk₀0 : (k₀ : ℕ) = 0 := by omega
      have hd0 : blockPrefixDepth N k₀ = 0 := by
        unfold blockPrefixDepth
        rw [hk₀0]
        simp
      rw [hd0]
      have : 0 ≤ T / N := div_nonneg hT0.le hNr.le
      have : (0 : ℝ) ≤ b₀ := Nat.cast_nonneg _
      linarith
  by_cases hcase : k₀ ≤ k₁
  · -- compare through the two mesh levels
    have hlevk : lev k₀ ≤ lev k₁ := meshLevel_mono hρ hρ1 hcase
    have hup : sq b₁ θ₁ ≤ sq (lev k₁) θ₁ := sqMass_anti hν g e hk₁mem θ₁
    have hdown : sq (lev k₀) θ₁ ≤ sq b₀ θ₁ := sqMass_anti hν g e hk₀mem θ₁
    -- the ratio through the core floors
    have hfactor : ∀ ω : Fin np × Fin nl, frozenSquareCode ρ N g e k₀ ω =
        squareParent (lev k₁ - lev k₀) (frozenSquareCode ρ N g e k₁ ω) := by
      intro ω
      exact dyadicSquare_nested (g ω.2) (e ω.2) hlevk
    have hbpos : 0 < fiberIn (Function.uncurry p) R.retained (frozenSquareCode ρ N g e k₁)
        (frozenSquareCode ρ N g e k₁ (P₁, θ₁)) := by
      unfold fiberIn
      exact sum_pos' (fun ω _ => hp ω.1 ω.2) ⟨(P₁, θ₁), mem_filter.mpr ⟨hret, rfl⟩, hpP⟩
    have hratio := (R.tested_prefix_ratio hp hδ k₀ k₁ (squareParent (lev k₁ - lev k₀)) hfactor
      (frozenSquareCode ρ N g e k₁ (P₁, θ₁)) hbpos).2
    rw [← hfactor (P₁, θ₁)] at hratio
    have hlab : ∀ (π : Fin np → Fin nl → ℝ) (kk : Fin (N + 1)),
        fiberIn (Function.uncurry π) univ (frozenSquareCode ρ N g e kk)
            (frozenSquareCode ρ N g e kk (P₁, θ₁)) =
          fiberIn (labelMarginal π) univ (fun θ' => dyadicSquare (lev kk) (g θ') (e θ'))
            (dyadicSquare (lev kk) (g θ₁) (e θ₁)) := by
      intro π kk
      exact fiberIn_label_observation_table π (fun θ' => dyadicSquare (lev kk) (g θ') (e θ')) _
    rw [hlab, hlab, hlab p, hlab p] at hratio
    change sq (lev k₁) θ₁ / sq (lev k₀) θ₁ ≤ δ⁻¹ *
      (fiberIn (labelMarginal p) univ (fun θ' => dyadicSquare (lev k₁) (g θ') (e θ'))
          (dyadicSquare (lev k₁) (g θ₁) (e θ₁)) /
        fiberIn (labelMarginal p) univ (fun θ' => dyadicSquare (lev k₀) (g θ') (e θ'))
          (dyadicSquare (lev k₀) (g θ₁) (e θ₁))) at hratio
    -- original masses
    set m₁ := fiberIn (labelMarginal p) univ (fun θ' => dyadicSquare (lev k₁) (g θ') (e θ'))
      (dyadicSquare (lev k₁) (g θ₁) (e θ₁)) with hm₁
    set m₀ := fiberIn (labelMarginal p) univ (fun θ' => dyadicSquare (lev k₀) (g θ') (e θ'))
      (dyadicSquare (lev k₀) (g θ₁) (e θ₁)) with hm₀
    have hlabp : 0 < labelMarginal p θ₁ :=
      lt_of_lt_of_le hpP (single_le_sum (f := fun P => p P θ₁) (fun P _ => hp P θ₁) (mem_univ P₁))
    have hm₀pos : 0 < m₀ := by
      unfold m₀ fiberIn
      exact sum_pos' (fun θ' _ => labelMarginal_nonneg hp θ') ⟨θ₁, by simp, hlabp⟩
    have hs₀pos : 0 < sq (lev k₀) θ₁ := by
      simp only [hsq]
      unfold fiberIn
      exact sum_pos' (fun θ' _ => hν θ') ⟨θ₁, by simp, hθ₁pos⟩
    have hbandω := hband k₀ k₁ hcase (P₁, θ₁) (R.subset hret) hpP
    change m₁ ≤ ρ ^ (-η) * ρ ^ (s * (blockPrefixDepth N k₁ - blockPrefixDepth N k₀)) * m₀ at hbandω
    have hm : m₁ / m₀ ≤ ρ ^ (-η) * ρ ^ (s * (blockPrefixDepth N k₁ - blockPrefixDepth N k₀)) := by
      rw [div_le_iff₀ hm₀pos]
      exact hbandω
    have hδinv : δ⁻¹ ≤ ρ ^ (-η) := by
      rw [Real.rpow_neg hρ.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hρ η) hδη
    have hkey : sq (lev k₁) θ₁ ≤
        (ρ ^ (-η) * (ρ ^ (-η) * ρ ^ (s * (blockPrefixDepth N k₁ - blockPrefixDepth N k₀)))) *
          sq (lev k₀) θ₁ := by
      have h1 := (div_le_iff₀ hs₀pos).mp hratio
      have h2 : δ⁻¹ * (m₁ / m₀) ≤
          ρ ^ (-η) * (ρ ^ (-η) * ρ ^ (s * (blockPrefixDepth N k₁ - blockPrefixDepth N k₀))) :=
        mul_le_mul hδinv hm (div_nonneg (fiberIn_nonneg (labelMarginal_nonneg hp) _ _ _) hm₀pos.le)
          (Real.rpow_nonneg hρ.le _)
      exact h1.trans (mul_le_mul_of_nonneg_right h2 hs₀pos.le)
    -- the exponent comparison in base two
    have hconst : ρ ^ (-η) * (ρ ^ (-η) * ρ ^ (s * (blockPrefixDepth N k₁ - blockPrefixDepth N k₀))) ≤
        ρ ^ (-κ) * 2 ^ (s * (b₀ - b₁ : ℝ)) := by
      rw [key, key, key, ← Real.rpow_add (by norm_num),
        ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hd01 : blockPrefixDepth N k₀ ≤ blockPrefixDepth N k₁ := by
        unfold blockPrefixDepth
        apply div_le_div_of_nonneg_right _ hNr.le
        exact_mod_cast hcase
      have hdiff : (b₁ : ℝ) - b₀ ≤ (blockPrefixDepth N k₁ - blockPrefixDepth N k₀) * T + 2 * (T / N) + 1 := by
        linarith only [hb₁up, hb₀down]
      have hbb : (0 : ℝ) ≤ (b₁ : ℝ) - b₀ := by
        have : (b₀ : ℝ) ≤ b₁ := by exact_mod_cast hb
        linarith only [this]
      have hsdiff : s * ((b₁ : ℝ) - b₀) ≤ s * ((blockPrefixDepth N k₁ - blockPrefixDepth N k₀) * T) +
          (2 * (T / N) + 1) := by
        have h1 := mul_le_mul_of_nonneg_left hdiff hs
        have h2 : s * (2 * (T / N) + 1) ≤ 2 * (T / N) + 1 := by
          have : 0 ≤ 2 * (T / N) + 1 := by positivity
          nlinarith only [hs1, this]
        nlinarith only [h1, h2]
      nlinarith only [hsdiff, hTN, hTη, hκ, hT0]
    calc sq b₁ θ₁ ≤ sq (lev k₁) θ₁ := hup
      _ ≤ (ρ ^ (-η) * (ρ ^ (-η) * ρ ^ (s * (blockPrefixDepth N k₁ - blockPrefixDepth N k₀)))) *
            sq (lev k₀) θ₁ := hkey
      _ ≤ (ρ ^ (-κ) * 2 ^ (s * (b₀ - b₁ : ℝ))) * sq b₀ θ₁ :=
          mul_le_mul hconst hdown hs₀pos.le hfac
  · -- the two levels are within one mesh step
    have hlt : k₁ < k₀ := not_le.mp hcase
    have hk₁N : (k₁ : ℕ) < N := by
      have := Fin.lt_iff_val_lt_val.mp hlt
      have := k₀.isLt
      omega
    have hk₀pos : 0 < (k₀ : ℕ) := by
      have := Fin.lt_iff_val_lt_val.mp hlt
      omega
    let k' : Fin (N + 1) := ⟨k₁ + 1, by omega⟩
    have hnot : ¬ lev k' ≤ b₁ := by
      intro h
      have := hk₁max k' h
      rw [Fin.le_iff_val_le_val] at this
      simp only [k'] at this
      omega
    have h1 : (b₁ : ℝ) < lev k' := by exact_mod_cast not_le.mp hnot
    let k'' : Fin (N + 1) := ⟨k₀ - 1, by omega⟩
    have hnot' : ¬ b₀ ≤ lev k'' := by
      intro h
      have := hk₀min k'' h
      rw [Fin.le_iff_val_le_val] at this
      simp only [k''] at this
      omega
    have h2 : (lev k'' : ℝ) < b₀ := by exact_mod_cast not_le.mp hnot'
    have hk₁k'' : k₁ ≤ k'' := by
      rw [Fin.le_iff_val_le_val]
      have := Fin.lt_iff_val_lt_val.mp hlt
      simp only [k'']
      omega
    have h3 : (lev k₁ : ℝ) ≤ lev k'' := by exact_mod_cast meshLevel_mono hρ hρ1 hk₁k''
    have h4 := hlev_le k'
    rw [hdepth_succ k₁ k' rfl] at h4
    have h5 := hlev_gt k₁
    have hgap : (b₁ : ℝ) - b₀ ≤ T / N + 1 := by
      have : blockPrefixDepth N k₁ * T + 1 / N * T = blockPrefixDepth N k₁ * T + T / N := by ring
      nlinarith only [h1, h2, h3, h4, h5, this]
    have hbb : (0 : ℝ) ≤ (b₁ : ℝ) - b₀ := by
      have : (b₀ : ℝ) ≤ b₁ := by exact_mod_cast hb
      linarith only [this]
    have hone : 1 ≤ ρ ^ (-κ) * 2 ^ (s * (b₀ - b₁ : ℝ)) := by
      rw [key, ← Real.rpow_add (by norm_num)]
      apply Real.one_le_rpow (by norm_num)
      have hs' : s * ((b₁ : ℝ) - b₀) ≤ (b₁ : ℝ) - b₀ := by nlinarith only [hs1, hbb]
      nlinarith only [hs', hgap, hTN, hTη, hκ, hT0]
    calc sq b₁ θ₁ ≤ sq b₀ θ₁ := sqMass_anti hν g e hb θ₁
      _ = 1 * sq b₀ θ₁ := (one_mul _).symm
      _ ≤ (ρ ^ (-κ) * 2 ^ (s * (b₀ - b₁ : ℝ))) * sq b₀ θ₁ :=
          mul_le_mul_of_nonneg_right hone (hsq0 b₀ θ₁)

end Tied

/-! ### The frozen finite law from one original pair law -/

/-- One original finite pair law with small pair and grouped divergences and original
surprise bands on an event of mass at least `3/4` gives the exact frozen finite law at
precision `ρ` with loss `κ ≥ 8η`. The product, caps, supports, parameter caps and
dyadic caps all refer to the same normalized core and its actual marginals. -/
theorem finiteAffineBlockLaw_of_bands {np nl n : ℕ} (hn : 0 < n) (hn4 : n ≤ 4)
    (p : Fin np → Fin nl → ℝ) (hp : ∀ P θ, 0 ≤ p P θ) (hp1 : ∑ P, ∑ θ, p P θ = 1)
    (r : Fin 4 → Fin n) (A : Fin n → ℝ) (hA : ∀ i, 0 ≤ A i ∧ A i ≤ 4)
    {s σ : ℝ} (hs : 0 ≤ s ∧ s ≤ 1) (hσ : 0 ≤ σ ∧ σ ≤ 1)
    (y : Fin np → Fin 4 → ℝ) (g e : Fin nl → ℝ)
    (hy : ∀ P j, |y P j| ≤ 1 / 4) (hge : ∀ θ, |g θ| ≤ 1 / 4 ∧ |e θ| ≤ 1 / 4)
    {ρ η κ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (hη : 0 < η) (hκ : 8 * η ≤ κ)
    {N : ℕ} (hN : 0 < N) (hNη : 1 / (N : ℝ) ≤ η)
    (H : Finset (Fin np × Fin nl)) (hH : 3 / 4 ≤ setMass (Function.uncurry p) H)
    (hbands : FrozenBlockBands p ρ y g e H r A s σ N (ρ ^ (-η)) η)
    (hbig : 81 ≤ ρ ^ (-η))
    (hfloor : ρ ^ η * ((n : ℝ) + N + 3) ≤ 1 / 8)
    (hinfo : (blockPairDivergence p + groupedBlockDivergence p (frozenGroupCode r ρ y g e) + 2) /
      (η * Real.log (1 / ρ)) ≤ 1 / 8) :
    FiniteAffineBlockLaw n r A s σ ρ κ := by
  have hell : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ).mpr hρ1)
  have hv : 0 < η * Real.log (1 / ρ) := mul_pos hη hell
  have hδ : 0 < ρ ^ η := Real.rpow_pos_of_pos hρ η
  obtain ⟨R⟩ := exists_finiteGroupedBlockCore hn p hp hp1 (frozenGroupCode r ρ y g e)
    (frozenSquareCode (np := np) ρ N g e) H (ζ := 1 / 4) (v := η * Real.log (1 / ρ))
    (δ := ρ ^ η) (by linarith only [hH]) hv hδ (by
      rw [Fintype.card_fin]
      push_cast
      have h : ρ ^ η * ((n : ℝ) + 2 + ((N : ℝ) + 1)) = ρ ^ η * ((n : ℝ) + N + 3) := by ring
      rw [h]
      linarith only [hinfo, hfloor])
  have hexp : Real.exp (η * Real.log (1 / ρ)) = ρ ^ (-η) := exp_eta_log hρ
  have hpow (m : ℕ) : (ρ ^ η) ^ m = ρ ^ (η * m) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.le]
  have hconst (m : ℕ) (hm : (m : ℝ) + 1 ≤ 8) :
      Real.exp (η * Real.log (1 / ρ)) / (ρ ^ η) ^ m ≤ ρ ^ (-κ) := by
    rw [hexp, hpow, div_eq_mul_inv, ← Real.rpow_neg hρ.le, ← Real.rpow_add hρ]
    apply Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le
    nlinarith only [hm, hκ, hη]
  have hlaw := R.law_nonneg hp
  refine ⟨np, nl, R.law, y, g, e, labelMarginal R.law, fun a k => frozenShear (y a) (g k) (e k),
    ?_, R.law_total, fun k => rfl, hy, hge, fun a k => rfl, ?_, ?_, ?_⟩
  · -- the pair product
    intro a k
    refine ⟨hlaw a k, ?_⟩
    have h := R.pair a k
    change R.law a k ≤ (Real.exp (η * Real.log (1 / ρ)) / (ρ ^ η) ^ 2) * pointMarginal R.law a *
      labelMarginal R.law k at h
    refine h.trans ?_
    apply mul_le_mul_of_nonneg_right _ (labelMarginal_nonneg hlaw k)
    apply mul_le_mul_of_nonneg_right (hconst 2 (by norm_num)) (pointMarginal_nonneg hlaw a)
  · intro k hk
    refine ⟨?_, fun i ℓ hℓ => ⟨?_, fun hℓ1 => ?_⟩⟩
    · -- the grouped product
      intro t
      let q : Fin n → Fin 4 → ℤ := fun i j => if r j = i then t j else 0
      have h := R.product k q
      have hL : ∑ a ∈ univ.filter (fun a => ∀ j, ⌊frozenShear (y a) (g k) (e k) j / ρ⌋ = t j),
          R.law a k = colMass R.law k (fun P i => frozenGroupCode r ρ y g e i (P, k)) q := by
        unfold colMass
        apply sum_congr _ (fun _ _ => rfl)
        ext a
        simp only [mem_filter, mem_univ, true_and]
        exact (groupBins_family_eq_iff r ρ _ t).symm
      have hR : ∀ i, ∑ a ∈ univ.filter
          (fun a => ∀ j, r j = i → ⌊frozenShear (y a) (g k) (e k) j / ρ⌋ = t j), R.law a k =
            colMass R.law k (fun P => frozenGroupCode r ρ y g e i (P, k)) (q i) := by
        intro i
        unfold colMass
        apply sum_congr _ (fun _ _ => rfl)
        ext a
        simp only [mem_filter, mem_univ, true_and]
        exact (groupBins_eq_iff r i ρ _ t).symm
      change (∑ a ∈ univ.filter (fun a => ∀ j, ⌊frozenShear (y a) (g k) (e k) j / ρ⌋ = t j),
          R.law a k) * labelMarginal R.law k ^ (n - 1) ≤ ρ ^ (-κ) * ∏ i, ∑ a ∈ univ.filter
            (fun a => ∀ j, r j = i → ⌊frozenShear (y a) (g k) (e k) j / ρ⌋ = t j), R.law a k
      rw [hL]
      simp only [hR]
      refine h.trans ?_
      apply mul_le_mul_of_nonneg_right (hconst n (by
        have : (n : ℝ) ≤ 4 := by exact_mod_cast hn4
        linarith only [this]))
      exact prod_nonneg (fun i _ => colMass_nonneg hlaw k _ _)
    · -- grouped caps at every scale
      intro t
      exact group_caps R hp hδ hρ hρ1 hη (by linarith only [hκ, hη]) hbig le_rfl hN hNη r i
        (hA i).1 (hA i).2 (fun P θ => frozenShear (y P) (g θ) (e θ)) (hbands.group_upper i)
        k t ℓ hℓ
    · -- grouped support counts at every scale
      exact group_support R hp hρ hρ1 hη (by linarith only [hκ, hη]) (by linarith only [hbig])
        hN hNη r i (hA i).1 (hA i).2 (fun P θ => frozenShear (y P) (g θ) (e θ))
        (hbands.group_lower i) k hk ℓ hℓ hℓ1
  · -- time and normal caps
    intro t ℓ hℓ
    exact ⟨parameter_caps R hp hρ hρ1 hη (by linarith only [hκ, hη]) (by linarith only [hbig])
        hN hNη hs.1 hs.2 g hbands.time_upper t ℓ hℓ,
      parameter_caps R hp hρ hρ1 hη (by linarith only [hκ, hη]) (by linarith only [hbig])
        hN hNη hσ.1 hσ.2 e hbands.normal_upper t ℓ hℓ⟩
  · -- dyadic joint caps when the middle clocks are tied
    intro hr k b₀ b₁ hb hb₁
    exact tied_caps R hp hδ hρ hρ1 hη (by linarith only [hκ, hη]) (by linarith only [hbig]) le_rfl
      hs.1 hs.2 hN hNη (hbands.tied_upper hr) k b₀ b₁ hb hb₁

end Submission.Obl.br3_selected_profile_affine_block_laws.FrozenBlocks
