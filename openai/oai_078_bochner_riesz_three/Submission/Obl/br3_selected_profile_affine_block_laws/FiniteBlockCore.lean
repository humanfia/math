/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/FiniteBlockCore.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit d0db9c033091c297f2c2d84711a88e0052aebd62.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/FiniteBlockCore.lean. Written in this workspace; all nested original attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 1b85da7461792b52846f51f5ea9054f641124932.
Source: Submission/Obl/br3_transport_of_cap_bounds/FiniteBlockCore.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.FiniteBlockTable
import Submission.Obl.br3_selected_profile_affine_block_laws.FiniteProductCore

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile.FiniteBlocks

open Finset
open Submission.Lib.BR3FiniteCore
open scoped Classical

variable {np nl : ℕ}

noncomputable def blockCoordinateBins (ρ : ℝ) (Q : Fin np → Fin nl → Fin 4 → ℝ) :
    Fin 4 → (Fin np × Fin nl) → ℤ := fun j ω => bin ρ (Q ω.1 ω.2 j)

noncomputable def blockPairDivergence (p : Fin np → Fin nl → ℝ) : ℝ :=
  observationDivergence (Function.uncurry p) (fun ω => (ω.1, ω.2))
    (pairProductReference (Function.uncurry p) Prod.fst Prod.snd)

noncomputable def blockCoordinateDivergence (p : Fin np → Fin nl → ℝ) (ρ : ℝ)
    (Q : Fin np → Fin nl → Fin 4 → ℝ) : ℝ :=
  observationDivergence (Function.uncurry p)
    (fun ω => (ω.2, fun j => finiteCoreCoordinateCode (blockCoordinateBins ρ Q) j ω))
    (coordinateProductReference (Function.uncurry p) Prod.snd
      (finiteCoreCoordinateCode (blockCoordinateBins ρ Q)))

noncomputable def blockCoreMassLower (p : Fin np → Fin nl → ℝ) (ρ : ℝ)
    (Q : Fin np → Fin nl → Fin 4 → ℝ) (ζ v δ : ℝ) : ℝ :=
  1 - ζ - (blockPairDivergence p + blockCoordinateDivergence p ρ Q + 2) / v - 6 * δ

noncomputable def blockCoreConstant (v δ : ℝ) : ℝ := Real.exp v / δ ^ 4

/-- A core on one actual finite point-label law. Every factor below is a
marginal of the SAME normalized restriction. The label floor is retained
in original units for transferring all coordinate prefix upper bounds. -/
structure FiniteBlockCore (p : Fin np → Fin nl → ℝ) (ρ : ℝ)
    (Q : Fin np → Fin nl → Fin 4 → ℝ) (H : Finset (Fin np × Fin nl)) (v δ : ℝ) where
  retained : Finset (Fin np × Fin nl)
  subset : retained ⊆ H
  mass_half : 1 / 2 ≤ setMass (Function.uncurry p) retained
  label_floor : ∀ θ, fiberIn (Function.uncurry p) retained Prod.snd θ = 0 ∨
    δ * labelMarginal p θ ≤ fiberIn (Function.uncurry p) retained Prod.snd θ
  pair : ∀ P θ, normalizedPairCoreLaw p retained P θ ≤
    blockCoreConstant v δ * pointMarginal (normalizedPairCoreLaw p retained) P *
      labelMarginal (normalizedPairCoreLaw p retained) θ
  product : ∀ θ (q : Fin 4 → ℤ),
    colMass (normalizedPairCoreLaw p retained) θ (fun P j => bin ρ (Q P θ j)) q *
      labelMarginal (normalizedPairCoreLaw p retained) θ ^ 3 ≤
    blockCoreConstant v δ * ∏ j,
      colMass (normalizedPairCoreLaw p retained) θ (fun P => bin ρ (Q P θ j)) (q j)

/-- Both information budgets and a high-mass allowed event produce the
actual normalized pair/coordinate core. No product hypothesis is supplied. -/
theorem exists_finiteBlockCore
    (p : Fin np → Fin nl → ℝ) (hp : ∀ P θ, 0 ≤ p P θ) (hp1 : ∑ P, ∑ θ, p P θ = 1)
    (ρ : ℝ) (Q : Fin np → Fin nl → Fin 4 → ℝ) (H : Finset (Fin np × Fin nl))
    {ζ v δ : ℝ} (hH : 1 - ζ ≤ setMass (Function.uncurry p) H)
    (hv : 0 < v) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hbudget : 1 / 2 ≤ blockCoreMassLower p ρ Q ζ v δ) :
    Nonempty (FiniteBlockCore p ρ Q H v δ) := by
  classical
  let p₀ := Function.uncurry p
  let C := blockCoordinateBins ρ Q
  let C' := finiteCoreCoordinateCode C
  have hp₀ : ∀ ω, 0 ≤ p₀ ω := fun ω => hp ω.1 ω.2
  have hp₀1 : ∑ ω, p₀ ω = 1 := by simpa only [p₀, Fintype.sum_prod_type, Function.uncurry_apply_pair] using hp1
  let F : ∀ _ : Empty, (Fin np × Fin nl) → PUnit := fun i => isEmptyElim i
  obtain ⟨A, hAH, hmass, hpair, hprod, _, _, hθ, _⟩ :=
    exists_finite_product_core (ι := Empty) (V := fun _ => PUnit) (by norm_num : 0 < 4)
      p₀ hp₀ hp₀1 Prod.fst Prod.snd C' F H hH hv hδ
  have hMhalf : 1 / 2 ≤ setMass p₀ A := hbudget.trans (by
    convert hmass using 1 <;>
      simp only [blockCoreMassLower, blockPairDivergence, blockCoordinateDivergence, p₀, C, C',
        Fintype.card_empty, Nat.cast_zero, add_zero] <;> norm_num <;> ring)
  have hM : 0 < setMass p₀ A := by linarith only [hMhalf]
  have hM1 : setMass p₀ A ≤ 1 := by
    calc
      _ ≤ ∑ ω, p₀ ω := sum_le_univ_sum_of_nonneg hp₀
      _ = 1 := hp₀1
  let π := normalizedPairCoreLaw p A
  have hπ : ∀ P θ, 0 ≤ π P θ := normalizedPairCoreLaw_nonneg hp A hM
  have hcoef : Real.exp v / δ ^ 2 * setMass p₀ A ≤ blockCoreConstant v δ := by
    calc
      _ ≤ Real.exp v / δ ^ 2 * 1 := mul_le_mul_of_nonneg_left hM1 (by positivity)
      _ ≤ Real.exp v / δ ^ 4 := by
        rw [mul_one]
        exact div_le_div_of_nonneg_left (Real.exp_pos v).le (pow_pos hδ 4)
          (pow_le_pow_of_le_one hδ.le hδ1 (by omega : 2 ≤ 4))
  refine ⟨⟨A, hAH, hMhalf, ?_, ?_, ?_⟩⟩
  · intro θ
    simpa only [p₀, fiberIn_label_table] using hθ θ
  · intro P θ
    have h := finiteCoreNormalizedLaw_pair_product p₀ A hM Prod.fst Prod.snd hpair P θ
    change fiberIn (Function.uncurry π) univ (fun ω => (ω.1, ω.2)) (P, θ) ≤
      (Real.exp v / δ ^ 2) * setMass p₀ A * fiberIn (Function.uncurry π) univ Prod.fst P *
        fiberIn (Function.uncurry π) univ Prod.snd θ at h
    rw [fiberIn_pair_table, fiberIn_particle_table, fiberIn_label_table] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcoef (pointMarginal_nonneg hπ P)) (labelMarginal_nonneg hπ θ))
  · intro θ q
    have hnormalized : ∀ θ q,
        fiberIn (finiteCoreNormalizedLaw p₀ A) univ (fun ω => (ω.2, fun j => C' j ω)) (θ, q) *
          fiberIn (finiteCoreNormalizedLaw p₀ A) univ Prod.snd θ ^ (4 - 1) ≤
        (Real.exp v / δ ^ 4) * ∏ j,
          fiberIn (finiteCoreNormalizedLaw p₀ A) univ (fun ω => (ω.2, C' j ω)) (θ, q j) :=
      finiteCoreNormalizedLaw_coord_product (by norm_num : 0 < 4) p₀ A hM Prod.snd C' hprod
    have hraw := finiteCoreCoordinateCode_product_decode (finiteCoreNormalizedLaw p₀ A)
      (finiteCoreNormalizedLaw_nonneg p₀ hp₀ A hM) univ Prod.snd C (by positivity : 0 ≤ Real.exp v / δ ^ 4)
      hnormalized θ q
    change fiberIn (Function.uncurry π) univ (fun ω => (ω.2, fun j => bin ρ (Q ω.1 ω.2 j))) (θ, q) *
      fiberIn (Function.uncurry π) univ Prod.snd θ ^ (4 - 1) ≤
        (Real.exp v / δ ^ 4) * ∏ j,
          fiberIn (Function.uncurry π) univ (fun ω => (ω.2, bin ρ (Q ω.1 ω.2 j))) (θ, q j) at hraw
    have htuple := fiberIn_coordinate_table π (fun P θ j => bin ρ (Q P θ j)) θ q
    have hscalar (j : Fin 4) := fiberIn_coordinate_table π (fun P θ => bin ρ (Q P θ j)) θ (q j)
    simp_rw [htuple, hscalar, fiberIn_label_table] at hraw
    exact hraw

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile.FiniteBlocks
