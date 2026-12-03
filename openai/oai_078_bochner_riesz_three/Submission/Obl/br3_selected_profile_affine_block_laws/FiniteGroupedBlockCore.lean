/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/FiniteGroupedBlockCore.lean.
Relocated to o210 by x0839; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 0211b4b5bccfbde80fb73c6ea0561f61f94ebdfa.
Source: Submission/Obl/br3_transport_of_cap_bounds/FiniteGroupedBlockCore.lean. All previous attributions retained below.
Relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.ConditionalBlockInformation
import Submission.Obl.br3_selected_profile_affine_block_laws.FiniteCorePrefixRatios

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile.FiniteBlocks

open Finset
open Submission.Lib.BR3FiniteCore
open scoped Classical

variable {np nl k : ℕ} {S ι : Type} [DecidableEq S] [Fintype ι]
  {V : ι → Type} [∀ i, DecidableEq (V i)]

/-- Actual original divergence against the conditional product of the
GROUP observations, recoded internally on one common finite alphabet. -/
noncomputable def groupedBlockDivergence (p : Fin np → Fin nl → ℝ)
    (C : Fin k → (Fin np × Fin nl) → S) : ℝ :=
  coordinateTableDivergence p (fun j P θ => finiteCoreCoordinateCode C j (P, θ))

/-- One final core for arbitrary joint coordinate groups and arbitrary
extra prefix floors. Products use the marginals of this same core. -/
structure FiniteGroupedBlockCore (p : Fin np → Fin nl → ℝ)
    (C : Fin k → (Fin np × Fin nl) → S) (F : ∀ i, (Fin np × Fin nl) → V i)
    (H : Finset (Fin np × Fin nl)) (v δ : ℝ) where
  retained : Finset (Fin np × Fin nl)
  subset : retained ⊆ H
  mass_half : 1 / 2 ≤ setMass (Function.uncurry p) retained
  label_floor : ∀ θ, fiberIn (Function.uncurry p) retained Prod.snd θ = 0 ∨
    δ * labelMarginal p θ ≤ fiberIn (Function.uncurry p) retained Prod.snd θ
  prefix_floor : ∀ i a, fiberIn (Function.uncurry p) retained (F i) a = 0 ∨
    δ * fiberIn (Function.uncurry p) univ (F i) a ≤ fiberIn (Function.uncurry p) retained (F i) a
  pair : ∀ P θ, normalizedPairCoreLaw p retained P θ ≤
    (Real.exp v / δ ^ 2) * pointMarginal (normalizedPairCoreLaw p retained) P *
      labelMarginal (normalizedPairCoreLaw p retained) θ
  product : ∀ θ (q : Fin k → S),
    colMass (normalizedPairCoreLaw p retained) θ (fun P j => C j (P, θ)) q *
      labelMarginal (normalizedPairCoreLaw p retained) θ ^ (k - 1) ≤
        (Real.exp v / δ ^ k) * ∏ j,
          colMass (normalizedPairCoreLaw p retained) θ (fun P => C j (P, θ)) (q j)

/-- Tied groups require three floors, rather than an unjustified four
scalar-coordinate product. Every tested parameter numerator and parent
may be included among F before choosing the one final restriction. -/
theorem exists_finiteGroupedBlockCore (hk : 0 < k)
    (p : Fin np → Fin nl → ℝ) (hp : ∀ P θ, 0 ≤ p P θ) (hp1 : ∑ P, ∑ θ, p P θ = 1)
    (C : Fin k → (Fin np × Fin nl) → S) (F : ∀ i, (Fin np × Fin nl) → V i)
    (H : Finset (Fin np × Fin nl)) {ζ v δ : ℝ}
    (hH : 1 - ζ ≤ setMass (Function.uncurry p) H) (hv : 0 < v) (hδ : 0 < δ)
    (hbudget : 1 / 2 ≤ 1 - ζ -
      (blockPairDivergence p + groupedBlockDivergence p C + 2) / v -
        δ * (k + 2 + Fintype.card ι)) :
    Nonempty (FiniteGroupedBlockCore p C F H v δ) := by
  let p₀ := Function.uncurry p
  let C' := finiteCoreCoordinateCode C
  have hp₀ : ∀ ω, 0 ≤ p₀ ω := fun ω => hp ω.1 ω.2
  have hp₀1 : ∑ ω, p₀ ω = 1 := by
    simpa only [p₀, Fintype.sum_prod_type, Function.uncurry_apply_pair] using hp1
  obtain ⟨A, hAH, hmass, hpair, hprod, hprefix, _, hlabel, _⟩ :=
    exists_finite_product_core hk p₀ hp₀ hp₀1 Prod.fst Prod.snd C' F H hH hv hδ
  have hMhalf : 1 / 2 ≤ setMass p₀ A := hbudget.trans (by
    simpa only [blockPairDivergence, groupedBlockDivergence, coordinateTableDivergence, p₀, C'] using hmass)
  have hM : 0 < setMass p₀ A := by linarith only [hMhalf]
  have hM1 : setMass p₀ A ≤ 1 :=
    (sum_le_univ_sum_of_nonneg hp₀).trans_eq hp₀1
  let π := normalizedPairCoreLaw p A
  have hπ : ∀ P θ, 0 ≤ π P θ := normalizedPairCoreLaw_nonneg hp A hM
  refine ⟨⟨A, hAH, hMhalf, ?_, hprefix, ?_, ?_⟩⟩
  · intro θ
    simpa only [p₀, fiberIn_label_table] using hlabel θ
  · intro P θ
    have h := finiteCoreNormalizedLaw_pair_product p₀ A hM Prod.fst Prod.snd hpair P θ
    change fiberIn (Function.uncurry π) univ (fun ω => (ω.1, ω.2)) (P, θ) ≤
      (Real.exp v / δ ^ 2) * setMass p₀ A * fiberIn (Function.uncurry π) univ Prod.fst P *
        fiberIn (Function.uncurry π) univ Prod.snd θ at h
    rw [fiberIn_pair_table, fiberIn_particle_table, fiberIn_label_table] at h
    have hcoef : Real.exp v / δ ^ 2 * setMass p₀ A ≤ Real.exp v / δ ^ 2 := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hM1 (by positivity : 0 ≤ Real.exp v / δ ^ 2)
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcoef (pointMarginal_nonneg hπ P)) (labelMarginal_nonneg hπ θ))
  · intro θ q
    have hnormalized := finiteCoreNormalizedLaw_coord_product hk p₀ A hM Prod.snd C' hprod
    have hraw := finiteCoreCoordinateCode_product_decode (finiteCoreNormalizedLaw p₀ A)
      (finiteCoreNormalizedLaw_nonneg p₀ hp₀ A hM) univ Prod.snd C
      (by positivity : 0 ≤ Real.exp v / δ ^ k) hnormalized θ q
    change fiberIn (Function.uncurry π) univ (fun ω => (ω.2, fun j => C j ω)) (θ, q) *
      fiberIn (Function.uncurry π) univ Prod.snd θ ^ (k - 1) ≤
        (Real.exp v / δ ^ k) * ∏ j,
          fiberIn (Function.uncurry π) univ (fun ω => (ω.2, C j ω)) (θ, q j) at hraw
    have htuple := fiberIn_coordinate_table π (fun P θ j => C j (P, θ)) θ q
    have hscalar (j : Fin k) := fiberIn_coordinate_table π (fun P θ => C j (P, θ)) θ (q j)
    simp_rw [htuple, hscalar, fiberIn_label_table] at hraw
    exact hraw

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile.FiniteBlocks
