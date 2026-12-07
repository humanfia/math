/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/FiniteBlockTable.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit d0db9c033091c297f2c2d84711a88e0052aebd62.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/FiniteBlockTable.lean. Written in this workspace; all nested original attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 1b85da7461792b52846f51f5ea9054f641124932.
Source: Submission/Obl/br3_transport_of_cap_bounds/FiniteBlockTable.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.FiniteBlockLaw
import Submission.Obl.br3_selected_profile_affine_block_laws.NormalizedFiniteCore
import Submission.Obl.br3_selected_profile_affine_block_laws.FiniteCoreCoordinateCode

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile.FiniteBlocks

open Finset
open Submission.Lib.BR3FiniteCore
open scoped Classical

variable {np nl : ℕ}

/-- The single retained core, on the original finite point-label pair space. -/
noncomputable def normalizedPairCoreLaw (p : Fin np → Fin nl → ℝ)
    (A : Finset (Fin np × Fin nl)) (P : Fin np) (θ : Fin nl) : ℝ :=
  finiteCoreNormalizedLaw (Function.uncurry p) A (P, θ)

lemma normalizedPairCoreLaw_nonneg {p : Fin np → Fin nl → ℝ} (hp : ∀ P θ, 0 ≤ p P θ)
    (A : Finset (Fin np × Fin nl)) (hM : 0 < setMass (Function.uncurry p) A) (P : Fin np) (θ : Fin nl) :
    0 ≤ normalizedPairCoreLaw p A P θ :=
  finiteCoreNormalizedLaw_nonneg (Function.uncurry p) (fun ω => hp ω.1 ω.2) A hM (P, θ)

lemma normalizedPairCoreLaw_total (p : Fin np → Fin nl → ℝ)
    (A : Finset (Fin np × Fin nl)) (hM : 0 < setMass (Function.uncurry p) A) :
    ∑ P, ∑ θ, normalizedPairCoreLaw p A P θ = 1 := by
  simpa only [Fintype.sum_prod_type, normalizedPairCoreLaw] using
    finiteCoreNormalizedLaw_total (Function.uncurry p) A hM

lemma fiberIn_particle_table (p : Fin np → Fin nl → ℝ) (P : Fin np) :
    fiberIn (Function.uncurry p) univ Prod.fst P = pointMarginal p P := by
  simp only [fiberIn, sum_filter, Fintype.sum_prod_type, pointMarginal, Function.uncurry_apply_pair]
  rw [sum_comm]
  simp

lemma fiberIn_label_table (p : Fin np → Fin nl → ℝ) (θ : Fin nl) :
    fiberIn (Function.uncurry p) univ Prod.snd θ = labelMarginal p θ := by
  simp [fiberIn, sum_filter, Fintype.sum_prod_type, labelMarginal]

lemma fiberIn_pair_table (p : Fin np → Fin nl → ℝ) (P : Fin np) (θ : Fin nl) :
    fiberIn (Function.uncurry p) univ (fun ω => (ω.1, ω.2)) (P, θ) = p P θ := by
  simp [fiberIn, sum_filter, Fintype.sum_prod_type, Prod.mk.injEq, ite_and]

lemma fiberIn_coordinate_table {Q : Type*} [DecidableEq Q]
    (p : Fin np → Fin nl → ℝ) (F : Fin np → Fin nl → Q) (θ : Fin nl) (q : Q) :
    fiberIn (Function.uncurry p) univ (fun ω => (ω.2, F ω.1 ω.2)) (θ, q) =
      colMass p θ (fun P => F P θ) q := by
  simp only [fiberIn, colMass, sum_filter, Fintype.sum_prod_type, Prod.mk.injEq]
  apply sum_congr rfl
  intro P _
  rw [sum_eq_single θ]
  · simp
  · intro θ' _ hne
    simp only [hne, false_and, ite_false]
  · intro h
    exact (h (mem_univ θ)).elim

lemma fiberIn_label_observation_table {Q : Type*} [DecidableEq Q]
    (p : Fin np → Fin nl → ℝ) (F : Fin nl → Q) (q : Q) :
    fiberIn (Function.uncurry p) univ (fun ω => F ω.2) q = fiberIn (labelMarginal p) univ F q := by
  simp only [fiberIn, labelMarginal, sum_filter, Fintype.sum_prod_type, Function.uncurry_apply_pair]
  rw [sum_comm]
  apply sum_congr rfl
  intro θ _
  by_cases h : F θ = q <;> simp only [h, ite_true, ite_false, sum_const_zero]

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile.FiniteBlocks
