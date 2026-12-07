-- Adapted from: here:o004
import Mathlib.Algebra.DirectSum.Module
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Algebraic character decomposition for locally periodic operators

The stalk calculation in Lemma 6.1 of the supplied Hilbert--Smith paper
uses an algebraic direct sum, without any finite dimension assumption on
the stalk. An operator for which every vector is fixed by some `p^k` has
exactly this decomposition. The proof uses the coprime polynomial kernel
decomposition in Mathlib.
-/

namespace Submission.Lib.HS304SheafCharacters

open scoped Submission.Lib.HS304SheafCharacters

open Polynomial
open scoped BigOperators

section PolynomialKernels

variable {K V : Type*} [Field K] [DecidableEq K] [AddCommGroup V] [Module K V]

/-- Distinct linear factors give a sum of eigenspaces, in arbitrary dimension. -/
theorem ker_aeval_prod_X_sub_C (T : Module.End K V) (s : Finset K) :
    LinearMap.ker (aeval T (∏ a ∈ s, (X - C a))) =
      ⨆ a ∈ s, T.eigenspace a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have hone : (1 : Module.End K V) = LinearMap.id := rfl
      simp [hone]
  | @insert a s ha ih =>
      have hcop : IsCoprime (X - C a) (∏ b ∈ s, (X - C b)) := by
        apply IsCoprime.prod_right
        intro b hb
        exact isCoprime_X_sub_C_of_isUnit_sub
          (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (by rintro rfl; exact ha hb)))
      rw [Finset.prod_insert ha,
        ← sup_ker_aeval_eq_ker_aeval_mul_of_coprime T hcop, ih]
      simp only [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
        ← Module.End.eigenspace_def, Finset.mem_insert, iSup_or, iSup_sup_eq,
        iSup_iSup_eq_left]

/-- A split separable monic polynomial cuts out the sum of its root eigenspaces. -/
theorem ker_aeval_eq_iSup_eigenspace (T : Module.End K V) (P : K[X])
    (hmonic : P.Monic) (hsplit : P.Splits) (hsep : P.Separable) :
    LinearMap.ker (aeval T P) = ⨆ a ∈ P.roots.toFinset, T.eigenspace a := by
  classical
  have hprod : P = ∏ a ∈ P.roots.toFinset, (X - C a) := by
    calc
      P = (P.roots.map (X - C ·)).prod := hsplit.eq_prod_roots_of_monic hmonic
      _ = ∏ a ∈ P.roots.toFinset, (X - C a) := by
        rw [← Multiset.toFinset_eq (Polynomial.nodup_roots hsep), Finset.prod_mk]
  conv_lhs => rw [hprod, ker_aeval_prod_X_sub_C]

variable [IsAlgClosed K] [CharZero K]

/-- Vectors fixed by `T^m` are spanned by eigenvectors with `m`th-root eigenvalues. -/
theorem fixed_pow_le_iSup_eigenspace (T : Module.End K V) (m : ℕ) (hm : 0 < m) :
    LinearMap.ker (T ^ m - 1) ≤ ⨆ a : {a : K // a ^ m = 1}, T.eigenspace a.1 := by
  classical
  have hP : X ^ m - 1 = (X ^ m - C (1 : K)) := by simp
  have hker := ker_aeval_eq_iSup_eigenspace T (X ^ m - 1)
    (monic_X_pow_sub_C (1 : K) hm.ne') (IsAlgClosed.splits _)
    (by rw [hP]; exact separable_X_pow_sub_C 1 (Nat.cast_ne_zero.mpr hm.ne') one_ne_zero)
  simp only [map_sub, map_pow, aeval_X, map_one] at hker
  rw [hker]
  refine iSup_le fun a => iSup_le fun ha => ?_
  have haroot : a ^ m = 1 := by
    have := (mem_roots (show (X ^ m - 1 : K[X]) ≠ 0 by
      exact (monic_X_pow_sub_C (1 : K) hm.ne').ne_zero)).mp
      (Multiset.mem_toFinset.mp ha)
    simpa [Polynomial.IsRoot, sub_eq_zero] using this
  exact le_iSup (fun a : {a : K // a ^ m = 1} => T.eigenspace a.1) ⟨a, haroot⟩

end PolynomialKernels

/-- The scalar indices that can occur in a locally `p`-power-periodic representation. -/
abbrev PowerRoot (K : Type*) [Monoid K] (p : ℕ) := {a : K // ∃ k : ℕ, a ^ (p ^ k) = 1}

section LocallyPeriodic

variable {K V : Type*} [Field K] [DecidableEq K] [IsAlgClosed K] [CharZero K]
  [AddCommGroup V] [Module K V]

/-- Spanning by the `p`-power root eigenspaces is an elementwise assertion;
the space and the collection of eigenvalues may both be infinite dimensional. -/
theorem iSup_powerRoot_eigenspace_eq_top (p : ℕ) (hp : 0 < p) (T : Module.End K V)
    (hT : ∀ x : V, ∃ k : ℕ, (T ^ (p ^ k)) x = x) :
    (⨆ a : PowerRoot K p, T.eigenspace a.1) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨k, hk⟩ := hT x
  have hfix : x ∈ LinearMap.ker (T ^ (p ^ k) - 1) := by
    simpa only [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
      using hk
  have hle : (⨆ a : {a : K // a ^ (p ^ k) = 1}, T.eigenspace a.1) ≤
      ⨆ a : PowerRoot K p, T.eigenspace a.1 := by
    exact iSup_le fun a => le_iSup (fun a : PowerRoot K p => T.eigenspace a.1)
      ⟨a.1, k, a.2⟩
  exact hle (fixed_pow_le_iSup_eigenspace T (p ^ k) (pow_pos hp k) hfix)

/-- The character decomposition is an algebraic internal direct sum. -/
theorem powerRoot_eigenspaces_isInternal (p : ℕ) (hp : 0 < p) (T : Module.End K V)
    (hT : ∀ x : V, ∃ k : ℕ, (T ^ (p ^ k)) x = x) :
    DirectSum.IsInternal (fun a : PowerRoot K p => T.eigenspace a.1) := by
  classical
  exact DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (T.eigenspaces_iSupIndep.comp Subtype.val_injective)
    (iSup_powerRoot_eigenspace_eq_top p hp T hT)

/-- The same internal sum in the linear-map form used by linear equivalences. -/
theorem powerRoot_coeLinearMap_bijective (p : ℕ) (hp : 0 < p) (T : Module.End K V)
    (hT : ∀ x : V, ∃ k : ℕ, (T ^ (p ^ k)) x = x) :
    Function.Bijective (DirectSum.coeLinearMap (fun a : PowerRoot K p => T.eigenspace a.1)) :=
  powerRoot_eigenspaces_isInternal p hp T hT

end LocallyPeriodic

end Submission.Lib.HS304SheafCharacters
