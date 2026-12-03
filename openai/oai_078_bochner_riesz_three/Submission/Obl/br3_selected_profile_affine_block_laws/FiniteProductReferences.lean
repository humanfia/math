/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/FiniteProductReferences.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit d0db9c033091c297f2c2d84711a88e0052aebd62.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/FiniteProductReferences.lean. Written in this workspace; all nested original attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 3bbce5cd8932204e7691f3a4f7847bd12acee9b6.
Source: Submission/Obl/br3_transport_of_cap_bounds/FiniteProductReferences.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.ObservationLikelihoodCore

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset
open Submission.Lib.BR3FiniteCore
open scoped Classical

variable {Ω P Θ Q : Type*} [Fintype Ω] [Fintype P] [Fintype Θ] [Fintype Q]
  [DecidableEq P] [DecidableEq Θ] [DecidableEq Q]

lemma finiteCore_fiber_total {S : Type*} [Fintype S] [DecidableEq S]
    (p : Ω → ℝ) (x : Ω → S) : (∑ s, fiberIn p univ x s) = ∑ ω, p ω := by
  simpa only [mul_one, ← finiteCore_fiberIn_eq_information] using
    Submission.Lib.BR3PacketFinite.Information.fiber_sum_mul p x (fun _ => 1)

lemma finiteCore_fiber_row_sum (p : Ω → ℝ) (θ : Ω → Θ) (C : Ω → Q) (t : Θ) :
    (∑ q, fiberIn p univ (fun ω => (θ ω, C ω)) (t, q)) = fiberIn p univ θ t := by
  unfold fiberIn
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro ω _
  by_cases h : θ ω = t
  · simp [Prod.mk.injEq, h, eq_comm]
  · simp [Prod.mk.injEq, h, Ne.symm h]

/-- The independent reference is built from the ORIGINAL particle and
label marginals. -/
noncomputable def pairProductReference (p : Ω → ℝ) (particle : Ω → P) (θ : Ω → Θ)
    (s : P × Θ) : ℝ := fiberIn p univ particle s.1 * fiberIn p univ θ s.2

theorem pairProductReference_nonneg (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (particle : Ω → P) (θ : Ω → Θ) (s : P × Θ) :
    0 ≤ pairProductReference p particle θ s :=
  mul_nonneg (fiberIn_nonneg hp _ _ _) (fiberIn_nonneg hp _ _ _)

theorem pairProductReference_total (p : Ω → ℝ) (hp1 : ∑ ω, p ω = 1)
    (particle : Ω → P) (θ : Ω → Θ) : ∑ s, pairProductReference p particle θ s = 1 := by
  simp only [pairProductReference, Fintype.sum_prod_type, ← mul_sum,
    finiteCore_fiber_total, hp1, mul_one]

theorem pairProductReference_ac (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (particle : Ω → P) (θ : Ω → Θ) (s : P × Θ)
    (hzero : pairProductReference p particle θ s = 0) :
    fiberIn p univ (fun ω => (particle ω, θ ω)) s = 0 := by
  by_contra hne
  have hpos := lt_of_le_of_ne (fiberIn_nonneg hp univ (fun ω => (particle ω, θ ω)) s) (Ne.symm hne)
  have hP := fiberIn_le_fiberIn_comp hp univ (fun ω => (particle ω, θ ω)) Prod.fst s
  have hθ := fiberIn_le_fiberIn_comp hp univ (fun ω => (particle ω, θ ω)) Prod.snd s
  have : 0 < pairProductReference p particle θ s :=
    mul_pos (hpos.trans_le hP) (hpos.trans_le hθ)
  exact this.ne' hzero

/-- The coordinate reference lives on the OBSERVED label/tuple space.
Null label fibers have zero reference mass. The label weight is included
once; the coordinate factors are conditional probabilities. -/
noncomputable def coordinateProductReference {k : ℕ} (p : Ω → ℝ)
    (θ : Ω → Θ) (C : Fin k → Ω → Q) (s : Θ × (Fin k → Q)) : ℝ :=
  fiberIn p univ θ s.1 *
    ∏ j, (fiberIn p univ (fun ω => (θ ω, C j ω)) (s.1, s.2 j) / fiberIn p univ θ s.1)

theorem coordinateProductReference_nonneg {k : ℕ} (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (θ : Ω → Θ) (C : Fin k → Ω → Q) (s : Θ × (Fin k → Q)) :
    0 ≤ coordinateProductReference p θ C s := by
  apply mul_nonneg (fiberIn_nonneg hp _ _ _)
  apply prod_nonneg
  intro j _
  exact div_nonneg (fiberIn_nonneg hp _ _ _) (fiberIn_nonneg hp _ _ _)

theorem coordinateProductReference_row_sum {k : ℕ} (p : Ω → ℝ)
    (θ : Ω → Θ) (C : Fin k → Ω → Q) (t : Θ) :
    (∑ q : Fin k → Q, coordinateProductReference p θ C (t, q)) = fiberIn p univ θ t := by
  unfold coordinateProductReference
  dsimp only
  rw [← mul_sum, ← Fintype.prod_sum
    (fun j q => fiberIn p univ (fun ω => (θ ω, C j ω)) (t, q) / fiberIn p univ θ t)]
  by_cases hzero : fiberIn p univ θ t = 0
  · simp only [hzero, zero_mul]
  · have hrow : ∀ j, (∑ q, fiberIn p univ (fun ω => (θ ω, C j ω)) (t, q) /
        fiberIn p univ θ t) = 1 := by
      intro j
      rw [← sum_div, finiteCore_fiber_row_sum, div_self hzero]
    simp only [hrow, prod_const_one, mul_one]

theorem coordinateProductReference_total {k : ℕ} (p : Ω → ℝ) (hp1 : ∑ ω, p ω = 1)
    (θ : Ω → Θ) (C : Fin k → Ω → Q) : ∑ s, coordinateProductReference p θ C s = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [coordinateProductReference_row_sum]
  exact (finiteCore_fiber_total p θ).trans hp1

theorem coordinateProductReference_ac {k : ℕ} (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (θ : Ω → Θ) (C : Fin k → Ω → Q) (s : Θ × (Fin k → Q))
    (hzero : coordinateProductReference p θ C s = 0) :
    fiberIn p univ (fun ω => (θ ω, fun j => C j ω)) s = 0 := by
  by_contra hne
  have hpos := lt_of_le_of_ne (fiberIn_nonneg hp univ (fun ω => (θ ω, fun j => C j ω)) s)
    (Ne.symm hne)
  have hθ := fiberIn_le_fiberIn_comp hp univ (fun ω => (θ ω, fun j => C j ω)) Prod.fst s
  have hθpos : 0 < fiberIn p univ θ s.1 := hpos.trans_le hθ
  have hcoords : ∀ j, 0 < fiberIn p univ (fun ω => (θ ω, C j ω)) (s.1, s.2 j) := by
    intro j
    exact hpos.trans_le (fiberIn_le_fiberIn_comp hp univ
      (fun ω => (θ ω, fun j => C j ω)) (fun u => (u.1, u.2 j)) s)
  have : 0 < coordinateProductReference p θ C s := by
    apply mul_pos hθpos
    apply prod_pos
    intro j _
    exact div_pos (hcoords j) hθpos
  exact this.ne' hzero

/-- The conditional reference has exactly `k` coordinate factors and
`k-1` cancelled label factors. -/
theorem coordinateProductReference_balance {k : ℕ} (hk : 0 < k) (p : Ω → ℝ)
    (θ : Ω → Θ) (C : Fin k → Ω → Q) (t : Θ) (q : Fin k → Q)
    (ht : fiberIn p univ θ t ≠ 0) :
    coordinateProductReference p θ C (t, q) * fiberIn p univ θ t ^ (k - 1) =
      ∏ j, fiberIn p univ (fun ω => (θ ω, C j ω)) (t, q j) := by
  unfold coordinateProductReference
  rw [prod_div_distrib]
  simp only [prod_const, card_univ, Fintype.card_fin]
  have hk' : k = (k - 1) + 1 := by omega
  conv_lhs => arg 1; arg 2; arg 2; rw [hk', pow_succ]
  field_simp

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
