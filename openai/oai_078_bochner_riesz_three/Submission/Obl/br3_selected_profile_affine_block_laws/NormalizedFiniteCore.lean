/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/NormalizedFiniteCore.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit d0db9c033091c297f2c2d84711a88e0052aebd62.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/NormalizedFiniteCore.lean. Written in this workspace; all nested original attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 3bbce5cd8932204e7691f3a4f7847bd12acee9b6.
Source: Submission/Obl/br3_transport_of_cap_bounds/NormalizedFiniteCore.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.FiniteProductCore

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset
open Submission.Lib.BR3FiniteCore
open scoped Classical

variable {Ω : Type*} [Fintype Ω]

/-- Normalize the SINGLE final restriction, after both likelihood cuts
and all marginal floors. -/
noncomputable def finiteCoreNormalizedLaw (p : Ω → ℝ) (A : Finset Ω) (ω : Ω) : ℝ :=
  (if ω ∈ A then p ω else 0) / setMass p A

lemma finiteCore_fiberIn_eq_indicator {S : Type*} [DecidableEq S]
    (p : Ω → ℝ) (A : Finset Ω) (x : Ω → S) (s : S) :
    fiberIn p A x s = ∑ ω, if ω ∈ A ∧ x ω = s then p ω else 0 := by
  change setMass p (A.filter (fun ω => x ω = s)) = _
  rw [finiteCore_setMass_eq_indicator]
  simp only [mem_filter]

theorem finiteCoreNormalizedLaw_nonneg (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (A : Finset Ω) (hM : 0 < setMass p A) (ω : Ω) : 0 ≤ finiteCoreNormalizedLaw p A ω := by
  unfold finiteCoreNormalizedLaw
  apply div_nonneg _ hM.le
  split_ifs
  · exact hp ω
  · exact le_rfl

theorem finiteCoreNormalizedLaw_total (p : Ω → ℝ) (A : Finset Ω) (hM : 0 < setMass p A) :
    ∑ ω, finiteCoreNormalizedLaw p A ω = 1 := by
  unfold finiteCoreNormalizedLaw
  rw [← sum_div, ← finiteCore_setMass_eq_indicator, div_self hM.ne']

theorem finiteCoreNormalizedLaw_fiber {S : Type*} [DecidableEq S]
    (p : Ω → ℝ) (A : Finset Ω) (x : Ω → S) (s : S) :
    fiberIn (finiteCoreNormalizedLaw p A) univ x s = fiberIn p A x s / setMass p A := by
  rw [finiteCore_fiberIn_eq_indicator, finiteCore_fiberIn_eq_indicator, sum_div]
  apply sum_congr rfl
  intro ω _
  by_cases hA : ω ∈ A <;> by_cases hx : x ω = s <;>
    simp only [finiteCoreNormalizedLaw, mem_univ, true_and, hA, hx, and_true, and_false,
      true_and, false_and, ite_true, ite_false, zero_div]

theorem finiteCoreNormalizedLaw_domination (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (A : Finset Ω) (hM : 0 < setMass p A) (ω : Ω) :
    finiteCoreNormalizedLaw p A ω ≤ (setMass p A)⁻¹ * p ω := by
  unfold finiteCoreNormalizedLaw
  rw [div_eq_mul_inv, mul_comm]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hM.le)
  split_ifs
  · exact le_rfl
  · exact hp ω

theorem finiteCoreNormalizedLaw_pair_product
    {P Θ : Type*} [DecidableEq P] [DecidableEq Θ]
    (p : Ω → ℝ) (A : Finset Ω) (hM : 0 < setMass p A)
    (particle : Ω → P) (θ : Ω → Θ) {K : ℝ}
    (hprod : ∀ x t, fiberIn p A (fun ω => (particle ω, θ ω)) (x, t) ≤
      K * fiberIn p A particle x * fiberIn p A θ t) (x : P) (t : Θ) :
    fiberIn (finiteCoreNormalizedLaw p A) univ (fun ω => (particle ω, θ ω)) (x, t) ≤
      K * setMass p A * fiberIn (finiteCoreNormalizedLaw p A) univ particle x *
        fiberIn (finiteCoreNormalizedLaw p A) univ θ t := by
  simp_rw [finiteCoreNormalizedLaw_fiber]
  calc
    _ ≤ (K * fiberIn p A particle x * fiberIn p A θ t) / setMass p A :=
      div_le_div_of_nonneg_right (hprod x t) hM.le
    _ = _ := by field_simp

theorem finiteCoreNormalizedLaw_coord_product
    {Θ Q : Type*} [DecidableEq Θ] [DecidableEq Q] {k : ℕ} (hk : 0 < k)
    (p : Ω → ℝ) (A : Finset Ω) (hM : 0 < setMass p A)
    (θ : Ω → Θ) (C : Fin k → Ω → Q) {K : ℝ}
    (hprod : ∀ t q, fiberIn p A (fun ω => (θ ω, fun j => C j ω)) (t, q) *
      fiberIn p A θ t ^ (k - 1) ≤
      K * ∏ j, fiberIn p A (fun ω => (θ ω, C j ω)) (t, q j))
    (t : Θ) (q : Fin k → Q) :
    fiberIn (finiteCoreNormalizedLaw p A) univ (fun ω => (θ ω, fun j => C j ω)) (t, q) *
      fiberIn (finiteCoreNormalizedLaw p A) univ θ t ^ (k - 1) ≤
      K * ∏ j, fiberIn (finiteCoreNormalizedLaw p A) univ (fun ω => (θ ω, C j ω)) (t, q j) := by
  simp_rw [finiteCoreNormalizedLaw_fiber, div_pow, prod_div_distrib]
  simp only [prod_const, card_univ, Fintype.card_fin]
  have hpow : setMass p A ^ k = setMass p A ^ (k - 1) * setMass p A := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
  calc
    _ = (fiberIn p A (fun ω => (θ ω, fun j => C j ω)) (t, q) *
        fiberIn p A θ t ^ (k - 1)) / setMass p A ^ k := by
          rw [hpow]
          field_simp
    _ ≤ (K * ∏ j, fiberIn p A (fun ω => (θ ω, C j ω)) (t, q j)) / setMass p A ^ k :=
      div_le_div_of_nonneg_right (hprod t q) (pow_nonneg hM.le k)
    _ = _ := by rw [mul_div_assoc]

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
