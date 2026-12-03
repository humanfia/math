/-
Adapted from: here:o040
Source: Submission/Obl/br3_transport_of_cap_bounds/FiniteCoverPushWeights.lean,
branch x0145 through eba1ea21. Earlier attributions are retained below.
-/

import Submission.Lib.BR3ABCTools.FiberMass
import Submission.Lib.BR3OriginalMiddle.GroupMassProduct

namespace Submission.Lib.BR3OriginalMiddle

open Finset Submission.Lib.BR3FiniteCore
open scoped Classical

/-- A finite prediction list pushes an old marginal to comparison
weights on the new observation. Each old mass is charged once per
predicted value, without any division by the new fiber mass. -/
noncomputable def finiteCoverPushWeight {S T : Type*} [DecidableEq T]
    (E : Finset S) (w : S → ℝ) (cover : S → Finset T) (a : T) : ℝ :=
  ∑ b ∈ E.filter (fun b => a ∈ cover b), w b

theorem finiteCoverPushWeight_nonneg {S T : Type*} [DecidableEq T]
    (E : Finset S) (w : S → ℝ) (cover : S → Finset T)
    (hw : ∀ b, 0 ≤ w b) (a : T) : 0 ≤ finiteCoverPushWeight E w cover a :=
  sum_nonneg fun b _ => hw b

/-- A prediction list of length at most `N` gives comparison weights
of total mass at most `N` times the original total mass. -/
theorem finiteCoverPushWeight_sum_le {S T : Type*} [DecidableEq S] [DecidableEq T]
    (E : Finset S) (w : S → ℝ) (cover : S → Finset T)
    (hw : ∀ b, 0 ≤ w b) {N : ℝ} (hN : 0 ≤ N)
    (hcard : ∀ b ∈ E, ((cover b).card : ℝ) ≤ N) (B : Finset T) :
    (∑ a ∈ B, finiteCoverPushWeight E w cover a) ≤ N * ∑ b ∈ E, w b := by
  let V := fun a => E.filter (fun b => a ∈ cover b)
  have hsub : B.biUnion V ⊆ E := by
    intro b hb
    obtain ⟨a, _, hba⟩ := mem_biUnion.mp hb
    exact (mem_filter.mp hba).1
  have hmult : ∀ b ∈ B.biUnion V, ((B.filter (fun a => b ∈ V a)).card : ℝ) ≤ N := by
    intro b hb
    have hsmall : B.filter (fun a => b ∈ V a) ⊆ cover b := by
      intro a ha
      exact (mem_filter.mp (mem_filter.mp ha).2).2
    exact (Nat.cast_le.mpr (card_le_card hsmall)).trans (hcard b (hsub hb))
  exact (Submission.Lib.BR3ABCTools.sum_fiber_mass_le_of_multiplicity B V w
    (fun b _ => hw b) hmult).trans
    (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hsub (fun b _ _ => hw b)) hN)

/-- Dividing by the prediction-list bound gives a normalized
comparison weight suitable for the accepted simultaneous floor lemma. -/
theorem finiteCoverPushWeight_div_sum_le_one {S T : Type*}
    [DecidableEq S] [DecidableEq T] (E : Finset S) (w : S → ℝ) (cover : S → Finset T)
    (hw : ∀ b, 0 ≤ w b) (hprob : ∑ b ∈ E, w b ≤ 1)
    {N : ℝ} (hN : 0 < N) (hcard : ∀ b ∈ E, ((cover b).card : ℝ) ≤ N)
    (B : Finset T) : (∑ a ∈ B, finiteCoverPushWeight E w cover a / N) ≤ 1 := by
  rw [← sum_div]
  apply (div_le_iff₀ hN).mpr
  exact (finiteCoverPushWeight_sum_le E w cover hw hN.le hcard B).trans
    (by simpa only [mul_one, one_mul] using mul_le_mul_of_nonneg_left hprob hN.le)

/-- A tuple product survives a bounded-list change of each group, with
comparison weights obtained from the named original marginals. -/
theorem tuple_product_finite_cover {Ω S T : Type*} [Fintype Ω]
    [DecidableEq S] [DecidableEq T] {k : ℕ}
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (old : Fin k → Ω → S) (new : Fin k → Ω → T)
    (cover : Fin k → S → Finset T)
    (hpredict : ∀ j ω, new j ω ∈ cover j (old j ω)) {K : ℝ}
    (hprod : ∀ a, fiberIn p univ (fun ω => fun j => old j ω) a ≤
      K * ∏ j, fiberIn p univ (old j) (a j)) (a : Fin k → T) :
    fiberIn p univ (fun ω => fun j => new j ω) a ≤ K * ∏ j,
      finiteCoverPushWeight (univ.image (old j)) (fiberIn p univ (old j)) (cover j) (a j) := by
  let W : Fin k → Finset S := fun j =>
    (univ.image (old j)).filter (fun b => a j ∈ cover j b)
  have hpoint : ∀ ω ∈ univ.filter (fun ω => (fun j => new j ω) = a),
      0 < p ω → ∀ j, old j ω ∈ W j := by
    intro ω hω _ j
    have heq := congrFun (mem_filter.mp hω).2 j
    apply mem_filter.mpr
    exact ⟨mem_image.mpr ⟨ω, mem_univ _, rfl⟩, heq ▸ hpredict j ω⟩
  have h := mass_le_product p hp (fun ω j => old j ω) (by norm_num : (0 : ℝ) ≤ 1)
    (by simpa only [mul_one] using hprod) W
    (univ.filter (fun ω => (fun j => new j ω) = a)) hpoint
  simpa only [fiberIn, mul_one, W, finiteCoverPushWeight] using h

/-- Normalized finite-cover weights introduce only the product of the
fixed list-length bounds into the named tuple comparison. -/
theorem tuple_product_finite_cover_normalized {Ω S T : Type*} [Fintype Ω]
    [DecidableEq S] [DecidableEq T] {k : ℕ}
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (old : Fin k → Ω → S) (new : Fin k → Ω → T)
    (cover : Fin k → S → Finset T)
    (hpredict : ∀ j ω, new j ω ∈ cover j (old j ω)) {K : ℝ}
    (hprod : ∀ a, fiberIn p univ (fun ω => fun j => old j ω) a ≤
      K * ∏ j, fiberIn p univ (old j) (a j))
    (N : Fin k → ℝ) (hN : ∀ j, 0 < N j) (a : Fin k → T) :
    fiberIn p univ (fun ω => fun j => new j ω) a ≤ (K * ∏ j, N j) * ∏ j,
      finiteCoverPushWeight (univ.image (old j)) (fiberIn p univ (old j)) (cover j) (a j) / N j := by
  have hNprod : (∏ j, N j) ≠ 0 := (prod_pos fun j _ => hN j).ne'
  convert tuple_product_finite_cover p hp old new cover hpredict hprod a using 1
  rw [prod_div_distrib]
  field_simp

end Submission.Lib.BR3OriginalMiddle
