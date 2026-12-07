/-
Adapted from: here:o040
Source: Submission/Obl/br3_transport_of_cap_bounds/WeightedParentSelection.lean,
branch x0145 through f1e1d91f (OriginalFrameProducts from the same session).
Earlier attributions are retained below.
-/

import Submission.Lib.BR3OriginalMiddle.ParentProductFloors

namespace Submission.Lib.BR3OriginalMiddle

open Finset Submission.Lib.BR3FiniteCore
open scoped Classical

/-- Choose a whole ORIGINAL parent which is large relative to its named
floor reference and carries enough of a later dominated population.
The original point law inside that parent is never changed. -/
theorem exists_dominated_reference_parent {Ω C : Type*} [Fintype Ω] [DecidableEq C]
    (p q : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (_hq : ∀ ω, 0 ≤ q ω)
    (hp1 : ∑ ω, p ω = 1) (hq1 : ∑ ω, q ω = 1)
    (F : Ω → C) (w : C → ℝ) (_hw : ∀ c, 0 ≤ w c)
    (hw1 : ∀ S : Finset C, ∑ c ∈ S, w c ≤ 1)
    {D δ : ℝ} (hD : 0 ≤ D) (hδ : 0 ≤ δ) (hbudget : D * δ ≤ 1 / 4)
    (hdom : ∀ ω, q ω ≤ D * p ω) :
    ∃ ω, 0 < fiberIn p univ F (F ω) ∧
      0 < fiberIn q univ F (F ω) ∧
      fiberIn p univ F (F ω) ≤ 2 * fiberIn q univ F (F ω) ∧
      δ * w (F ω) ≤ fiberIn p univ F (F ω) := by
  let B := univ.image F
  let good := B.filter (fun c => δ * w c ≤ fiberIn p univ F c)
  let bad := B.filter (fun c => ¬δ * w c ≤ fiberIn p univ F c)
  have hsum (r : Ω → ℝ) : (∑ c ∈ B, fiberIn r univ F c) = ∑ ω, r ω := by
    rw [← finiteCore_pullback_mass]
    have hf : univ.filter (fun ω => F ω ∈ B) = univ :=
      filter_true_of_mem (fun ω _ => mem_image_of_mem F (mem_univ ω))
    rw [hf]
    rfl
  have hfdom (c : C) : fiberIn q univ F c ≤ D * fiberIn p univ F c := by
    unfold fiberIn
    rw [mul_sum]
    exact sum_le_sum (fun ω _ => hdom ω)
  have hbadp : (∑ c ∈ bad, fiberIn p univ F c) ≤ δ := by
    calc
      _ ≤ ∑ c ∈ bad, δ * w c := sum_le_sum (fun c hc => (not_le.mp (mem_filter.mp hc).2).le)
      _ = δ * ∑ c ∈ bad, w c := (mul_sum _ _ _).symm
      _ ≤ δ * 1 := mul_le_mul_of_nonneg_left (hw1 bad) hδ
      _ = δ := mul_one δ
  have hbadq : (∑ c ∈ bad, fiberIn q univ F c) ≤ 1 / 4 := by
    calc
      _ ≤ D * ∑ c ∈ bad, fiberIn p univ F c := by
        rw [mul_sum]
        exact sum_le_sum (fun c _ => hfdom c)
      _ ≤ D * δ := mul_le_mul_of_nonneg_left hbadp hD
      _ ≤ _ := hbudget
  have hsplit : (∑ c ∈ good, fiberIn q univ F c) + (∑ c ∈ bad, fiberIn q univ F c) = 1 := by
    rw [show good = B.filter (fun c => δ * w c ≤ fiberIn p univ F c) from rfl,
      show bad = B.filter (fun c => ¬δ * w c ≤ fiberIn p univ F c) from rfl,
      sum_filter_add_sum_filter_not, hsum, hq1]
  have hgood : 3 / 4 ≤ ∑ c ∈ good, fiberIn q univ F c := by linarith only [hsplit, hbadq]
  have hgoodp : (∑ c ∈ good, fiberIn p univ F c) ≤ 1 := by
    calc
      _ ≤ ∑ c ∈ B, fiberIn p univ F c := sum_le_sum_of_subset_of_nonneg
        (filter_subset _ _) (fun c _ _ => fiberIn_nonneg hp _ _ _)
      _ = 1 := by rw [hsum, hp1]
  have hex : ∃ c ∈ good, 0 < fiberIn q univ F c ∧
      fiberIn p univ F c ≤ 2 * fiberIn q univ F c := by
    by_contra! hnone
    have hle : (∑ c ∈ good, fiberIn q univ F c) ≤
        (1 / 2) * ∑ c ∈ good, fiberIn p univ F c := by
      rw [mul_sum]
      apply sum_le_sum
      intro c hc
      by_cases hqc : 0 < fiberIn q univ F c
      · have h := hnone c hc hqc
        linarith
      · have hp0 := fiberIn_nonneg hp univ F c
        linarith [not_lt.mp hqc]
    linarith only [hle, hgood, hgoodp]
  obtain ⟨c, hc, hqc, hheavy⟩ := hex
  obtain ⟨ω, _, rfl⟩ := mem_image.mp (mem_filter.mp hc).1
  have hpc : 0 < fiberIn p univ F (F ω) := by
    by_contra! h
    have hzero : fiberIn p univ F (F ω) = 0 := le_antisymm h (fiberIn_nonneg hp _ _ _)
    have hd := hfdom (F ω)
    rw [hzero, mul_zero] at hd
    linarith only [hd, hqc]
  exact ⟨ω, hpc, hqc, hheavy, (mem_filter.mp hc).2⟩

/-- The floor reference needed for an outer `(X,Z)` slice is the product
of its ORIGINAL two marginal masses. -/
theorem exists_dominated_product_parent {Ω S T : Type*} [Fintype Ω]
    [DecidableEq S] [DecidableEq T]
    (p q : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ ω, 0 ≤ q ω)
    (hp1 : ∑ ω, p ω = 1) (hq1 : ∑ ω, q ω = 1)
    (X : Ω → S) (Z : Ω → T) {D δ : ℝ}
    (hD : 0 ≤ D) (hδ : 0 ≤ δ) (hbudget : D * δ ≤ 1 / 4)
    (hdom : ∀ ω, q ω ≤ D * p ω) :
    ∃ ω, 0 < fiberIn p univ (fun ω => (X ω, Z ω)) (X ω, Z ω) ∧
      0 < fiberIn q univ (fun ω => (X ω, Z ω)) (X ω, Z ω) ∧
      fiberIn p univ (fun ω => (X ω, Z ω)) (X ω, Z ω) ≤
        2 * fiberIn q univ (fun ω => (X ω, Z ω)) (X ω, Z ω) ∧
      δ * (fiberIn p univ X (X ω) * fiberIn p univ Z (Z ω)) ≤
        fiberIn p univ (fun ω => (X ω, Z ω)) (X ω, Z ω) := by
  exact exists_dominated_reference_parent p q hp hq hp1 hq1 (fun ω => (X ω, Z ω))
    (fun a => fiberIn p univ X a.1 * fiberIn p univ Z a.2)
    (fun _ => mul_nonneg (fiberIn_nonneg hp _ _ _) (fiberIn_nonneg hp _ _ _))
    (finite_marginal_product_sum_le_one p hp hp1 X Z) hD hδ hbudget hdom

end Submission.Lib.BR3OriginalMiddle
