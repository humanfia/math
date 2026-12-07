import Mathlib

/-!
# Simultaneous floors by iterated deletion

Adapted from: here:o103
Written by session x0379 (Mathlib only), for the finite cores of the paper
(Lemma "simultaneous replacement by actual marginals" in Section 2 and the
"finite core for a point–parameter law" in Section 7).

Given nonnegative weights `p` on a finite space, an allowed set `A`, finitely
many observations `F i : Ω → V i`, nonnegative reference weights `w i` on their
values with total mass at most one on every finite set of values, and a
threshold `δ ≥ 0`, repeatedly delete every fiber `F i = v` whose current mass is
positive but below `δ * w i v`.  Each fiber is charged once, so the retained set
`T ⊆ A` loses at most `δ` times the number of observations, and every fiber of
every observation retained in `T` has mass at least `δ * w i v`.
-/

namespace Submission.Lib.BR3FiniteCore

open Finset

section Floor

variable {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
  {V : ι → Type*} [∀ i, DecidableEq (V i)]

/-- Mass of a finite set. -/
def setMass (p : Ω → ℝ) (T : Finset Ω) : ℝ := ∑ ω ∈ T, p ω

/-- Mass of the fiber `F = v` inside `T`. -/
def fiberIn {S : Type*} [DecidableEq S] (p : Ω → ℝ) (T : Finset Ω) (F : Ω → S) (v : S) : ℝ :=
  ∑ ω ∈ T.filter (fun ω => F ω = v), p ω

theorem fiberIn_nonneg {S : Type*} [DecidableEq S] {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (T : Finset Ω) (F : Ω → S) (v : S) : 0 ≤ fiberIn p T F v :=
  sum_nonneg fun ω _ => hp ω

theorem fiberIn_mono {S : Type*} [DecidableEq S] {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    {T T' : Finset Ω} (h : T ⊆ T') (F : Ω → S) (v : S) : fiberIn p T F v ≤ fiberIn p T' F v :=
  sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ h) fun ω _ _ => hp ω

/-- The fibers of all observations that were positive in `A` and vanish in `T`. -/
noncomputable def deadFibers (p : Ω → ℝ) (F : ∀ i, Ω → V i) (A T : Finset Ω) : Finset (Σ i, V i) :=
  (univ.sigma fun i => A.image (F i)).filter fun x => fiberIn p T (F x.1) x.2 = 0

theorem setMass_sub_filter {S : Type*} [DecidableEq S] (p : Ω → ℝ) (T : Finset Ω)
    (F : Ω → S) (v : S) :
    setMass p T = setMass p (T.filter fun ω => F ω ≠ v) + fiberIn p T F v := by
  unfold setMass fiberIn
  rw [add_comm, ← sum_filter_add_sum_filter_not T (fun ω => F ω = v)]

/-- The floor restriction. -/
theorem exists_floor_restriction (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (F : ∀ i, Ω → V i)
    (w : ∀ i, V i → ℝ) (hw : ∀ i v, 0 ≤ w i v)
    (hw1 : ∀ i (S : Finset (V i)), ∑ v ∈ S, w i v ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ) (A : Finset Ω) :
    ∃ T ⊆ A, (∀ i v, fiberIn p T (F i) v = 0 ∨ δ * w i v ≤ fiberIn p T (F i) v) ∧
      setMass p A - setMass p T ≤ δ * Fintype.card ι := by
  classical
  -- the invariant charged to the dead fibers
  have main : ∀ T : Finset Ω, T ⊆ A →
      setMass p A - setMass p T ≤ δ * ∑ x ∈ deadFibers p F A T, w x.1 x.2 →
      ∃ T' ⊆ T, (∀ i v, fiberIn p T' (F i) v = 0 ∨ δ * w i v ≤ fiberIn p T' (F i) v) ∧
        setMass p A - setMass p T' ≤ δ * ∑ x ∈ deadFibers p F A T', w x.1 x.2 := by
    intro T
    induction T using Finset.strongInduction with
    | H T ih =>
      intro hTA hinv
      by_cases hgood : ∀ i v, fiberIn p T (F i) v = 0 ∨ δ * w i v ≤ fiberIn p T (F i) v
      · exact ⟨T, subset_refl _, hgood, hinv⟩
      push Not at hgood
      obtain ⟨i, v, hne, hlt⟩ := hgood
      have hpos : 0 < fiberIn p T (F i) v :=
        lt_of_le_of_ne (fiberIn_nonneg hp T (F i) v) (Ne.symm hne)
      set T₁ := T.filter fun ω => F i ω ≠ v with hT₁
      have hex : ∃ ω ∈ T, F i ω = v := by
        by_contra hno
        push Not at hno
        apply hne
        unfold fiberIn
        rw [filter_false_of_mem (fun ω hω => hno ω hω), sum_empty]
      have hsub : T₁ ⊂ T := by
        refine ⟨filter_subset _ _, fun h => ?_⟩
        obtain ⟨ω, hω, hωv⟩ := hex
        have := h hω
        simp [hT₁, hωv] at this
      -- the dead fibers grow by the charged one
      have hdead_sub : deadFibers p F A T ⊆ deadFibers p F A T₁ := by
        intro x hx
        simp only [deadFibers, mem_filter] at hx ⊢
        refine ⟨hx.1, le_antisymm ?_ (fiberIn_nonneg hp _ _ _)⟩
        rw [← hx.2]
        exact fiberIn_mono hp (filter_subset _ _) _ _
      have hnew : (⟨i, v⟩ : Σ i, V i) ∈ deadFibers p F A T₁ := by
        simp only [deadFibers, mem_filter, mem_sigma, mem_univ, true_and, mem_image]
        refine ⟨?_, ?_⟩
        · obtain ⟨ω, hω, hωv⟩ := hex
          exact ⟨ω, hTA hω, hωv⟩
        · unfold fiberIn
          rw [filter_filter]
          apply sum_eq_zero
          intro ω hω
          simp only [mem_filter] at hω
          exact absurd hω.2.2 hω.2.1
      have hnotold : (⟨i, v⟩ : Σ i, V i) ∉ deadFibers p F A T := by
        simp only [deadFibers, mem_filter, not_and]
        intro _ h0
        exact hne h0
      have hsum : ∑ x ∈ deadFibers p F A T, w x.1 x.2 + w i v ≤
          ∑ x ∈ deadFibers p F A T₁, w x.1 x.2 := by
        have h1 : insert (⟨i, v⟩ : Σ i, V i) (deadFibers p F A T) ⊆ deadFibers p F A T₁ :=
          insert_subset hnew hdead_sub
        have h2 := sum_le_sum_of_subset_of_nonneg h1 (fun x _ _ => hw x.1 x.2)
        rw [sum_insert hnotold] at h2
        linarith
      have hmass : setMass p T = setMass p T₁ + fiberIn p T (F i) v := setMass_sub_filter p T (F i) v
      have hinv₁ : setMass p A - setMass p T₁ ≤ δ * ∑ x ∈ deadFibers p F A T₁, w x.1 x.2 := by
        have := mul_le_mul_of_nonneg_left hsum hδ
        nlinarith
      obtain ⟨T', hT'sub, hT'good, hT'inv⟩ := ih T₁ hsub (hsub.subset.trans hTA) hinv₁
      exact ⟨T', hT'sub.trans hsub.subset, hT'good, hT'inv⟩
  obtain ⟨T, hTA, hgood, hinv⟩ := main A (subset_refl _) (by
    simp only [sub_self]
    exact mul_nonneg hδ (sum_nonneg fun x _ => hw x.1 x.2))
  refine ⟨T, hTA, hgood, hinv.trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ hδ
  calc ∑ x ∈ deadFibers p F A T, w x.1 x.2
      ≤ ∑ x ∈ univ.sigma (fun i => A.image (F i)), w x.1 x.2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun x _ _ => hw x.1 x.2)
    _ = ∑ i, ∑ v ∈ A.image (F i), w i v := sum_sigma _ _ _
    _ ≤ ∑ _i : ι, (1 : ℝ) := sum_le_sum fun i _ => hw1 i _
    _ = Fintype.card ι := by simp

end Floor

end Submission.Lib.BR3FiniteCore
