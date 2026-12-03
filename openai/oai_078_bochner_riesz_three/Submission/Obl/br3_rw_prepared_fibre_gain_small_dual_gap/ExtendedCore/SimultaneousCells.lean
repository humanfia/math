-- Adapted from this LOT tree, o202, x0830 commit 11caf62074d3354e94c3b311610821986352b46a.
-- Source: Submission/Obl/br3_rw_fibre_excess_with_chosen_point_allowance/SimultaneousCells.lean.
-- Existing source and provenance comments are retained below.
import Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.CoarseLikelihood

namespace Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.SimultaneousCells

open Finset
open scoped BigOperators
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI
  (IΩ incPairs mem_incPairs unif unif_pos card_filter_incPairs)

/-- Intersecting finitely many retained events adds their original probability
losses. The same original sample is kept at every index. -/
theorem intersection {Ω I : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq I]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (S : Finset I) (V : I → Finset Ω) (β : I → ℝ)
    (hV : ∀ i ∈ S, 1 - β i ≤ ∑ ω ∈ V i, p ω) :
    ∃ W : Finset Ω, 1 - ∑ i ∈ S, β i ≤ ∑ ω ∈ W, p ω ∧
      ∀ i ∈ S, W ⊆ V i := by
  induction S using Finset.induction_on with
  | empty => exact ⟨univ, by simpa [hp1], by simp⟩
  | @insert i S hi ih =>
    obtain ⟨W, hW, hWV⟩ := ih (fun j hj => hV j (mem_insert_of_mem hj))
    refine ⟨W ∩ V i, ?_, ?_⟩
    · have htotal : (∑ ω ∈ W ∪ V i, p ω) ≤ 1 := by
        rw [← hp1]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun ω _ _ => hp ω)
      have hsplit := sum_union_inter (s₁ := W) (s₂ := V i) (f := p)
      have hiV := hV i (mem_insert_self i S)
      rw [sum_insert hi]
      linarith
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact inter_subset_right
      · exact inter_subset_left.trans (hWV j hj)

/-- Rows of a literal finite subset of the original incidence sample. -/
noncomputable def rows (P : Finset Plane) (T : Plane → Finset Plane)
    (V : Finset (IΩ P T)) (x : Plane) : Finset Plane := by
  classical
  exact (T x).filter (fun l => ∃ ω ∈ V, ω.1 = (x, l))

theorem rows_subset (P : Finset Plane) (T : Plane → Finset Plane)
    (V : Finset (IΩ P T)) (x : Plane) : rows P T V x ⊆ T x := by
  classical
  exact filter_subset _ _

theorem rows_monotone (P : Finset Plane) (T : Plane → Finset Plane)
    {V W : Finset (IΩ P T)} (hVW : V ⊆ W) (x : Plane) :
    rows P T V x ⊆ rows P T W x := by
  classical
  intro l hl
  obtain ⟨hlT, ω, hω, hωeq⟩ := mem_filter.mp hl
  exact mem_filter.mpr ⟨hlT, ω, hVW hω, hωeq⟩

theorem pairs_rows (P : Finset Plane) (T : Plane → Finset Plane)
    (V : Finset (IΩ P T)) :
    incPairs P (rows P T V) = V.image Subtype.val := by
  classical
  ext e
  constructor
  · intro he
    obtain ⟨heP, heT⟩ := mem_incPairs.mp he
    obtain ⟨_, ω, hω, hωeq⟩ := mem_filter.mp heT
    exact mem_image.mpr ⟨ω, hω, hωeq⟩
  · intro he
    obtain ⟨ω, hω, rfl⟩ := mem_image.mp he
    obtain ⟨hxP, hlT⟩ := mem_incPairs.mp ω.2
    exact mem_incPairs.mpr ⟨hxP, mem_filter.mpr ⟨hlT, ω, hω, rfl⟩⟩

theorem count_rows (P : Finset Plane) (T : Plane → Finset Plane)
    (V : Finset (IΩ P T)) :
    (∑ x ∈ P, (rows P T V x).card) = V.card := by
  classical
  have h := card_filter_incPairs P (rows P T V) (fun _ => True)
  simp only [filter_const, if_true] at h
  rw [← h, pairs_rows]
  exact card_image_of_injective V Subtype.val_injective

theorem mass_rows (P : Finset Plane) (T : Plane → Finset Plane)
    (V : Finset (IΩ P T)) {m : ℕ} (hP : P.Nonempty) (hm : 0 < m) :
    (∑ ω ∈ V, unif P m) * ((P.card : ℝ) * m) =
      ∑ x ∈ P, ((rows P T V x).card : ℝ) := by
  classical
  have hcount : (V.card : ℝ) = ∑ x ∈ P, ((rows P T V x).card : ℝ) := by
    exact_mod_cast (count_rows P T V).symm
  rw [sum_const, nsmul_eq_mul, ← hcount]
  have hPc : (0 : ℝ) < P.card := Nat.cast_pos.mpr hP.card_pos
  have hmc : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  unfold unif
  field_simp

/-- Reverse occupied labels of the returned rows are exactly those of the
retained original incidence sample, with no change of probability law. -/
theorem reverse_cells {A B : Type*} [DecidableEq A] [DecidableEq B]
    (P : Finset Plane) (T : Plane → Finset Plane) (V : Finset (IΩ P T))
    (f : Plane → A) (g : Plane → B) (b : B) :
    ((P.filter (fun x => ∃ l ∈ rows P T V x, g l = b)).image f) =
      (V.filter (fun ω => g ω.1.2 = b)).image (fun ω => f ω.1.1) := by
  classical
  ext a
  constructor
  · intro ha
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    obtain ⟨hxP, l, hl, hgb⟩ := mem_filter.mp hx
    obtain ⟨_, ω, hω, hωeq⟩ := mem_filter.mp hl
    refine mem_image.mpr ⟨ω, mem_filter.mpr ⟨hω, ?_⟩, ?_⟩
    · simpa [hωeq] using hgb
    · simpa [hωeq]
  · intro ha
    obtain ⟨ω, hω, rfl⟩ := mem_image.mp ha
    obtain ⟨hωV, hgb⟩ := mem_filter.mp hω
    obtain ⟨hxP, hlT⟩ := mem_incPairs.mp ω.2
    refine mem_image.mpr ⟨ω.1.1, mem_filter.mpr ⟨hxP, ?_⟩, rfl⟩
    exact ⟨ω.1.2, mem_filter.mpr ⟨hlT, ω, hωV, rfl⟩, hgb⟩

/-- Single-scale pruning statements on the original incidence sample assemble
into one actual subfamily with all reverse occupied-cell bounds at once.
The explicit sum of losses is the only cost of the intersection. -/
theorem assemble {I A B : Type*} [DecidableEq I] [DecidableEq A] [DecidableEq B]
    (S : Finset I) (P : Finset Plane) (T : Plane → Finset Plane) (m : ℕ)
    (hP : P.Nonempty) (hm : 0 < m) (hcard : ∀ x ∈ P, (T x).card = m)
    (f : I → Plane → A) (g : Plane → B) (ε β H : I → ℝ)
    (hε : ∀ i ∈ S, 0 ≤ ε i)
    (hprune : ∀ i ∈ S, ∃ V : Finset (IΩ P T),
      1 - β i ≤ ∑ ω ∈ V, unif P m ∧ ∀ b : B,
        ε i * (((V.filter (fun ω => g ω.1.2 = b)).image
          (fun ω => f i ω.1.1)).card : ℝ) ≤ H i) :
    ∃ G : Plane → Finset Plane, (∀ x, G x ⊆ T x) ∧
      (1 - ∑ i ∈ S, β i) * (P.card : ℝ) * m ≤
        ∑ x ∈ P, ((G x).card : ℝ) ∧
      ∀ i ∈ S, ∀ b : B,
        ε i * (((P.filter (fun x => ∃ l ∈ G x, g l = b)).image (f i)).card : ℝ)
          ≤ H i := by
  classical
  have hchoice (i : I) : ∃ V : Finset (IΩ P T), i ∈ S →
      1 - β i ≤ ∑ ω ∈ V, unif P m ∧ ∀ b : B,
        ε i * (((V.filter (fun ω => g ω.1.2 = b)).image
          (fun ω => f i ω.1.1)).card : ℝ) ≤ H i := by
    by_cases hi : i ∈ S
    · obtain ⟨V, hV⟩ := hprune i hi
      exact ⟨V, fun _ => hV⟩
    · exact ⟨∅, fun h => (hi h).elim⟩
  choose V hV using hchoice
  obtain ⟨W, hW, hWV⟩ := intersection (fun _ : IΩ P T => unif P m)
    (fun _ => (unif_pos hP hm).le)
    (Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.sum_unif hP hm hcard)
    S V β (fun i hi => (hV i hi).1)
  refine ⟨rows P T W, rows_subset P T W, ?_, ?_⟩
  · have hh := mul_le_mul_of_nonneg_right hW
      (show 0 ≤ (P.card : ℝ) * m by positivity)
    rw [mass_rows P T W hP hm] at hh
    simpa only [mul_assoc] using hh
  · intro i hi b
    rw [reverse_cells]
    have hsub := image_subset_image (f := fun ω : IΩ P T => f i ω.1.1)
      (filter_subset_filter (fun ω : IΩ P T => g ω.1.2 = b) (hWV i hi))
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hsub))
      (hε i hi)).trans ((hV i hi).2 b)

end Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.SimultaneousCells
