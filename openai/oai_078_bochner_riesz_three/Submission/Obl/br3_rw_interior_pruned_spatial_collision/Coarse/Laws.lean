/- Adapted from this LOT tree, o151, session x0553, commit e007368,
Submission/Lib/BR3CoarseBudget/Laws.lean. Original attributions are retained below.
This candidate is not yet in lib; replace with its accepted import when admitted. -/

import Submission.Obl.br3_rw_interior_pruned_spatial_collision.Coarse.Rich

/-!
Part of `Submission.Obl.br3_rw_interior_pruned_spatial_collision.Coarse` (x0553, from o151 branch x0553).

# Incidence laws of point cells and their dyadic level classes

For a finite incidence configuration `(P, T)` and a cell side `h`, the incidence count
`cellInc P T h c c'` of a point cell `c` with a line cell `c'` is the number of incident
pairs `(x, l)` with `x` in `c` and `l ∈ T x` in `c'`. The labels met by `c` split into
dyadic *level classes* according to this count. Within one level class all counts agree
up to a factor two, so the class has normalized `s`-ball counts relative to its own size
as soon as it carries a fixed share of the cell's incidences: these are the realized
coarse fibres used by `coarse_union_bound` (bushes of the averaged slope law).
-/

namespace Submission.Obl.br3_rw_interior_pruned_spatial_collision.Coarse

open scoped BigOperators
open Submission.Lib.BR3Incidence (Plane)

/-- Points of `P` in the point cell `c` of side `h`. -/
noncomputable def cellPts (P : Finset Plane) (h : ℝ) (c : ℤ × ℤ) : Finset Plane := by
  classical
  exact P.filter (fun x => cell h x = c)

/-- Incidence count of the point cell `c` with the line cell `c'`. -/
noncomputable def cellInc (P : Finset Plane) (T : Plane → Finset Plane) (h : ℝ)
    (c c' : ℤ × ℤ) : ℕ := by
  classical
  exact ∑ x ∈ cellPts P h c, ((T x).filter (fun l => cell h l = c')).card

/-- Line-cell labels met by the fibres of the point cell `c`. -/
noncomputable def cellLabels (P : Finset Plane) (T : Plane → Finset Plane) (h : ℝ)
    (c : ℤ × ℤ) : Finset (ℤ × ℤ) := by
  classical
  exact (cellPts P h c).biUnion (fun x => (T x).image (cell h))

/-- The level-`ℓ` class of the point cell `c`: labels whose incidence count has binary
logarithm `ℓ`. -/
noncomputable def levelClass (P : Finset Plane) (T : Plane → Finset Plane) (h : ℝ)
    (c : ℤ × ℤ) (ℓ : ℕ) : Finset (ℤ × ℤ) := by
  classical
  exact (cellLabels P T h c).filter (fun c' => Nat.log 2 (cellInc P T h c c') = ℓ)

lemma mem_cellPts {P : Finset Plane} {h : ℝ} {c : ℤ × ℤ} {x : Plane} :
    x ∈ cellPts P h c ↔ x ∈ P ∧ cell h x = c := by
  classical
  unfold cellPts
  exact Finset.mem_filter

/-- A label met by a cell is realized by an actual pair of the cell. -/
lemma exists_of_mem_cellLabels {P : Finset Plane} {T : Plane → Finset Plane} {h : ℝ}
    {c c' : ℤ × ℤ} (hc' : c' ∈ cellLabels P T h c) :
    ∃ x ∈ P, cell h x = c ∧ ∃ l ∈ T x, cell h l = c' := by
  classical
  unfold cellLabels at hc'
  obtain ⟨x, hx, hl⟩ := Finset.mem_biUnion.mp hc'
  obtain ⟨l, hl, hlc⟩ := Finset.mem_image.mp hl
  exact ⟨x, (mem_cellPts.mp hx).1, (mem_cellPts.mp hx).2, l, hl, hlc⟩

lemma cellInc_pos {P : Finset Plane} {T : Plane → Finset Plane} {h : ℝ}
    {c c' : ℤ × ℤ} (hc' : c' ∈ cellLabels P T h c) : 0 < cellInc P T h c c' := by
  classical
  obtain ⟨x, hxP, hxc, l, hl, hlc⟩ := exists_of_mem_cellLabels hc'
  unfold cellInc
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  refine ⟨x, mem_cellPts.mpr ⟨hxP, hxc⟩, ?_⟩
  exact Finset.card_pos.mpr ⟨l, Finset.mem_filter.mpr ⟨hl, hlc⟩⟩

/-- Dyadic bounds on a level class. -/
lemma cellInc_bounds_of_mem_levelClass {P : Finset Plane} {T : Plane → Finset Plane}
    {h : ℝ} {c c' : ℤ × ℤ} {ℓ : ℕ} (hc' : c' ∈ levelClass P T h c ℓ) :
    2 ^ ℓ ≤ cellInc P T h c c' ∧ cellInc P T h c c' < 2 ^ (ℓ + 1) := by
  classical
  unfold levelClass at hc'
  obtain ⟨hlab, hlog⟩ := Finset.mem_filter.mp hc'
  have hpos := cellInc_pos hlab
  have h1 := Nat.pow_log_le_self 2 hpos.ne'
  have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (cellInc P T h c c')
  rw [hlog] at h1 h2
  exact ⟨h1, h2⟩

/-- The incidences of a cell are partitioned by the labels it meets. -/
lemma sum_cellInc_eq (P : Finset Plane) (T : Plane → Finset Plane) (h : ℝ) (c : ℤ × ℤ) :
    (∑ c' ∈ cellLabels P T h c, cellInc P T h c c') =
      ∑ x ∈ cellPts P h c, (T x).card := by
  classical
  unfold cellInc
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  rw [← Finset.card_biUnion]
  · congr 1
    ext l
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨c', -, hl, -⟩
      exact hl
    · intro hl
      refine ⟨cell h l, ?_, hl, rfl⟩
      unfold cellLabels
      exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image_of_mem _ hl⟩
  · intro c₁ _ c₂ _ hne
    rw [Function.onFun, Finset.disjoint_filter]
    intro l _ h1 h2
    exact hne (h1.symm.trans h2)

/-- Counts of labels of a class near a point, weighted by the class level, are bounded by
the fibre counts in a slightly larger ball. -/
lemma levelClass_near_mul_le {P : Finset Plane} {T : Plane → Finset Plane} {h : ℝ}
    (hh : 0 < h) (V : Finset Plane) (hTV : ∀ x ∈ P, T x ⊆ V)
    (c : ℤ × ℤ) (ℓ : ℕ) (z : Plane) (r : ℝ) :
    (((levelClass P T h c ℓ).filter (fun c' => dist (cellRep V h c') z ≤ r)).card : ℝ) *
        2 ^ ℓ ≤
      ∑ x ∈ cellPts P h c, (((T x).filter (fun l => dist l z ≤ r + 2 * h)).card : ℝ) := by
  classical
  set D := (levelClass P T h c ℓ).filter (fun c' => dist (cellRep V h c') z ≤ r)
  -- each label of `D` carries at least `2^ℓ` incidences of the cell, all in the larger ball
  have hstep : (D.card : ℝ) * 2 ^ ℓ ≤ ∑ c' ∈ D, (cellInc P T h c c' : ℝ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro c' hc'
    exact_mod_cast (cellInc_bounds_of_mem_levelClass (Finset.mem_filter.mp hc').1).1
  refine hstep.trans ?_
  unfold cellInc
  push_cast
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x hx
  have hxP := (mem_cellPts.mp hx).1
  rw [← Nat.cast_sum, ← Finset.card_biUnion]
  · apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro l hl
    simp only [Finset.mem_biUnion, Finset.mem_filter] at hl ⊢
    obtain ⟨c', hc'D, hlT, hlc⟩ := hl
    refine ⟨hlT, ?_⟩
    obtain ⟨hc'K, hrep⟩ := Finset.mem_filter.mp hc'D
    have hspec := cellRep_spec (V := V) (h := h) (c := c') ⟨l, hTV x hxP hlT, hlc⟩
    have hd := dist_lt_of_cell_eq hh (hlc.trans hspec.2.symm)
    linarith [dist_triangle l (cellRep V h c') z]
  · intro c₁ _ c₂ _ hne
    rw [Function.onFun, Finset.disjoint_filter]
    intro l _ h1 h2
    exact hne (h1.symm.trans h2)

end Submission.Obl.br3_rw_interior_pruned_spatial_collision.Coarse

namespace Submission.Obl.br3_rw_interior_pruned_spatial_collision.Coarse

open scoped BigOperators
open Submission.Lib.BR3Incidence (Plane)

/-- **Few occupied cells.** If every point of `P` has at least `a h^d #P` points of `P` within
distance `2h`, then `P` meets at most `36 / (a h^d)` cells of side `h`. Representatives of
one residue class modulo six are more than `5 h` apart, so their `2h`-balls are disjoint. -/
theorem card_occupied_cells_le {P : Finset Plane} {h a d : ℝ} (hh : 0 < h) (ha : 0 < a)
    (hlow : ∀ x ∈ P, a * h ^ d * P.card ≤ ((P.filter (fun y => dist y x ≤ 2 * h)).card : ℝ)) :
    ((P.image (cell h)).card : ℝ) * (a * h ^ d) ≤ 36 := by
  classical
  rcases P.eq_empty_or_nonempty with hP | hP
  · subst hP
    simp
  have hPpos : (0 : ℝ) < P.card := by exact_mod_cast Finset.card_pos.mpr hP
  -- one residue class carries a 1/36 share of the occupied cells
  obtain ⟨C, hCsub, hCres, hCcard⟩ := select_res6 (P.image (cell h))
  let rep := cellRep P h
  have hrep : ∀ c ∈ C, rep c ∈ P ∧ cell h (rep c) = c :=
    fun c hc => cellRep_mem_image (hCsub hc)
  -- the balls of radius `2h` around the representatives are disjoint
  have hdisj : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' →
      Disjoint (P.filter (fun y => dist y (rep c) ≤ 2 * h))
        (P.filter (fun y => dist y (rep c') ≤ 2 * h)) := by
    intro c hc c' hc' hne
    rw [Finset.disjoint_filter]
    intro y _ h1 h2
    have hne' : cell h (rep c) ≠ cell h (rep c') := by
      rw [(hrep c hc).2, (hrep c' hc').2]
      exact hne
    have hres : SameRes6 (cell h (rep c)) (cell h (rep c')) := by
      rw [(hrep c hc).2, (hrep c' hc').2]
      exact hCres c hc c' hc'
    have hfar := five_lt_dist_of_cells hh hne' hres
    have := dist_triangle (rep c) y (rep c')
    rw [dist_comm (rep c) y] at this
    linarith
  have hsum : (∑ c ∈ C, ((P.filter (fun y => dist y (rep c) ≤ 2 * h)).card : ℝ)) ≤ P.card := by
    rw [← Nat.cast_sum, ← Finset.card_biUnion hdisj]
    exact_mod_cast Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.filter_subset _ _))
  have hlower : (C.card : ℝ) * (a * h ^ d * P.card) ≤
      ∑ c ∈ C, ((P.filter (fun y => dist y (rep c) ≤ 2 * h)).card : ℝ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum (fun c hc => hlow (rep c) (hrep c hc).1)
  have hC : (C.card : ℝ) * (a * h ^ d) ≤ 1 := by
    have h1 := hlower.trans hsum
    have h2 : (C.card : ℝ) * (a * h ^ d) * P.card ≤ 1 * P.card := by nlinarith
    exact le_of_mul_le_mul_right h2 hPpos
  have hah : 0 ≤ a * h ^ d := by positivity
  nlinarith

end Submission.Obl.br3_rw_interior_pruned_spatial_collision.Coarse
