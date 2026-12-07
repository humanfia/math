import Mathlib

namespace Submission.Obl.br3_weighted_projection_of_ren_wang

open Finset

def cellMass {X I : Type*} [DecidableEq I] (S : Finset X) (cell : X → I)
    (w : X → ℝ) (i : I) : ℝ :=
  ∑ y ∈ S.filter (fun y => cell y = i), w y

def cellWeight {X I : Type*} [DecidableEq I] (S : Finset X) (cell : X → I)
    (w : X → ℝ) (x : X) : ℝ := cellMass S cell w (cell x)

theorem cellWeight_nonneg {X I : Type*} [DecidableEq I] (S : Finset X) (cell : X → I)
    (w : X → ℝ) (hw : ∀ x ∈ S, 0 ≤ w x) (x : X) :
    0 ≤ cellWeight S cell w x := by
  classical
  exact sum_nonneg fun y hy => hw y (mem_filter.mp hy).1

theorem sum_cellWeight {X I : Type*} [DecidableEq I] (S P : Finset X) (cell : X → I)
    (w : X → ℝ) (hinj : Set.InjOn cell (P : Set X))
    (hcover : S.image cell ⊆ P.image cell) :
    ∑ x ∈ P, cellWeight S cell w x = ∑ x ∈ S, w x := by
  classical
  unfold cellWeight
  rw [← Finset.sum_image hinj]
  exact sum_fiberwise_of_maps_to (fun x hx => hcover (mem_image_of_mem cell hx)) w

/-- Select one original point in each occupied cell, maximizing its score.
This is the finite-image form of the representative selection in x0048's
o016 FiniteSelection.lean (unaccepted branch, commit 1f70d96). -/
theorem select_cells {X I : Type*} [DecidableEq I] (S : Finset X) (cell : X → I)
    (w score : X → ℝ) (hw : ∀ x ∈ S, 0 ≤ w x) :
    ∃ P : Finset X, P ⊆ S ∧ Set.InjOn cell (P : Set X) ∧
      P.image cell = S.image cell ∧
      ∑ x ∈ S, w x * score x ≤ ∑ x ∈ P, cellWeight S cell w x * score x := by
  classical
  let C := S.image cell
  have hex (i : C) : ∃ x ∈ S.filter (fun x => cell x = i.val),
      ∀ y ∈ S.filter (fun x => cell x = i.val), score y ≤ score x := by
    apply exists_max_image
    obtain ⟨x, hx, hxi⟩ := mem_image.mp i.property
    exact ⟨x, mem_filter.mpr ⟨hx, hxi⟩⟩
  choose f hf hmax using hex
  have hfS (i : C) : f i ∈ S := (mem_filter.mp (hf i)).1
  have hfcell (i : C) : cell (f i) = i.val := (mem_filter.mp (hf i)).2
  have hfinj : Function.Injective f := by
    intro i j hij
    apply Subtype.ext
    rw [← hfcell i, ← hfcell j, hij]
  let P : Finset X := univ.image f
  have hPS : P ⊆ S := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact hfS i
  have hinj : Set.InjOn cell (P : Set X) := by
    intro x hx y hy hxy
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    have hij : i = j := Subtype.ext (by simpa only [hfcell] using hxy)
    rw [hij]
  have hcover : P.image cell = C := by
    apply Subset.antisymm
    · exact image_subset_image hPS
    · intro i hi
      exact mem_image.mpr ⟨f ⟨i, hi⟩, mem_image_of_mem f (mem_univ _), hfcell _⟩
  refine ⟨P, hPS, hinj, hcover, ?_⟩
  calc
    ∑ x ∈ S, w x * score x =
        ∑ i ∈ C, ∑ x ∈ S.filter (fun x => cell x = i), w x * score x := by
      symm
      exact sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem cell hx) _
    _ = ∑ i : C, ∑ x ∈ S.filter (fun x => cell x = i.val), w x * score x := by
      exact (sum_attach _ _).symm
    _ ≤ ∑ i : C, cellWeight S cell w (f i) * score (f i) := by
      apply sum_le_sum
      intro i _
      dsimp [cellWeight, cellMass]
      rw [hfcell i, sum_mul]
      exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hmax i x hx)
        (hw x (mem_filter.mp hx).1)
    _ = ∑ x ∈ P, cellWeight S cell w x * score x := by
      dsimp [P]
      rw [sum_image (fun i _ j _ hij => hfinj hij)]

/-- Selecting representatives on the two sides retains weighted graph mass.
Every representative is an original vertex, including its auxiliary labels. -/
theorem select_bipartite_cells {X Y I J : Type*}
    [DecidableEq I] [DecidableEq J]
    (S : Finset X) (T : Finset Y) (cell : X → I) (tagCell : Y → J)
    (w : X → ℝ) (u : Y → ℝ) (H : X → Y → ℝ)
    (hw : ∀ x ∈ S, 0 ≤ w x) (hu : ∀ y ∈ T, 0 ≤ u y) :
    ∃ (P : Finset X) (B : Finset Y), P ⊆ S ∧ B ⊆ T ∧
      Set.InjOn cell (P : Set X) ∧ Set.InjOn tagCell (B : Set Y) ∧
      P.image cell = S.image cell ∧ B.image tagCell = T.image tagCell ∧
      ∑ x ∈ S, ∑ y ∈ T, w x * u y * H x y ≤
        ∑ x ∈ P, ∑ y ∈ B,
          cellWeight S cell w x * cellWeight T tagCell u y * H x y := by
  classical
  obtain ⟨P, hPS, hPinj, hPcover, hleft⟩ := select_cells S cell w
    (fun x => ∑ y ∈ T, u y * H x y) hw
  obtain ⟨B, hBT, hBinj, hBcover, hright⟩ := select_cells T tagCell u
    (fun y => ∑ x ∈ P, cellWeight S cell w x * H x y) hu
  refine ⟨P, B, hPS, hBT, hPinj, hBinj, hPcover, hBcover, ?_⟩
  calc
    _ = ∑ x ∈ S, w x * ∑ y ∈ T, u y * H x y := by
      simp_rw [mul_sum, mul_assoc]
    _ ≤ ∑ x ∈ P, cellWeight S cell w x * ∑ y ∈ T, u y * H x y := hleft
    _ = ∑ y ∈ T, u y * ∑ x ∈ P, cellWeight S cell w x * H x y := by
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro y _
      apply sum_congr rfl
      intro x _
      ring
    _ ≤ ∑ y ∈ B, cellWeight T tagCell u y *
        ∑ x ∈ P, cellWeight S cell w x * H x y := hright
    _ = _ := by
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      ring

/-- Sums of cell weights over selected representatives equal the original
weight of the union of their cells. -/
theorem sum_cellWeight_filter {X I : Type*} [DecidableEq I]
    (S P : Finset X) (cell : X → I)
    (w : X → ℝ) (hinj : Set.InjOn cell (P : Set X)) :
    ∑ x ∈ P, cellWeight S cell w x =
      ∑ x ∈ S.filter (fun x => cell x ∈ P.image cell), w x := by
  classical
  unfold cellWeight
  rw [← Finset.sum_image hinj]
  exact sum_fiberwise_eq_sum_filter _ _ _ _

theorem sum_cellWeight_ball_le {X I E : Type*} [DecidableEq I] [PseudoMetricSpace E]
    (S P : Finset X) (cell : X → I) (loc : X → E) (w : X → ℝ)
    (hinj : Set.InjOn cell (P : Set X)) (hw : ∀ x ∈ S, 0 ≤ w x)
    {D r : ℝ} (z : E)
    (hclose : ∀ x ∈ S, ∀ y ∈ P, cell x = cell y → dist (loc x) (loc y) ≤ D) :
    ∑ x ∈ P.filter (fun x => dist (loc x) z ≤ r), cellWeight S cell w x ≤
      ∑ x ∈ S.filter (fun x => dist (loc x) z ≤ r + D), w x := by
  classical
  rw [sum_cellWeight_filter S _ cell w (hinj.mono (filter_subset _ _))]
  apply sum_le_sum_of_subset_of_nonneg
  · intro x hx
    obtain ⟨hxS, hxc⟩ := mem_filter.mp hx
    obtain ⟨y, hy, hyc⟩ := mem_image.mp hxc
    obtain ⟨hyP, hyr⟩ := mem_filter.mp hy
    apply mem_filter.mpr
    refine ⟨hxS, ?_⟩
    calc
      dist (loc x) z ≤ dist (loc x) (loc y) + dist (loc y) z := dist_triangle _ _ _
      _ ≤ D + r := add_le_add (hclose x hxS y hyP hyc.symm) hyr
      _ = r + D := add_comm _ _
  · intro x hx _
    exact hw x (mem_filter.mp hx).1

end Submission.Obl.br3_weighted_projection_of_ren_wang
