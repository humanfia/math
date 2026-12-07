-- Adapted from: here:o042
import Submission.Lib.CubicalNeighborhood.Surface

namespace Submission.Lib.CubicalNeighborhood

open Set LeanEval.KnotTheory Submission.Lib.PolyhedralPairs

abbrev Cut := R3 →ᵃ[ℝ] ℝ

/-- A weak sign at x persists at y. Negative functionals can be included
when the other closed half-space matters as well. -/
def KeepsSigns (F : Finset Cut) (x y : R3) : Prop :=
  ∀ L ∈ F, 0 ≤ L x → 0 ≤ L y

theorem KeepsSigns.mono {F G : Finset Cut} {x y : R3}
    (h : KeepsSigns F x y) (hG : G ⊆ F) : KeepsSigns G x y :=
  fun L hL => h L (hG hL)

/-- Closure permits weak inequalities in any finite strict system that has
at least one solution. Interpolation to a strict point proves inclusion of
the entire weak solution set. -/
private theorem closure_strict {ι : Type*} (A : ι → Cut)
    (hn : {x : R3 | ∀ i, 0 < A i x}.Nonempty) :
    closure {x : R3 | ∀ i, 0 < A i x} = {x : R3 | ∀ i, 0 ≤ A i x} := by
  have hclosed : IsClosed {x : R3 | ∀ i, 0 ≤ A i x} := by
    rw [show {x : R3 | ∀ i, 0 ≤ A i x} = ⋂ i, {x | 0 ≤ A i x} by ext; simp]
    exact isClosed_iInter fun i => isClosed_le continuous_const (A i).continuous_of_finiteDimensional
  refine Subset.antisymm (closure_minimal ?_ hclosed) ?_
  · intro x hx i
    exact (hx i).le
  obtain ⟨z, hz⟩ := hn
  intro x hx
  have hseg : openSegment ℝ x z ⊆ {x : R3 | ∀ i, 0 < A i x} := by
    rw [openSegment_eq_image_lineMap]
    rintro _ ⟨s, hs, rfl⟩ i
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs.2.le) (hx i))
      (mul_pos hs.1 (hz i))
  exact closure_mono hseg (segment_subset_closure_openSegment (left_mem_segment ..))

/-- The same finite wall arrangement respects a union of closed convex cells
and its entire frontier, including coincident faces and reentrant corners. -/
theorem union_frontier_cuts {ι κ : Type*} [Fintype ι] [Fintype κ] (a : ι → κ → Cut)
    {P : Set R3} (hP : ∀ x, x ∈ P ↔ ∃ i, ∀ j, 0 ≤ a i j x) :
    ∃ F : Finset Cut, (∀ x ∈ P, ∀ y, KeepsSigns F x y → y ∈ P) ∧
      ∀ x ∈ frontier P, ∀ y, KeepsSigns F x y → y ∈ frontier P := by
  classical
  let V := Finset.univ.image fun z : ι × κ => a z.1 z.2
  let F := V ∪ V.image Neg.neg
  have ha (i j) : a i j ∈ F := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i,j), by simp, rfl⟩)
  have hb (i j) : -a i j ∈ F := Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨a i j, Finset.mem_image.mpr ⟨(i,j), by simp, rfl⟩, rfl⟩)
  have hmain : ∀ x ∈ P, ∀ y, KeepsSigns F x y → y ∈ P := by
    intro x hx y h
    obtain ⟨i, hi⟩ := (hP x).mp hx
    exact (hP y).mpr ⟨i, fun j => h _ (ha i j) (hi j)⟩
  have hc : IsClosed P := by
    rw [show P = ⋃ i, ⋂ j, {x | 0 ≤ a i j x} by ext x; simpa using hP x]
    exact isClosed_iUnion_of_finite fun i => isClosed_iInter fun j =>
      isClosed_le continuous_const (a i j).continuous_of_finiteDimensional
  let O (u : ι → κ) := {x : R3 | ∀ i, 0 < (-a i (u i)) x}
  have hcomp : Pᶜ = ⋃ u, O u := by
    ext x
    simp only [mem_compl_iff, hP, not_exists, not_forall, not_le, mem_iUnion, O,
      mem_ofPred_eq]
    change (∀ i, ∃ j, a i j x < 0) ↔ ∃ u : ι → κ, ∀ i, 0 < -(a i (u i) x)
    simpa only [neg_pos] using (Classical.skolem (p := fun i j => a i j x < 0))
  refine ⟨F, hmain, ?_⟩
  rw [frontier_eq_closure_inter_closure, hc.closure_eq, hcomp, closure_iUnion_of_finite]
  rintro x ⟨hxin, hxout⟩ y h
  obtain ⟨u, hx⟩ := mem_iUnion.mp hxout
  have hn := closure_nonempty_iff.mp (nonempty_of_mem hx)
  have hcl := closure_strict (fun i => -a i (u i)) hn
  refine ⟨hmain _ hxin _ h, mem_iUnion.mpr ⟨u, ?_⟩⟩
  rw [show closure (O u) = _ from hcl] at hx ⊢
  exact fun i => h _ (hb i _) (hx i)

private noncomputable def wallFunction (i : Wall) : Cut :=
  let π : Cut := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i.1).toLinearMap.toAffineMap
  if i.2 then π else -π

theorem boxRegion_cuts (C : Finset Coordinates) (r : ℝ) :
    ∃ F : Finset Cut, (∀ x ∈ boxRegion C r, ∀ y, KeepsSigns F x y → y ∈ boxRegion C r) ∧
      ∀ x ∈ frontier (boxRegion C r), ∀ y, KeepsSigns F x y → y ∈ frontier (boxRegion C r) := by
  let a (c : C) (i : Wall) : Cut :=
    AffineMap.const ℝ R3 (wall i c + r) - wallFunction i
  apply union_frontier_cuts a
  intro x
  simp only [boxRegion, boxes, mem_preimage, mem_iUnion, exists_prop, mem_cube_iff]
  rw [Subtype.exists]
  apply exists_congr
  intro c
  rw [← exists_prop]
  apply exists_congr
  intro hc
  apply forall_congr'
  intro i
  have hi : wallFunction i x = wall i (EuclideanSpace.equiv (Fin 3) ℝ x) := by
    rcases i with ⟨i,b⟩
    cases b <;> rfl
  change _ ↔ 0 ≤ wall i c + r - wallFunction i x
  rw [hi, sub_nonneg]

/-- The barycentric coordinates from the tetrahedra of a finite cover pin
down one valid affine formula throughout each closed sign cell. -/
theorem cover_cuts {g : R3 → R3} {U : Set R3} (hg : AffineCoverOn g U) :
    ∃ F : Finset Cut, ∀ x ∈ U, ∃ A : R3 →ᵃ[ℝ] R3, ∀ y, KeepsSigns F x y → g y = A y := by
  classical
  obtain ⟨T, rfl, hT⟩ := hg
  let b (t : T) : AffineBasis (Fin 4) ℝ R3 := ⟨t.val, (hT _ t.2).1,
    (hT _ t.2).1.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [R3])⟩
  have hm (t : T) (x : R3) : x ∈ solid t.val ↔ ∀ i, 0 ≤ (b t).coord i x := by
    change x ∈ convexHull ℝ (range (b t)) ↔ _
    rw [AffineBasis.convexHull_eq_nonneg_coord]
    rfl
  refine ⟨Finset.univ.image (fun z : T × Fin 4 => (b z.1).coord z.2), ?_⟩
  intro x hx
  obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hx
  obtain ⟨A, he⟩ := (hT _ ht).2
  let c : T := ⟨t, ht⟩
  exact ⟨A, fun y h => he ((hm c y).mpr fun i => h _
    (Finset.mem_image.mpr ⟨(c,i), by simp, rfl⟩) ((hm c x).mp hxt i))⟩

end Submission.Lib.CubicalNeighborhood
