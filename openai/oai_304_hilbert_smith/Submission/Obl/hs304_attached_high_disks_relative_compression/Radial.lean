import Submission.Obl.hs304_attached_high_disks_relative_compression.Topology
import Submission.Obl.hs304_finite_cw_no_edges_loops.RadialDisk

noncomputable section

namespace Submission.Obl.hs304_attached_high_disks_relative_compression

open Set Metric Topology
open Submission.Obl.hs304_finite_cw_no_edges_loops

/-- Continuity on a product with a subspace of a topological sum. -/
theorem continuous_product_subtype_sum {A B T Z : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace T] [TopologicalSpace Z]
    (U : Set (A ⊕ B)) (g : T × U → Z)
    (hA : Continuous (fun p : T × (Sum.inl ⁻¹' U) =>
      g (p.1, ⟨Sum.inl p.2.val, p.2.property⟩)))
    (hB : Continuous (fun p : T × (Sum.inr ⁻¹' U) =>
      g (p.1, ⟨Sum.inr p.2.val, p.2.property⟩))) : Continuous g := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨t, ⟨a | b, h⟩⟩
  · let e := U.restrictPreimage (Sum.inl : A → A ⊕ B)
    have he : IsOpenEmbedding e := IsOpenEmbedding.inl.restrictPreimage U
    have hp : IsOpenEmbedding (Prod.map (id : T → T) e) := IsOpenEmbedding.id.prodMap he
    exact hp.continuousAt_iff.mp (hA.continuousAt (x := (t, ⟨a, h⟩)))
  · let e := U.restrictPreimage (Sum.inr : B → A ⊕ B)
    have he : IsOpenEmbedding e := IsOpenEmbedding.inr.restrictPreimage U
    have hp : IsOpenEmbedding (Prod.map (id : T → T) e) := IsOpenEmbedding.id.prodMap he
    exact hp.continuousAt_iff.mp (hB.continuousAt (x := (t, ⟨b, h⟩)))

/-- Continuity on a product with a subspace of a disjoint union. -/
theorem continuous_product_subtype_sigma {ι T Z : Type*} {D : ι → Type*}
    [∀ i, TopologicalSpace (D i)] [TopologicalSpace T] [TopologicalSpace Z]
    (U : Set (Σ i, D i)) (g : T × U → Z)
    (hD : ∀ i, Continuous (fun p : T × (Sigma.mk i ⁻¹' U) =>
      g (p.1, ⟨⟨i, p.2.val⟩, p.2.property⟩))) : Continuous g := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨t, ⟨⟨i, x⟩, h⟩⟩
  let e := U.restrictPreimage (Sigma.mk i : D i → Σ i, D i)
  have he : IsOpenEmbedding e := IsOpenEmbedding.sigmaMk.restrictPreimage U
  have hp : IsOpenEmbedding (Prod.map (id : T → T) e) := IsOpenEmbedding.id.prodMap he
  exact hp.continuousAt_iff.mp ((hD i).continuousAt (x := (t, ⟨x, h⟩)))

/-- Radial motion as a point of the closed disk; the formula is defined even at zero. -/
def radialDiskPoint {n : ℕ} (t : unitInterval) (z : ClosedDisk n) : ClosedDisk n :=
  ⟨radialPoint t z.val, mem_closedBall_zero_iff.mpr (by
    by_cases hz : z.val = 0
    · simp [radialPoint, hz]
    · exact norm_radialPoint_le t hz (mem_closedBall_zero_iff.mp z.property))⟩

theorem radialDiskPoint_zero {n : ℕ} (z : ClosedDisk n) : radialDiskPoint 0 z = z := by
  apply Subtype.ext
  exact radialPoint_zero z.val

theorem radialDiskPoint_fixed {n : ℕ} (t : unitInterval) (z : ClosedDisk n)
    (hz : ‖z.val‖ = 1) : radialDiskPoint t z = z := by
  apply Subtype.ext
  exact radialPoint_fixed t hz

namespace DiskAttachment

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)}
  (c : DiskAttachment f)

/-- The quotient presentation used for descending radial motion. -/
def quotientMap : C(X ⊕ (Σ i, ClosedDisk (c.dim i)), Y) :=
  ⟨Sum.elim f (fun p => c.cell p.1 p.2),
    f.continuous.sumElim (continuous_sigma (fun i => (c.cell i).continuous))⟩

theorem quotientMap_isQuotientMap : IsQuotientMap c.quotientMap := by
  apply isQuotientMap_iff_isClosed.mpr
  constructor
  · intro y
    obtain ⟨x, rfl⟩ | ⟨i, z, rfl⟩ := c.cover y
    · exact ⟨Sum.inl x, rfl⟩
    · exact ⟨Sum.inr ⟨i, openDiskInclusion _ z⟩, rfl⟩
  · intro F
    rw [c.closed_iff]
    rw [isClosed_sum_iff, isClosed_sigma_iff]
    rfl

/-- The centre of a selected attached disk. -/
def cellCenter (i : c.ι) : Y := c.cell i ⟨0, by simp⟩

theorem cellCenter_eq_interior (i : c.ι) :
    c.cellCenter i = c.interiorMap i ⟨0, by simp⟩ := rfl

theorem isClosed_cellCenter (i : c.ι) : IsClosed ({c.cellCenter i} : Set Y) := by
  have h := c.isClosed_interior_image i ({⟨0, by simp⟩} : Set (OpenDisk (c.dim i)))
    (by simp only [image_singleton]; exact isClosed_singleton)
  simpa only [image_singleton, ← c.cellCenter_eq_interior] using h

/-- Pointwise radial motion in one selected open cell, with the complement fixed. -/
def radialValue (i : c.ι) (t : unitInterval) (y : Y) : Y := by
  classical
  exact if h : y ∈ c.openCell i then
    c.cell i (radialDiskPoint t (openDiskInclusion _ (Classical.choose h)))
  else y

theorem radialValue_of_not_mem (i : c.ι) (t : unitInterval) {y : Y}
    (hy : y ∉ c.openCell i) : c.radialValue i t y = y := by
  classical
  simp only [radialValue, dite_eq_right hy]

theorem radialValue_base (i : c.ι) (t : unitInterval) (x : X) :
    c.radialValue i t (f x) = f x := by
  apply c.radialValue_of_not_mem
  exact fun hx => (c.disjoint_openCell_base i).notMem_of_mem_left hx (mem_range_self x)

theorem radialValue_cell (i : c.ι) (t : unitInterval) (z : ClosedDisk (c.dim i)) :
    c.radialValue i t (c.cell i z) = c.cell i (radialDiskPoint t z) := by
  classical
  by_cases h : c.cell i z ∈ c.openCell i
  · have hz : z = openDiskInclusion _ (Classical.choose h) :=
      c.eq_of_cell_eq_interior (Classical.choose_spec h).symm
    simp only [radialValue, dite_eq_left h]
    exact congrArg (fun w => c.cell i (radialDiskPoint t w)) hz.symm
  · have hz : ‖z.val‖ = 1 := by
      apply le_antisymm (mem_closedBall_zero_iff.mp z.property)
      apply le_of_not_gt
      intro hlt
      exact h ⟨⟨z.val, mem_ball_zero_iff.mpr hlt⟩, rfl⟩
    rw [c.radialValue_of_not_mem i t h, radialDiskPoint_fixed t z hz]

theorem radialValue_other_cell (i j : c.ι) (hji : j ≠ i) (t : unitInterval)
    (z : ClosedDisk (c.dim j)) : c.radialValue i t (c.cell j z) = c.cell j z := by
  apply c.radialValue_of_not_mem
  rintro ⟨w, hw⟩
  exact hji (c.index_eq_of_cell_eq_interior hw.symm)


/-- The radial homotopy is continuous on the complement of the chosen centre. -/
theorem continuous_radialValue (i : c.ι) :
    Continuous (fun p : unitInterval × {y : Y // y ≠ c.cellCenter i} =>
      c.radialValue i p.1 p.2.val) := by
  let S : Set Y := {y | y ≠ c.cellCenter i}
  have hS : IsOpen S := (c.isClosed_cellCenter i).isOpen_compl
  change Continuous (fun p : unitInterval × S => c.radialValue i p.1 p.2.val)
  apply (c.quotientMap_isQuotientMap.restrictPreimage_isOpen hS).continuous_lift_prod_right
  apply continuous_product_subtype_sum
  · change Continuous (fun p : unitInterval × (f ⁻¹' S) =>
      c.radialValue i p.1 (f p.2.val))
    have h : Continuous (fun p : unitInterval × (f ⁻¹' S) => f p.2.val) :=
      f.continuous.comp (continuous_subtype_val.comp continuous_snd)
    exact h.congr (fun p => (c.radialValue_base i p.1 p.2.val).symm)
  · apply continuous_product_subtype_sigma
    intro j
    change Continuous (fun p : unitInterval × (c.cell j ⁻¹' S) =>
      c.radialValue i p.1 (c.cell j p.2.val))
    by_cases hji : j = i
    · subst j
      have hne (z : c.cell i ⁻¹' S) : z.val.val ≠ 0 := by
        intro hz
        apply z.property
        change c.cell i z.val = c.cell i ⟨0, by simp⟩
        exact congrArg (c.cell i) (Subtype.ext hz)
      have hraw : Continuous (fun p : unitInterval × (c.cell i ⁻¹' S) =>
          radialPoint p.1 p.2.val.val) :=
        continuous_radialPoint.comp (continuous_fst.prodMk
          ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk
            (fun p => hne p.2)))
      have hrad : Continuous (fun p : unitInterval × (c.cell i ⁻¹' S) =>
          radialDiskPoint p.1 p.2.val) := hraw.subtype_mk _
      exact ((c.cell i).continuous.comp hrad).congr
        (fun p => (c.radialValue_cell i p.1 p.2.val).symm)
    · have h : Continuous (fun p : unitInterval × (c.cell j ⁻¹' S) =>
          c.cell j p.2.val) := (c.cell j).continuous.comp
            (continuous_subtype_val.comp continuous_snd)
      exact h.congr (fun p => (c.radialValue_other_cell i j hji p.1 p.2.val).symm)

theorem radialValue_zero (i : c.ι) (y : Y) : c.radialValue i 0 y = y := by
  classical
  by_cases h : y ∈ c.openCell i
  · simp only [radialValue, dite_eq_left h, radialDiskPoint_zero]
    exact Classical.choose_spec h
  · exact c.radialValue_of_not_mem i 0 h

/-- At time one the chosen cell has been removed, and changed points lie in the base. -/
theorem radialValue_one (i : c.ι) (y : Y) (hy : y ≠ c.cellCenter i) :
    c.radialValue i 1 y ∉ c.openCell i ∧
      (c.radialValue i 1 y = y ∨ c.radialValue i 1 y ∈ Set.range f) := by
  classical
  by_cases h : y ∈ c.openCell i
  · let z : OpenDisk (c.dim i) := Classical.choose h
    have hz : c.interiorMap i z = y := Classical.choose_spec h
    have hne : z.val ≠ 0 := by
      intro hzero
      apply hy
      calc
        y = c.interiorMap i z := hz.symm
        _ = c.cellCenter i := congrArg (c.cell i) (Subtype.ext hzero)
    have hbase : c.radialValue i 1 y ∈ Set.range f := by
      rw [← hz]
      change c.radialValue i 1 (c.cell i (openDiskInclusion _ z)) ∈ Set.range f
      rw [c.radialValue_cell]
      apply c.boundary_mem
      change ‖radialPoint 1 z.val‖ = 1
      simpa using norm_radialPoint (1 : unitInterval) hne
    exact ⟨(c.disjoint_openCell_base i).notMem_of_mem_right hbase, Or.inr hbase⟩
  · rw [c.radialValue_of_not_mem i 1 h]
    exact ⟨h, Or.inl rfl⟩

/-- A map omitting a cell centre can be pushed off that open cell, relative to the base. -/
theorem remove_cell_of_avoids_center {K : Type} [TopologicalSpace K]
    (i : c.ι) (g : C(K, Y)) (hg : ∀ x, g x ≠ c.cellCenter i) :
    ∃ g₂ : C(K, Y),
      g.HomotopicRel g₂ (g ⁻¹' Set.range f) ∧
      (∀ x, g₂ x ∉ c.openCell i) ∧
      (∀ x, g₂ x = g x ∨ g₂ x ∈ Set.range f) := by
  let j : C(K, {y : Y // y ≠ c.cellCenter i}) :=
    ⟨fun x => ⟨g x, hg x⟩, g.continuous.subtype_mk _⟩
  let F : C(unitInterval × K, Y) :=
    ⟨fun p => c.radialValue i p.1 (g p.2),
      (c.continuous_radialValue i).comp
        (continuous_fst.prodMk (j.continuous.comp continuous_snd))⟩
  let g₂ : C(K, Y) := F.comp ⟨fun x => (1, x), continuous_const.prodMk continuous_id⟩
  have H : g.HomotopyRel g₂ (g ⁻¹' Set.range f) :=
    { toContinuousMap := F
      map_zero_left := fun x => c.radialValue_zero i (g x)
      map_one_left := fun _ => rfl
      prop' := by
        rintro t x ⟨a, ha⟩
        change c.radialValue i t (g x) = g x
        rw [← ha, c.radialValue_base] }
  refine ⟨g₂, ⟨H⟩, ?_, ?_⟩
  · exact fun x => (c.radialValue_one i (g x) (hg x)).1
  · exact fun x => (c.radialValue_one i (g x) (hg x)).2

end DiskAttachment

end Submission.Obl.hs304_attached_high_disks_relative_compression
