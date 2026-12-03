import Submission.Obl.hs304_attached_high_disks_relative_compression.Definitions

noncomputable section

namespace Submission.Obl.hs304_attached_high_disks_relative_compression

open Set Metric Topology

theorem openDiskInclusion_isOpenEmbedding (n : ℕ) : IsOpenEmbedding (openDiskInclusion n) :=
  IsOpenEmbedding.inclusion ball_subset_closedBall (isOpen_ball.preimage continuous_subtype_val)

namespace DiskAttachment

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)}
  (c : DiskAttachment f)

theorem open_iff (U : Set Y) : IsOpen U ↔
    IsOpen (f ⁻¹' U) ∧ ∀ i, IsOpen (c.cell i ⁻¹' U) := by
  simpa only [preimage_compl, isClosed_compl_iff] using c.closed_iff Uᶜ

theorem interiorMap_injective (i : c.ι) : Function.Injective (c.interiorMap i) := by
  intro z w h
  have heq := c.interior_injective (a₁ := ⟨i, z⟩) (a₂ := ⟨i, w⟩) h
  exact eq_of_heq (Sigma.mk.inj_iff.mp heq).2

theorem interior_not_mem_base (i : c.ι) (z : OpenDisk (c.dim i)) :
    c.interiorMap i z ∉ Set.range f := by
  rintro ⟨x, hx⟩
  exact c.interior_ne_base i z x hx.symm

/-- A disk point mapping to an open cell is itself an interior point. -/
theorem norm_lt_of_cell_eq_interior {i j : c.ι} {x : ClosedDisk (c.dim j)}
    {z : OpenDisk (c.dim i)} (h : c.cell j x = c.interiorMap i z) :
    ‖(x : CellSpace (c.dim j))‖ < 1 := by
  by_contra hn
  have heq : ‖(x : CellSpace (c.dim j))‖ = 1 :=
    le_antisymm (mem_closedBall_zero_iff.mp x.property) (le_of_not_gt hn)
  exact c.interior_not_mem_base i z (h ▸ c.boundary_mem j x heq)

/-- Open cells do not intersect characteristic disks with another index. -/
theorem index_eq_of_cell_eq_interior {i j : c.ι} {x : ClosedDisk (c.dim j)}
    {z : OpenDisk (c.dim i)} (h : c.cell j x = c.interiorMap i z) : j = i := by
  have hx := c.norm_lt_of_cell_eq_interior h
  let w : OpenDisk (c.dim j) := ⟨x.val, mem_ball_zero_iff.mpr hx⟩
  have heq := c.interior_injective (a₁ := ⟨j, w⟩) (a₂ := ⟨i, z⟩) h
  exact congrArg Sigma.fst heq

/-- On an open cell, the full characteristic map has the expected inverse. -/
theorem eq_of_cell_eq_interior {i : c.ι} {x : ClosedDisk (c.dim i)}
    {z : OpenDisk (c.dim i)} (h : c.cell i x = c.interiorMap i z) :
    x = openDiskInclusion _ z := by
  have hx := c.norm_lt_of_cell_eq_interior h
  let w : OpenDisk (c.dim i) := ⟨x.val, mem_ball_zero_iff.mpr hx⟩
  have hw : w = z := c.interiorMap_injective i h
  exact Subtype.ext (congrArg (fun v : OpenDisk (c.dim i) => v.val) hw)

theorem preimage_interior_image (i : c.ι) (S : Set (OpenDisk (c.dim i))) :
    c.cell i ⁻¹' (c.interiorMap i '' S) = openDiskInclusion _ '' S := by
  ext x
  constructor
  · rintro ⟨z, hz, heq⟩
    exact ⟨z, hz, (c.eq_of_cell_eq_interior heq.symm).symm⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, rfl⟩

theorem preimage_interior_image_of_ne {i j : c.ι} (hji : j ≠ i)
    (S : Set (OpenDisk (c.dim i))) : c.cell j ⁻¹' (c.interiorMap i '' S) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨z, _, hz⟩
  exact hji (c.index_eq_of_cell_eq_interior hz.symm)

theorem base_preimage_interior_image (i : c.ι) (S : Set (OpenDisk (c.dim i))) :
    f ⁻¹' (c.interiorMap i '' S) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨z, _, hz⟩
  exact c.interior_ne_base i z x hz

/-- Each open characteristic map is an open embedding. -/
theorem interiorMap_isOpenEmbedding (i : c.ι) : IsOpenEmbedding (c.interiorMap i) := by
  classical
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap (c.interiorMap i).continuous
    (c.interiorMap_injective i)
  intro S hS
  apply (c.open_iff _).mpr
  constructor
  · rw [c.base_preimage_interior_image]
    exact isOpen_empty
  · intro j
    by_cases hji : j = i
    · subst j
      rw [c.preimage_interior_image]
      exact (openDiskInclusion_isOpenEmbedding _).isOpenMap _ hS
    · rw [c.preimage_interior_image_of_ne hji]
      exact isOpen_empty

theorem isOpen_openCell (i : c.ι) : IsOpen (c.openCell i) :=
  (c.interiorMap_isOpenEmbedding i).isOpen_range

theorem disjoint_openCell_base (i : c.ι) : Disjoint (c.openCell i) (Set.range f) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z, rfl⟩ hz
  exact c.interior_not_mem_base i z hz

theorem disjoint_openCell {i j : c.ι} (hij : i ≠ j) :
    Disjoint (c.openCell i) (c.openCell j) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
  have h := c.interior_injective (a₁ := ⟨i, z⟩) (a₂ := ⟨j, w⟩) hw.symm
  exact hij (congrArg Sigma.fst h)

/-- A closed set lying strictly inside one disk has closed image in the attachment. -/
theorem isClosed_interior_image (i : c.ι) (S : Set (OpenDisk (c.dim i)))
    (hS : IsClosed (openDiskInclusion _ '' S)) : IsClosed (c.interiorMap i '' S) := by
  classical
  apply (c.closed_iff _).mpr
  constructor
  · rw [c.base_preimage_interior_image]
    exact isClosed_empty
  · intro j
    by_cases hji : j = i
    · subst j
      rwa [c.preimage_interior_image]
    · rw [c.preimage_interior_image_of_ne hji]
      exact isClosed_empty

/-- Closed inner balls remain closed even when the base is only T1. -/
theorem isClosed_innerBall (i : c.ι) (r : ℝ) (hr : r < 1) :
    IsClosed (c.interiorMap i '' {z | ‖(z : CellSpace (c.dim i))‖ ≤ r}) := by
  apply c.isClosed_interior_image
  have heq :
      openDiskInclusion (c.dim i) '' {z | ‖(z : CellSpace (c.dim i))‖ ≤ r} =
      {z : ClosedDisk (c.dim i) | ‖(z : CellSpace (c.dim i))‖ ≤ r} := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw
    · intro hz
      exact ⟨⟨z.val, mem_ball_zero_iff.mpr (hz.trans_lt hr)⟩, hz, rfl⟩
  rw [heq]
  exact isClosed_le continuous_subtype_val.norm continuous_const

/-- The topology tests closedness of a set selecting at most one point per open cell. -/
theorem isClosed_of_subsingleton_inter_openCell {S : Set Y}
    (hbase : Disjoint S (Set.range f))
    (hS : ∀ i, (S ∩ c.openCell i).Subsingleton) : IsClosed S := by
  apply (c.closed_iff _).mpr
  constructor
  · have heq : f ⁻¹' S = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      exact fun x hx => hbase.notMem_of_mem_left hx (Set.mem_range_self x)
    rw [heq]
    exact isClosed_empty
  · intro i
    have hlt (x : ClosedDisk (c.dim i)) (hx : x ∈ c.cell i ⁻¹' S) :
        ‖(x : CellSpace (c.dim i))‖ < 1 := by
      by_contra hn
      have heq := le_antisymm (mem_closedBall_zero_iff.mp x.property) (le_of_not_gt hn)
      exact hbase.notMem_of_mem_left hx (c.boundary_mem i x heq)
    have hsub : (c.cell i ⁻¹' S).Subsingleton := by
      intro x hx y hy
      let z : OpenDisk (c.dim i) := ⟨y.val, mem_ball_zero_iff.mpr (hlt y hy)⟩
      have hycell : c.cell i y ∈ c.openCell i := ⟨z, rfl⟩
      have hxcell : c.cell i x ∈ c.openCell i :=
        ⟨⟨x.val, mem_ball_zero_iff.mpr (hlt x hx)⟩, rfl⟩
      have heq : c.cell i x = c.cell i y := hS i ⟨hx, hxcell⟩ ⟨hy, hycell⟩
      exact c.eq_of_cell_eq_interior (z := z) heq
    exact hsub.finite.isClosed

/-- A compact subset meets only finitely many newly attached open cells. -/
theorem finite_cells_meeting_compact {K : Set Y} (hK : IsCompact K) :
    {i : c.ι | (K ∩ c.openCell i).Nonempty}.Finite := by
  classical
  let J : Set c.ι := {i | (K ∩ c.openCell i).Nonempty}
  choose p hp using fun i : J => i.property
  have hinj : Function.Injective p := by
    intro i j h
    apply Subtype.ext
    by_contra hij
    exact Set.disjoint_left.mp (c.disjoint_openCell hij) (hp i).2 (h ▸ (hp j).2)
  have hclosed (S : Set Y) (hS : S ⊆ Set.range p) : IsClosed S := by
    apply c.isClosed_of_subsingleton_inter_openCell
    · rw [Set.disjoint_left]
      rintro _ hmem hbase
      obtain ⟨i, rfl⟩ := hS hmem
      exact Set.disjoint_left.mp (c.disjoint_openCell_base i.val) (hp i).2 hbase
    · intro i x hx y hy
      obtain ⟨j, rfl⟩ := hS hx.1
      obtain ⟨l, rfl⟩ := hS hy.1
      have hj : j.val = i := by
        by_contra hji
        exact Set.disjoint_left.mp (c.disjoint_openCell hji) (hp j).2 hx.2
      have hl : l.val = i := by
        by_contra hli
        exact Set.disjoint_left.mp (c.disjoint_openCell hli) (hp l).2 hy.2
      exact congrArg p (Subtype.ext (hj.trans hl.symm))
  have hdisc : IsDiscrete (Set.range p) := by
    apply isDiscrete_iff_forall_mem_exists_isClosed.mpr
    intro S hS
    exact ⟨S, hclosed S hS, inter_eq_left.mpr hS⟩
  have hcompact : IsCompact (Set.range p) :=
    hK.of_isClosed_subset (hclosed _ subset_rfl) (by
      rintro _ ⟨i, rfl⟩
      exact (hp i).1)
  have hfin : (Set.range p).Finite := hcompact.finite hdisc
  have : Finite (Set.range p) := hfin.to_subtype
  have : Finite J := Finite.of_injective (Set.rangeFactorization p)
    (fun i j h => hinj (congrArg Subtype.val h))
  exact Set.toFinite J

end DiskAttachment

end Submission.Obl.hs304_attached_high_disks_relative_compression
