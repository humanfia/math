-- HS port (seed package oai_304_hilbert_smith, 2026-10-19). Source: our own LOT tree
-- hilbert_smith_padic_dimension_three, lib 73afa41051ce, obligation o001 `hs_newman` (accepted at 7a6a378dc46f),
-- file Submission/Obl/hs_newman/Cyclic/CoverCharts.lean. Proved there under the same toolchain and pins (Lean v4.35.0-rc3,
-- Mathlib 5e0c4e5, lean-pool e9d53e9c). Changes: names and module paths renamed
-- Submission.Obl.* -> Submission.Seed.HSPort.*, Submission.Seed.HilbertSmith ->
-- Submission.Seed.HSPort.HilbertSmith, Submission.<obligation> ->
-- Submission.Seed.HSPort.<obligation>; nothing else. Authors: the LOT sessions of that
-- tree (<team>); license: ours.
module

/- Adapted from same-tree o008/x0017 commit 2618167, CoverCharts.lean. -/

public import Mathlib

public section

set_option autoImplicit false

open Set Function Topology

noncomputable section

namespace Submission.Seed.HSPort.hs_newman.Cyclic

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {ι : Type}

/-- An evenly covered neighborhood, recorded by its individual open sheets. -/
structure CoverChart (f : X → Y) (y : Y) (ι : Type) where
  base : Set Y
  open_base : IsOpen base
  mem_base : y ∈ base
  lift : ι → C(base, X)
  open_embedding : ∀ i, IsOpenEmbedding (lift i)
  proj_lift : ∀ i b, f (lift i b) = b.val
  disjoint : Pairwise (Disjoint on fun i => range (lift i))
  cover : f ⁻¹' base = ⋃ i, range (lift i)

/-- Mathlib's product description of an evenly covered neighborhood produces
open, disjoint sheets. -/
theorem nonempty_coverChart {f : X → Y} {y : Y} [TopologicalSpace ι]
    (h : IsEvenlyCovered f y ι) : Nonempty (CoverChart f y ι) := by
  obtain ⟨hι, B, hy, hB, hpre, e, he⟩ := h
  let := hι
  let s : ι → C(B, X) := fun i =>
    ⟨fun b => (e.symm (b, i)).val,
      continuous_subtype_val.comp (e.symm.continuous.comp (Continuous.prodMk_left i))⟩
  have hs_inj (i : ι) : Injective (s i) := by
    intro a b hab
    exact congrArg Prod.fst (e.symm.injective (Subtype.ext hab))
  have hs_open (i : ι) : IsOpenMap (s i) := by
    apply hpre.isOpenMap_subtype_val.comp
    apply e.symm.isOpenMap.comp
    intro S hS
    have hprod : (fun b : B => (b, i)) '' S = S ×ˢ {i} := by
      ext z
      constructor
      · rintro ⟨b, hb, rfl⟩
        exact ⟨hb, rfl⟩
      · rintro ⟨hz, hzi⟩
        exact ⟨z.1, hz, Prod.ext rfl (mem_singleton_iff.mp hzi).symm⟩
    rw [hprod]
    exact hS.prod (isOpen_discrete _)
  refine ⟨{ base := B
            open_base := hB
            mem_base := hy
            lift := s
            open_embedding := fun i =>
              .of_continuous_injective_isOpenMap (s i).continuous (hs_inj i) (hs_open i)
            proj_lift := ?_
            disjoint := ?_
            cover := ?_ }⟩
  · intro i b
    change f (e.symm (b, i)).val = b.val
    rw [← he, e.apply_symm_apply]
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro x ⟨a, ha⟩ ⟨b, hb⟩
    have hh : e.symm (a, i) = e.symm (b, j) := Subtype.ext (ha.trans hb.symm)
    exact hij (congrArg Prod.snd (e.symm.injective hh))
  · ext x
    constructor
    · intro hx
      let z : f ⁻¹' B := ⟨x, hx⟩
      refine mem_iUnion.mpr ⟨(e z).2, (e z).1, ?_⟩
      exact congrArg Subtype.val (e.symm_apply_apply z)
    · intro hx
      obtain ⟨i, b, rfl⟩ := mem_iUnion.mp hx
      exact (e.symm (b, i)).property

namespace CoverChart

variable {f : X → Y} {y : Y} (c : CoverChart f y ι)

@[expose] def sheet (i : ι) : Set X := range (c.lift i)

theorem open_sheet (i : ι) : IsOpen (c.sheet i) := (c.open_embedding i).isOpen_range

/-- The homeomorphism identifying a sheet with the base neighborhood. -/
@[expose] def sheetHomeomorph (i : ι) : c.base ≃ₜ c.sheet i :=
  (Equiv.ofInjective (c.lift i) (c.open_embedding i).injective).toHomeomorphOfContinuousOpen
    ((c.lift i).continuous.subtype_mk _) ((c.open_embedding i).isOpenMap.codRestrict _)

@[expose] def point (i : ι) : X := c.lift i ⟨y, c.mem_base⟩

theorem point_mem_sheet (i : ι) : c.point i ∈ c.sheet i := ⟨_, rfl⟩

theorem point_maps (i : ι) : f (c.point i) = y := c.proj_lift i _

theorem sheet_fiber (i : ι) : c.sheet i ∩ f ⁻¹' {y} = {c.point i} := by
  ext x
  constructor
  · rintro ⟨⟨b, rfl⟩, hb⟩
    have he : b = ⟨y, c.mem_base⟩ := Subtype.ext ((c.proj_lift i b).symm.trans hb)
    exact congrArg (c.lift i) he
  · rintro rfl
    exact ⟨c.point_mem_sheet i, c.point_maps i⟩

theorem fiber_subset_sheets : f ⁻¹' {y} ⊆ ⋃ i, c.sheet i := by
  change f ⁻¹' {y} ⊆ ⋃ i, range (c.lift i)
  rw [← c.cover]
  exact preimage_mono (singleton_subset_iff.mpr c.mem_base)

theorem complement_fiber_cover : (f ⁻¹' {y})ᶜ ∪ (⋃ i, c.sheet i) = univ := by
  apply Set.eq_univ_of_forall
  intro x
  by_cases hx : x ∈ f ⁻¹' {y}
  · exact Or.inr (c.fiber_subset_sheets hx)
  · exact Or.inl hx

/-- The same sheets evenly cover every point of the base neighborhood. -/
@[expose] def recenter (z : Y) (hz : z ∈ c.base) : CoverChart f z ι :=
  { c with mem_base := hz }

/-- Relabel the sheets of an evenly covered neighborhood. -/
@[expose] def reindex {κ : Type} (e : ι ≃ κ) : CoverChart f y κ where
  base := c.base
  open_base := c.open_base
  mem_base := c.mem_base
  lift := fun i => c.lift (e.symm i)
  open_embedding := fun i => c.open_embedding (e.symm i)
  proj_lift := fun i => c.proj_lift (e.symm i)
  disjoint := fun _ _ h => c.disjoint (fun he => h (e.symm.injective he))
  cover := by
    rw [c.cover]
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨e i, by simpa only [e.symm_apply_apply] using hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨e.symm i, hi⟩

end CoverChart

/-- A quotient covering has charts indexed by its acting group. -/
theorem nonempty_quotient_coverChart {G : Type} [Group G] [MulAction G X]
    (f : C(X, Y)) (hf : IsQuotientCoveringMap f G) (y : Y) :
    Nonempty (CoverChart f y G) := by
  obtain ⟨x, hx⟩ := hf.surjective y
  obtain ⟨c⟩ := nonempty_coverChart (IsQuotientCoveringMap.isCoveringMap f G hf y)
  exact ⟨c.reindex (hf.fiberEquivGroup ⟨x, hx⟩)⟩

end Submission.Seed.HSPort.hs_newman.Cyclic
