-- Adapted from this LOT tree, o093/x0192 at 34cb04e, Submission/Obl/Piccirillo__boundaryProductOfIncompressibleTorus/NormalSides.lean.
import Mathlib

/-! The normal double cover of a locally flat surface and coherent side neighborhoods. -/

noncomputable section

namespace Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.Filling.NormalSides

section
open Set Filter Topology
variable {E : Type*} [TopologicalSpace E]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_locally_flat_disk_compression_neighborhood.LocalSeparation, obligation o188, Submission/Obl/hs_locally_flat_disk_compression_neighborhood/SideGerms.lean:11-22, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_locally_flat_disk_compression_neighborhood | open Set Filter Topology | variable {E : Type*} [TopologicalSpace E]
/-- Two locally connected sides of a surface near a point. -/
structure LocalSeparation (S : Set E) (x : E) where
  neighborhood : Set E
  neighborhood_mem : neighborhood ∈ 𝓝 x
  side : Bool → Set E
  open_side : ∀ b, IsOpen (side b)
  side_subset : ∀ b, side b ⊆ neighborhood \ S
  disjoint_sides : Disjoint (side false) (side true)
  cover : neighborhood \ S ⊆ side false ∪ side true
  closure_sides : ∀ b, x ∈ closure (side b)
  connected_refinement : ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x,
    V ⊆ U ∩ neighborhood ∧ ∀ b, IsPreconnected (V ∩ side b)

end

section
open Set Filter Topology
variable {E : Type*} [TopologicalSpace E]
namespace LocalSeparation
variable {S : Set E} {x : E}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_locally_flat_disk_compression_neighborhood.LocalSeparation.side_ne_germ, obligation o188, Submission/Obl/hs_locally_flat_disk_compression_neighborhood/SideGerms.lean:28-32, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_locally_flat_disk_compression_neighborhood | open Set Filter Topology | variable {E : Type*} [TopologicalSpace E] | namespace LocalSeparation | variable {S : Set E} {x : E}
theorem side_ne_germ (c : LocalSeparation S x) :
    ¬ ((fun y => y ∈ c.side false) =ᶠ[𝓝 x] (fun y => y ∈ c.side true)) := by
  intro h
  obtain ⟨y, hy, hp⟩ := mem_closure_iff_nhds.mp (c.closure_sides false) _ h
  exact Set.disjoint_left.mp c.disjoint_sides hp ((Iff.of_eq hy).mp hp)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_locally_flat_disk_compression_neighborhood.LocalSeparation.connected_piece, obligation o188, Submission/Obl/hs_locally_flat_disk_compression_neighborhood/SideGerms.lean:34-41, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_locally_flat_disk_compression_neighborhood | open Set Filter Topology | variable {E : Type*} [TopologicalSpace E] | namespace LocalSeparation | variable {S : Set E} {x : E}
private theorem connected_piece (d : LocalSeparation S x) (T : Set E)
    (hT : IsPreconnected T) (hsub : T ⊆ d.neighborhood \ S) :
    T ⊆ d.side false ∨ T ⊆ d.side true := by
  apply isPreconnected_iff_subset_of_disjoint.mp hT _ _ (d.open_side false) (d.open_side true)
    (hsub.trans d.cover)
  apply eq_empty_iff_forall_notMem.mpr
  rintro y ⟨_, hp, hn⟩
  exact Set.disjoint_left.mp d.disjoint_sides hp hn

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_locally_flat_disk_compression_neighborhood.LocalSeparation.side_germs_dichotomy, obligation o188, Submission/Obl/hs_locally_flat_disk_compression_neighborhood/SideGerms.lean:43-85, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_locally_flat_disk_compression_neighborhood | open Set Filter Topology | variable {E : Type*} [TopologicalSpace E] | namespace LocalSeparation | variable {S : Set E} {x : E}
/-- Two local separations have the same pair of side germs. -/
theorem side_germs_dichotomy (c d : LocalSeparation S x) :
    (((fun y => y ∈ c.side false) =ᶠ[𝓝 x] (fun y => y ∈ d.side false)) ∧
      ((fun y => y ∈ c.side true) =ᶠ[𝓝 x] (fun y => y ∈ d.side true))) ∨
    (((fun y => y ∈ c.side false) =ᶠ[𝓝 x] (fun y => y ∈ d.side true)) ∧
      ((fun y => y ∈ c.side true) =ᶠ[𝓝 x] (fun y => y ∈ d.side false))) := by
  obtain ⟨V, hV, hsub, hconn⟩ := c.connected_refinement d.neighborhood d.neighborhood_mem
  have hinto (b : Bool) : V ∩ c.side b ⊆ d.neighborhood \ S := by
    intro y hy
    exact ⟨(hsub hy.1).1, (c.side_subset b hy.2).2⟩
  have hchoice (b : Bool) := connected_piece d (V ∩ c.side b) (hconn b) (hinto b)
  have impossible (b : Bool) (hf : V ∩ c.side false ⊆ d.side b)
      (ht : V ∩ c.side true ⊆ d.side b) : False := by
    obtain ⟨y, hyV, hy⟩ := mem_closure_iff_nhds.mp (d.closure_sides (!b)) V hV
    have hyc : y ∈ c.neighborhood \ S := ⟨(hsub hyV).2, (d.side_subset (!b) hy).2⟩
    have hsame : y ∈ d.side b := (c.cover hyc).elim
      (fun hp => hf ⟨hyV, hp⟩) (fun hp => ht ⟨hyV, hp⟩)
    cases b
    · exact Set.disjoint_left.mp d.disjoint_sides hsame hy
    · exact Set.disjoint_left.mp d.disjoint_sides hy hsame
  have hequal (b a : Bool) (hba : V ∩ c.side b ⊆ d.side a)
      (hother : V ∩ c.side (!b) ⊆ d.side (!a)) :
      (fun y => y ∈ c.side b) =ᶠ[𝓝 x] (fun y => y ∈ d.side a) := by
    filter_upwards [hV] with y hyV
    apply propext
    constructor
    · intro hy
      exact hba ⟨hyV, hy⟩
    · intro hy
      have hyc : y ∈ c.neighborhood \ S := ⟨(hsub hyV).2, (d.side_subset a hy).2⟩
      have hcover : y ∈ c.side b ∨ y ∈ c.side (!b) := by
        cases b <;> simpa only [Bool.not_false, Bool.not_true, mem_union, or_comm] using c.cover hyc
      rcases hcover with h | h
      · exact h
      · have hneg := hother ⟨hyV, h⟩
        cases a
        · exact (Set.disjoint_left.mp d.disjoint_sides hy hneg).elim
        · exact (Set.disjoint_left.mp d.disjoint_sides hneg hy).elim
  rcases hchoice false with hf | hf <;> rcases hchoice true with ht | ht
  · exact (impossible false hf ht).elim
  · exact Or.inl ⟨hequal false false hf ht, hequal true true ht hf⟩
  · exact Or.inr ⟨hequal false true hf ht, hequal true false ht hf⟩
  · exact (impossible true hf ht).elim

end LocalSeparation
end

section
open Set Filter Topology
variable {E : Type*} [TopologicalSpace E]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_locally_flat_disk_compression_neighborhood.isOpen_germ_equality, obligation o188, Submission/Obl/hs_locally_flat_disk_compression_neighborhood/SideGerms.lean:89-95, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_locally_flat_disk_compression_neighborhood | open Set Filter Topology | variable {E : Type*} [TopologicalSpace E]
/-- Equality of two ambient germs is an open condition on their base point. -/
theorem isOpen_germ_equality {Y : Type*} (f g : E → Y) :
    IsOpen {x | Germ.ofFun (l := 𝓝 x) f = Germ.ofFun (l := 𝓝 x) g} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have h := (Germ.coe_eq.mp hx).eventually_nhds
  exact h.mono fun y hy => Germ.coe_eq.mpr hy

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_locally_flat_disk_compression_neighborhood.FlatChart, obligation o188, Submission/Obl/hs_locally_flat_disk_compression_neighborhood/SideGerms.lean:97-101, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_locally_flat_disk_compression_neighborhood | open Set Filter Topology | variable {E : Type*} [TopologicalSpace E]
/-- A full product chart for the surface, with no choice of global side. -/
structure FlatChart (S : Set E) where
  map : C(ℂ × ℝ, E)
  embedding : IsOpenEmbedding map
  surface_iff : ∀ q, map q ∈ S ↔ q.2 = 0

end

section
open Set Filter Topology
variable {E : Type*} [TopologicalSpace E]
namespace FlatChart
open Metric
variable {S : Set E}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_locally_flat_disk_compression_neighborhood.FlatChart.half, obligation o188, Submission/Obl/hs_locally_flat_disk_compression_neighborhood/SideGerms.lean:109-110, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_locally_flat_disk_compression_neighborhood | open Set Filter Topology | variable {E : Type*} [TopologicalSpace E] | namespace FlatChart | open Metric | variable {S : Set E}
def half (b : Bool) : Set (ℂ × ℝ) :=
  univ ×ˢ (if b then Ioi (0 : ℝ) else Iio (0 : ℝ))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_locally_flat_disk_compression_neighborhood.FlatChart.side, obligation o188, Submission/Obl/hs_locally_flat_disk_compression_neighborhood/SideGerms.lean:112-112, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_locally_flat_disk_compression_neighborhood | open Set Filter Topology | variable {E : Type*} [TopologicalSpace E] | namespace FlatChart | open Metric | variable {S : Set E}
def side (c : FlatChart S) (b : Bool) : Set E := c.map '' half b

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_locally_flat_disk_compression_neighborhood.FlatChart.half_convex, obligation o188, Submission/Obl/hs_locally_flat_disk_compression_neighborhood/SideGerms.lean:114-117, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_locally_flat_disk_compression_neighborhood | open Set Filter Topology | variable {E : Type*} [TopologicalSpace E] | namespace FlatChart | open Metric | variable {S : Set E}
theorem half_convex (b : Bool) : Convex ℝ (half b) := by
  cases b
  · exact convex_univ.prod (convex_Iio _)
  · exact convex_univ.prod (convex_Ioi _)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_locally_flat_disk_compression_neighborhood.FlatChart.half_open, obligation o188, Submission/Obl/hs_locally_flat_disk_compression_neighborhood/SideGerms.lean:119-122, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_locally_flat_disk_compression_neighborhood | open Set Filter Topology | variable {E : Type*} [TopologicalSpace E] | namespace FlatChart | open Metric | variable {S : Set E}
theorem half_open (b : Bool) : IsOpen (half b) := by
  cases b <;> simp only [half, Bool.false_eq_true, ↓reduceIte]
  · exact isOpen_univ.prod isOpen_Iio
  · exact isOpen_univ.prod isOpen_Ioi

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_locally_flat_disk_compression_neighborhood.FlatChart.mem_closure_half, obligation o188, Submission/Obl/hs_locally_flat_disk_compression_neighborhood/SideGerms.lean:124-125, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_locally_flat_disk_compression_neighborhood | open Set Filter Topology | variable {E : Type*} [TopologicalSpace E] | namespace FlatChart | open Metric | variable {S : Set E}
theorem mem_closure_half (z : ℂ) (b : Bool) : (z, 0) ∈ closure (half b) := by
  cases b <;> simp [half, closure_prod_eq, closure_Iio, closure_Ioi]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_locally_flat_disk_compression_neighborhood.FlatChart.side_subset, obligation o188, Submission/Obl/hs_locally_flat_disk_compression_neighborhood/SideGerms.lean:127-132, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_locally_flat_disk_compression_neighborhood | open Set Filter Topology | variable {E : Type*} [TopologicalSpace E] | namespace FlatChart | open Metric | variable {S : Set E}
theorem side_subset (c : FlatChart S) (b : Bool) : c.side b ⊆ range c.map \ S := by
  rintro x ⟨q, hq, rfl⟩
  refine ⟨mem_range_self q, ?_⟩
  intro hs
  have hz : q.2 = 0 := (c.surface_iff q).mp hs
  cases b <;> simp [half, hz] at hq

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_locally_flat_disk_compression_neighborhood.FlatChart.localSeparation, obligation o188, Submission/Obl/hs_locally_flat_disk_compression_neighborhood/SideGerms.lean:134-169, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_locally_flat_disk_compression_neighborhood | open Set Filter Topology | variable {E : Type*} [TopologicalSpace E] | namespace FlatChart | open Metric | variable {S : Set E}
/-- A full flat chart gives two locally connected sides at each central point. -/
def localSeparation (c : FlatChart S) (z : ℂ) : LocalSeparation S (c.map (z, 0)) where
  neighborhood := range c.map
  neighborhood_mem := c.embedding.isOpen_range.mem_nhds (mem_range_self (z, 0))
  side := c.side
  open_side b := c.embedding.isOpenMap _ (half_open b)
  side_subset := c.side_subset
  disjoint_sides := by
    apply Set.disjoint_left.mpr
    rintro x ⟨q, hq, hqx⟩ ⟨r, hr, hrx⟩
    have hqr : q = r := c.embedding.injective (hqx.trans hrx.symm)
    subst r
    have hneg : q.2 < 0 := hq.2
    have hpos : 0 < q.2 := hr.2
    exact (not_lt_of_gt hneg) hpos
  cover := by
    rintro x ⟨⟨q, rfl⟩, hs⟩
    have ht : q.2 ≠ 0 := fun h => hs ((c.surface_iff q).mpr h)
    rcases lt_or_gt_of_ne ht with ht | ht
    · exact Or.inl ⟨q, ⟨mem_univ _, ht⟩, rfl⟩
    · exact Or.inr ⟨q, ⟨mem_univ _, ht⟩, rfl⟩
  closure_sides b := image_closure_subset_closure_image c.map.continuous
    (mem_image_of_mem _ (mem_closure_half z b))
  connected_refinement := by
    intro U hU
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp (c.map.continuous.continuousAt.preimage_mem_nhds hU)
    let B := ball (z, (0 : ℝ)) ε
    refine ⟨c.map '' B, (c.embedding.isOpenMap _ isOpen_ball).mem_nhds
      ⟨(z, 0), mem_ball_self hε, rfl⟩, ?_, ?_⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨hεU hq, mem_range_self q⟩
    · intro b
      have heq : c.map '' B ∩ c.side b = c.map '' (B ∩ half b) := by
        exact (image_inter c.embedding.injective).symm
      rw [heq]
      exact ((convex_ball _ _).inter (half_convex b)).isPreconnected.image _ c.map.continuous.continuousOn

end FlatChart
end

section
open Set Filter Topology
namespace FlatChart
variable {E : Type*} [TopologicalSpace E] {S : Set E}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_locally_flat_disk_compression_neighborhood.FlatChart.base, obligation o188, Submission/Obl/hs_locally_flat_disk_compression_neighborhood/NormalCover.lean:15-15, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_locally_flat_disk_compression_neighborhood | open Set Filter Topology | namespace FlatChart | variable {E : Type*} [TopologicalSpace E] {S : Set E}
def base (c : FlatChart S) : Set S := Subtype.val ⁻¹' range c.map

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_locally_flat_disk_compression_neighborhood.FlatChart.base_open, obligation o188, Submission/Obl/hs_locally_flat_disk_compression_neighborhood/NormalCover.lean:17-18, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_locally_flat_disk_compression_neighborhood | open Set Filter Topology | namespace FlatChart | variable {E : Type*} [TopologicalSpace E] {S : Set E}
theorem base_open (c : FlatChart S) : IsOpen c.base :=
  c.embedding.isOpen_range.preimage continuous_subtype_val

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_locally_flat_disk_compression_neighborhood.FlatChart.atPoint, obligation o188, Submission/Obl/hs_locally_flat_disk_compression_neighborhood/NormalCover.lean:20-35, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_locally_flat_disk_compression_neighborhood | open Set Filter Topology | namespace FlatChart | variable {E : Type*} [TopologicalSpace E] {S : Set E}
def atPoint (c : FlatChart S) (s : S) (hs : s ∈ c.base) : LocalSeparation S s.val := by
  let q : ℂ × ℝ := Classical.choose hs
  have hq : c.map q = s.val := Classical.choose_spec hs
  have ht : q.2 = 0 := (c.surface_iff q).mp (by rw [hq]; exact s.property)
  have heq : c.map (q.1, 0) = s.val := by simpa only [← ht, Prod.mk.eta] using hq
  let r := c.localSeparation q.1
  exact
    { neighborhood := range c.map
      neighborhood_mem := heq ▸ r.neighborhood_mem
      side := c.side
      open_side := r.open_side
      side_subset := r.side_subset
      disjoint_sides := r.disjoint_sides
      cover := r.cover
      closure_sides := fun b => heq ▸ r.closure_sides b
      connected_refinement := heq ▸ r.connected_refinement }

end FlatChart
end

section
open Set Filter Topology
namespace NormalCover
variable {E ι : Type*} [TopologicalSpace E] {S : Set E} (c : ι → FlatChart S)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_locally_flat_disk_compression_neighborhood.NormalCover.sideGerm, obligation o188, Submission/Obl/hs_locally_flat_disk_compression_neighborhood/NormalCover.lean:46-47, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_locally_flat_disk_compression_neighborhood | open Set Filter Topology | namespace NormalCover | variable {E ι : Type*} [TopologicalSpace E] {S : Set E} (c : ι → FlatChart S)
def sideGerm (i : ι) (b : Bool) (s : S) : Germ (𝓝 s.val) Prop :=
  Germ.ofFun (fun x => x ∈ (c i).side b)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_locally_flat_disk_compression_neighborhood.NormalCover.sideGerm_injective, obligation o188, Submission/Obl/hs_locally_flat_disk_compression_neighborhood/NormalCover.lean:49-57, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_locally_flat_disk_compression_neighborhood | open Set Filter Topology | namespace NormalCover | variable {E ι : Type*} [TopologicalSpace E] {S : Set E} (c : ι → FlatChart S)
theorem sideGerm_injective (i : ι) (s : S) (hs : s ∈ (c i).base) :
    Function.Injective (fun b => sideGerm c i b s) := by
  intro b a h
  have hn := (c i).atPoint s hs |>.side_ne_germ
  cases b <;> cases a
  · rfl
  · exact (hn (Germ.coe_eq.mp h)).elim
  · exact (hn (Germ.coe_eq.mp h.symm)).elim
  · rfl

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_locally_flat_disk_compression_neighborhood.NormalCover.Fiber, obligation o188, Submission/Obl/hs_locally_flat_disk_compression_neighborhood/NormalCover.lean:59-61, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_locally_flat_disk_compression_neighborhood | open Set Filter Topology | namespace NormalCover | variable {E ι : Type*} [TopologicalSpace E] {S : Set E} (c : ι → FlatChart S)
/-- The normal fiber consists of either half-neighborhood germ of any chart. -/
def Fiber (s : S) :=
  {g : Germ (𝓝 s.val) Prop // ∃ i, s ∈ (c i).base ∧ ∃ b, g = sideGerm c i b s}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_locally_flat_disk_compression_neighborhood.NormalCover.coordinate, obligation o188, Submission/Obl/hs_locally_flat_disk_compression_neighborhood/NormalCover.lean:63-75, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_locally_flat_disk_compression_neighborhood | open Set Filter Topology | namespace NormalCover | variable {E ι : Type*} [TopologicalSpace E] {S : Set E} (c : ι → FlatChart S)
def coordinate (i : ι) (s : S) (hs : s ∈ (c i).base) : Bool ≃ Fiber c s :=
  Equiv.ofBijective
    (fun b => ⟨sideGerm c i b s, i, hs, b, rfl⟩)
    ⟨fun b a h => sideGerm_injective c i s hs (congrArg Subtype.val h), by
      rintro ⟨g, j, hj, b, hg⟩
      have h := ((c i).atPoint s hs).side_germs_dichotomy ((c j).atPoint s hj)
      rcases h with ⟨hff, htt⟩ | ⟨hft, htf⟩
      · cases b
        · exact ⟨false, Subtype.ext ((Germ.coe_eq.mpr hff).trans hg.symm)⟩
        · exact ⟨true, Subtype.ext ((Germ.coe_eq.mpr htt).trans hg.symm)⟩
      · cases b
        · exact ⟨true, Subtype.ext ((Germ.coe_eq.mpr htf).trans hg.symm)⟩
        · exact ⟨false, Subtype.ext ((Germ.coe_eq.mpr hft).trans hg.symm)⟩⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_locally_flat_disk_compression_neighborhood.NormalCover.transition, obligation o188, Submission/Obl/hs_locally_flat_disk_compression_neighborhood/NormalCover.lean:80-85, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_locally_flat_disk_compression_neighborhood | open Set Filter Topology | namespace NormalCover | variable {E ι : Type*} [TopologicalSpace E] {S : Set E} (c : ι → FlatChart S)
def transition (i j : ι) (s : S) (b : Bool) : Bool := by
  classical
  exact if hi : s ∈ (c i).base then
    if hj : s ∈ (c j).base then (coordinate c j s hj).symm (coordinate c i s hi b)
    else b
  else b

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_locally_flat_disk_compression_neighborhood.NormalCover.transition_germ, obligation o188, Submission/Obl/hs_locally_flat_disk_compression_neighborhood/NormalCover.lean:87-92, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_locally_flat_disk_compression_neighborhood | open Set Filter Topology | namespace NormalCover | variable {E ι : Type*} [TopologicalSpace E] {S : Set E} (c : ι → FlatChart S)
theorem transition_germ (i j : ι) (s : S) (hi : s ∈ (c i).base)
    (hj : s ∈ (c j).base) (b : Bool) :
    sideGerm c j (transition c i j s b) s = sideGerm c i b s := by
  have heq := (coordinate c j s hj).apply_symm_apply (coordinate c i s hi b)
  have hv := congrArg (fun v : Fiber c s => v.val) heq
  have val (k : ι) (h : s ∈ (c k).base) (a : Bool) :
      ((coordinate c k s h) a).val = sideGerm c k a s := rfl
  simpa only [transition, dite_eq_left hi, dite_eq_left hj,val] using hv

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_locally_flat_disk_compression_neighborhood.NormalCover.transition_eq_iff, obligation o188, Submission/Obl/hs_locally_flat_disk_compression_neighborhood/NormalCover.lean:94-102, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_locally_flat_disk_compression_neighborhood | open Set Filter Topology | namespace NormalCover | variable {E ι : Type*} [TopologicalSpace E] {S : Set E} (c : ι → FlatChart S)
theorem transition_eq_iff (i j : ι) (s : S) (hi : s ∈ (c i).base)
    (hj : s ∈ (c j).base) (b a : Bool) :
    transition c i j s b = a ↔ sideGerm c i b s = sideGerm c j a s := by
  constructor
  · intro h
    rw [← transition_germ c i j s hi hj b, h]
  · intro h
    apply sideGerm_injective c j s hj
    exact (transition_germ c i j s hi hj b).trans h

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_locally_flat_disk_compression_neighborhood.NormalCover.transition_self, obligation o188, Submission/Obl/hs_locally_flat_disk_compression_neighborhood/NormalCover.lean:104-106, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_locally_flat_disk_compression_neighborhood | open Set Filter Topology | namespace NormalCover | variable {E ι : Type*} [TopologicalSpace E] {S : Set E} (c : ι → FlatChart S)
theorem transition_self (i : ι) (s : S) (hi : s ∈ (c i).base) (b : Bool) :
    transition c i i s b = b := by
  exact (transition_eq_iff c i i s hi hi b b).mpr rfl

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_locally_flat_disk_compression_neighborhood.NormalCover.transition_comp, obligation o188, Submission/Obl/hs_locally_flat_disk_compression_neighborhood/NormalCover.lean:108-114, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_locally_flat_disk_compression_neighborhood | open Set Filter Topology | namespace NormalCover | variable {E ι : Type*} [TopologicalSpace E] {S : Set E} (c : ι → FlatChart S)
theorem transition_comp (i j k : ι) (s : S) (hi : s ∈ (c i).base)
    (hj : s ∈ (c j).base) (hk : s ∈ (c k).base) (b : Bool) :
    transition c j k s (transition c i j s b) = transition c i k s b := by
  apply sideGerm_injective c k s hk
  dsimp only
  rw [transition_germ c j k s hj hk, transition_germ c i j s hi hj,
    transition_germ c i k s hi hk]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_locally_flat_disk_compression_neighborhood.NormalCover.isOpen_germ_eq, obligation o188, Submission/Obl/hs_locally_flat_disk_compression_neighborhood/NormalCover.lean:116-119, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_locally_flat_disk_compression_neighborhood | open Set Filter Topology | namespace NormalCover | variable {E ι : Type*} [TopologicalSpace E] {S : Set E} (c : ι → FlatChart S)
theorem isOpen_germ_eq (i j : ι) (b a : Bool) :
    IsOpen {s : S | sideGerm c i b s = sideGerm c j a s} :=
  (isOpen_germ_equality (fun x => x ∈ (c i).side b)
    (fun x => x ∈ (c j).side a)).preimage continuous_subtype_val

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_locally_flat_disk_compression_neighborhood.NormalCover.continuousAt_transition, obligation o188, Submission/Obl/hs_locally_flat_disk_compression_neighborhood/NormalCover.lean:121-138, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_locally_flat_disk_compression_neighborhood | open Set Filter Topology | namespace NormalCover | variable {E ι : Type*} [TopologicalSpace E] {S : Set E} (c : ι → FlatChart S)
theorem continuousAt_transition (i j : ι) (s : S) (hi : s ∈ (c i).base)
    (hj : s ∈ (c j).base) (b : Bool) :
    ContinuousAt (fun p : S × Bool => transition c i j p.1 p.2) (s, b) := by
  let a := transition c i j s b
  have heq : sideGerm c i b s = sideGerm c j a s :=
    (transition_eq_iff c i j s hi hj b a).mp rfl
  let V : Set S := (c i).base ∩ (c j).base ∩
    {s : S | sideGerm c i b s = sideGerm c j a s}
  have hV : IsOpen V := ((c i).base_open.inter (c j).base_open).inter (isOpen_germ_eq c i j b a)
  have hsV : s ∈ V := ⟨⟨hi, hj⟩, heq⟩
  have hN : V ×ˢ ({b} : Set Bool) ∈ 𝓝 (s, b) :=
    (hV.prod (isOpen_discrete ({b} : Set Bool))).mem_nhds ⟨hsV, mem_singleton b⟩
  have hconst : (fun p : S × Bool => transition c i j p.1 p.2) =ᶠ[𝓝 (s, b)] (fun _ => a) := by
    filter_upwards [hN] with p hp
    have hb : p.2 = b := hp.2
    rw [hb]
    exact (transition_eq_iff c i j p.1 hp.1.1.1 hp.1.1.2 b a).mpr hp.1.2
  exact continuousAt_const.congr_of_eventuallyEq hconst

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_locally_flat_disk_compression_neighborhood.NormalCover.bundleCore, obligation o188, Submission/Obl/hs_locally_flat_disk_compression_neighborhood/NormalCover.lean:140-151, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_locally_flat_disk_compression_neighborhood | open Set Filter Topology | namespace NormalCover | variable {E ι : Type*} [TopologicalSpace E] {S : Set E} (c : ι → FlatChart S)
/-- The normal side germs form a bundle with two-point fiber. -/
def bundleCore (hcover : ∀ s : S, ∃ i, s ∈ (c i).base) : FiberBundleCore ι S Bool where
  baseSet i := (c i).base
  isOpen_baseSet i := (c i).base_open
  indexAt s := (hcover s).choose
  mem_baseSet_at s := (hcover s).choose_spec
  coordChange := transition c
  coordChange_self := transition_self c
  continuousOn_coordChange i j := by
    intro p hp
    exact (continuousAt_transition c i j p.1 hp.1.1 hp.1.2 p.2).continuousWithinAt
  coordChange_comp i j k s hs b := transition_comp c i j k s hs.1.1 hs.1.2 hs.2 b

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_locally_flat_disk_compression_neighborhood.NormalCover.exists_locally_represented_choice, obligation o188, Submission/Obl/hs_locally_flat_disk_compression_neighborhood/NormalCover.lean:153-189, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_locally_flat_disk_compression_neighborhood | open Set Filter Topology | namespace NormalCover | variable {E ι : Type*} [TopologicalSpace E] {S : Set E} (c : ι → FlatChart S)
/-- Simple connectedness chooses one of the normal side germs consistently. -/
theorem exists_locally_represented_choice [SimplyConnectedSpace S] [LocallyPathConnectedSpace S]
    (hcover : ∀ s : S, ∃ i, s ∈ (c i).base) (s₀ : S) :
    ∃ σ : ∀ s : S, Fiber c s, ∀ s : S, ∃ (i : ι) (b : Bool),
      s ∈ (c i).base ∧ ∀ᶠ t in 𝓝 s, (σ t).val = sideGerm c i b t := by
  let Z := bundleCore c hcover
  have hcov : IsCoveringMap Z.proj := FiberBundle.isCoveringMap (F := Bool) (E := Z.Fiber)
  obtain ⟨q, hq, _⟩ := hcov.existsUnique_continuousMap_lifts (ContinuousMap.id S)
    s₀ (⟨s₀, false⟩ : Z.TotalSpace) rfl
  have hp (s : S) : Z.proj (q s) = s := congrFun hq.2 s
  let σ : ∀ s : S, Fiber c s := fun s =>
    ⟨sideGerm c (Z.indexAt s) (q s).snd s,
      Z.indexAt s, Z.mem_baseSet_at s, (q s).snd, rfl⟩
  refine ⟨σ, ?_⟩
  intro s
  let i := Z.indexAt s
  let b : Bool := (Z.localTriv i (q s)).2
  have hi : s ∈ (c i).base := Z.mem_baseSet_at s
  have hsource : q s ∈ (Z.localTriv i).source := by
    apply (Z.localTriv i).mem_source.mpr
    change Z.proj (q s) ∈ (c i).base
    rw [hp]
    exact hi
  have hct : ContinuousAt (fun t : S => (Z.localTriv i (q t)).2) s :=
    (((Z.localTriv i).toOpenPartialHomeomorph.continuousAt hsource).comp
      q.continuous.continuousAt).snd
  have hconst : ∀ᶠ t in 𝓝 s, (Z.localTriv i (q t)).2 = b :=
    hct.preimage_mem_nhds ((isOpen_discrete ({b} : Set Bool)).mem_nhds (mem_singleton b))
  refine ⟨i, b, hi, ?_⟩
  filter_upwards [hconst, (c i).base_open.mem_nhds hi] with t ht hti
  have htr : transition c (Z.indexAt t) i t (q t).snd = b := by
    rw [Z.localTriv_apply] at ht
    change transition c (Z.indexAt (Z.proj (q t))) i (Z.proj (q t)) (q t).snd = b at ht
    rwa [hp t] at ht
  change sideGerm c (Z.indexAt t) (q t).snd t = sideGerm c i b t
  exact (transition_germ c (Z.indexAt t) i t (Z.mem_baseSet_at t) hti (q t).snd).symm.trans
    (congrArg (fun a => sideGerm c i a t) htr)

end NormalCover
end

section
open Set Filter Topology
variable {E Y ι : Type*} [TopologicalSpace E]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_locally_flat_disk_compression_neighborhood.finite_germ_agreement, obligation o188, Submission/Obl/hs_locally_flat_disk_compression_neighborhood/GermGluing.lean:11-39, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_locally_flat_disk_compression_neighborhood | open Set Filter Topology | variable {E Y ι : Type*} [TopologicalSpace E]
/-- On a finite closed refinement, compatible germs have compatible actual
representatives after deleting a closed set disjoint from the prescribed set. -/
theorem finite_germ_agreement (A : Set E) (T : Finset ι) (U V : ι → Set E)
    (hVU : ∀ i ∈ T, closure (V i) ⊆ U i) (f : ι → E → Y)
    (hagree : ∀ x ∈ A, ∀ i ∈ T, ∀ j ∈ T, x ∈ U i → x ∈ U j →
      f i =ᶠ[𝓝 x] f j) :
    ∃ W : Set E, IsOpen W ∧ A ⊆ W ∧
      ∀ i ∈ T, ∀ j ∈ T, ∀ x ∈ W, x ∈ V i → x ∈ V j → f i x = f j x := by
  let bad : ι → ι → Set E := fun i j =>
    closure (V i) ∩ closure (V j) ∩ {x | f i x ≠ f j x}
  have hbad (i : ι) (hi : i ∈ T) (j : ι) (hj : j ∈ T) : A ⊆ (closure (bad i j))ᶜ := by
    intro x hx hbadx
    have hxi : x ∈ closure (V i) :=
      closure_minimal (show bad i j ⊆ closure (V i) from fun _ hy => hy.1.1) isClosed_closure hbadx
    have hxj : x ∈ closure (V j) :=
      closure_minimal (show bad i j ⊆ closure (V j) from fun _ hy => hy.1.2) isClosed_closure hbadx
    have heq := hagree x hx i hi j hj (hVU i hi hxi) (hVU j hj hxj)
    obtain ⟨y, hy, hby⟩ := mem_closure_iff_nhds.mp hbadx _ heq
    exact hby.2 hy
  let W : Set E := ⋂ i ∈ T, ⋂ j ∈ T, (closure (bad i j))ᶜ
  refine ⟨W, ?_, ?_, ?_⟩
  · exact isOpen_biInter_finset fun i _ => isOpen_biInter_finset fun j _ =>
      isClosed_closure.isOpen_compl
  · intro x hx
    exact mem_iInter₂.mpr fun i hi => mem_iInter₂.mpr fun j hj => hbad i hi j hj hx
  · intro i hi j hj x hx hxi hxj
    by_contra hn
    have hnot := mem_iInter₂.mp (mem_iInter₂.mp hx i hi) j hj
    exact hnot (subset_closure ⟨⟨subset_closure hxi, subset_closure hxj⟩, hn⟩)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_locally_flat_disk_compression_neighborhood.glue_open_side, obligation o188, Submission/Obl/hs_locally_flat_disk_compression_neighborhood/GermGluing.lean:41-68, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_locally_flat_disk_compression_neighborhood | open Set Filter Topology | variable {E Y ι : Type*} [TopologicalSpace E]
/-- A finite family of compatible open-side germs gives one open side near A. -/
theorem glue_open_side (S A : Set E) (T : Finset ι) (U V P : ι → Set E)
    (hV : ∀ i ∈ T, IsOpen (V i)) (hP : ∀ i ∈ T, IsOpen (P i))
    (hVU : ∀ i ∈ T, closure (V i) ⊆ U i)
    (hPS : ∀ i ∈ T, Disjoint (P i) S)
    (hcover : A ⊆ ⋃ i ∈ T, V i)
    (hagree : ∀ x ∈ A, ∀ i ∈ T, ∀ j ∈ T, x ∈ U i → x ∈ U j →
      (fun y => y ∈ P i) =ᶠ[𝓝 x] (fun y => y ∈ P j)) :
    ∃ (Q W : Set E), IsOpen Q ∧ IsOpen W ∧ A ⊆ W ∧ Disjoint Q S ∧
      (∀ i ∈ T, ∀ x ∈ W ∩ V i, x ∈ Q ↔ x ∈ P i) ∧ W ⊆ ⋃ i ∈ T, V i := by
  obtain ⟨W₀, hW₀, hAW₀, heq⟩ := finite_germ_agreement A T U V hVU
    (fun i x => x ∈ P i) hagree
  let W := W₀ ∩ ⋃ i ∈ T, V i
  let Q := W₀ ∩ ⋃ i ∈ T, V i ∩ P i
  refine ⟨Q, W, ?_, hW₀.inter (isOpen_biUnion hV), ?_, ?_, ?_, inter_subset_right⟩
  · exact hW₀.inter (isOpen_biUnion fun i hi => (hV i hi).inter (hP i hi))
  · exact fun x hx => ⟨hAW₀ hx, hcover hx⟩
  · apply Set.disjoint_left.mpr
    rintro x ⟨_, hx⟩ hxS
    obtain ⟨i, hi, _, hxi⟩ := mem_iUnion₂.mp hx
    exact Set.disjoint_left.mp (hPS i hi) hxi hxS
  · intro i hi x hx
    constructor
    · rintro ⟨_, hxQ⟩
      obtain ⟨j, hj, hxj, hxP⟩ := mem_iUnion₂.mp hxQ
      exact (Iff.of_eq (heq i hi j hj x hx.1.1 hx.2 hxj)).mpr hxP
    · intro hxP
      exact ⟨hx.1.1, mem_iUnion₂.mpr ⟨i, hi, hx.2, hxP⟩⟩

end

section
open Set Filter Topology
variable {E ι : Type*} [TopologicalSpace E] [RegularSpace E] {S : Set E}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_locally_flat_disk_compression_neighborhood.coherent_ambient_sides, obligation o188, Submission/Obl/hs_locally_flat_disk_compression_neighborhood/CoherentSides.lean:14-73, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_locally_flat_disk_compression_neighborhood | open Set Filter Topology | variable {E ι : Type*} [TopologicalSpace E] [RegularSpace E] {S : Set E}
/-- The normal double cover can be represented by an actual open side near
any compact subset of a simply connected locally flat surface. -/
theorem coherent_ambient_sides [SimplyConnectedSpace S] [LocallyPathConnectedSpace S]
    (c : ι → FlatChart S) (hcover : ∀ s : S, ∃ i, s ∈ (c i).base)
    (s₀ : S) (A : Set S) (hA : IsCompact A) :
    ∃ Q : Set E, IsOpen Q ∧ Disjoint Q S ∧
      ∀ s ∈ A, ∃ (i : ι) (b : Bool) (W : Set E),
        IsOpen W ∧ s.val ∈ W ∧ W ⊆ range (c i).map ∧
        ∀ x ∈ W, x ∈ Q ↔ x ∈ (c i).side b := by
  classical
  obtain ⟨σ, hσ⟩ := NormalCover.exists_locally_represented_choice c hcover s₀
  have hlocal (a : A) : ∃ (i : ι) (b : Bool) (U V : Set E),
      IsOpen V ∧ a.val.val ∈ V ∧ closure V ⊆ U ∧ U ⊆ range (c i).map ∧
      ∀ s : S, s.val ∈ U → (σ s).val = NormalCover.sideGerm c i b s := by
    obtain ⟨i, b, hai, hgerm⟩ := hσ a.val
    obtain ⟨N, hNsub, hNo, haN⟩ := mem_nhds_iff.mp hgerm
    obtain ⟨O, hOo, hON⟩ := isOpen_induced_iff.mp hNo
    let U := O ∩ range (c i).map
    have hU : IsOpen U := hOo.inter (c i).embedding.isOpen_range
    have haU : a.val.val ∈ U := by
      refine ⟨?_, hai⟩
      change a.val ∈ Subtype.val ⁻¹' O
      rw [hON]
      exact haN
    obtain ⟨K, hKa, hKclosed, hKU⟩ := exists_mem_nhds_isClosed_subset (hU.mem_nhds haU)
    refine ⟨i, b, U, interior K, isOpen_interior, mem_interior_iff_mem_nhds.mpr hKa,
      (closure_minimal interior_subset hKclosed).trans hKU, inter_subset_right, ?_⟩
    intro s hs
    apply hNsub
    rw [← hON]
    exact hs.1
  choose i b U V hVo haV hVU hUr hsig using hlocal
  let A₀ : Set E := Subtype.val '' A
  have hA₀ : IsCompact A₀ := hA.image continuous_subtype_val
  have hcoverV : A₀ ⊆ ⋃ a : A, V a := by
    rintro _ ⟨s, hs, rfl⟩
    exact mem_iUnion.mpr ⟨⟨s, hs⟩, haV ⟨s, hs⟩⟩
  obtain ⟨T, hT⟩ := hA₀.elim_finite_subcover V hVo hcoverV
  let P : A → Set E := fun a => (c (i a)).side (b a)
  have hP (a : A) : IsOpen (P a) :=
    (c (i a)).embedding.isOpenMap _ (FlatChart.half_open (b a))
  have hPS (a : A) : Disjoint (P a) S := by
    apply Set.disjoint_left.mpr
    intro x hx hxS
    exact ((c (i a)).side_subset (b a) hx).2 hxS
  have hagree : ∀ x ∈ A₀, ∀ a ∈ T, ∀ d ∈ T, x ∈ U a → x ∈ U d →
      (fun y => y ∈ P a) =ᶠ[𝓝 x] (fun y => y ∈ P d) := by
    rintro _ ⟨s, hs, rfl⟩ a ha d hd hsa hsd
    exact Germ.coe_eq.mp ((hsig a s hsa).symm.trans (hsig d s hsd))
  obtain ⟨Q, W, hQo, hWo, hAW, hQS, hagreeQ, hWV⟩ :=
    glue_open_side S A₀ T U V P (fun a _ => hVo a) (fun a _ => hP a)
      (fun a _ => hVU a) (fun a _ => hPS a) hT hagree
  refine ⟨Q, hQo, hQS, ?_⟩
  intro s hs
  have hsA₀ : s.val ∈ A₀ := mem_image_of_mem Subtype.val hs
  obtain ⟨a, haT, hsa⟩ := mem_iUnion₂.mp (hT hsA₀)
  refine ⟨i a, b a, W ∩ V a, hWo.inter (hVo a), ⟨hAW hsA₀, hsa⟩, ?_, ?_⟩
  · intro x hx
    exact hUr a (hVU a (subset_closure hx.2))
  · exact hagreeQ a haT

end

end Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.Filling.NormalSides
