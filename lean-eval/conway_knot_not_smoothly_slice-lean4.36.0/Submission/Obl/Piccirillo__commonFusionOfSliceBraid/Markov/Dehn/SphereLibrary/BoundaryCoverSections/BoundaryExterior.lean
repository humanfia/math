-- Adapted from this LOT tree, o022/x0272 at 891cb6e, Submission/Lib/BoundaryCoverSections/BoundaryExterior.lean.
-- Adapted from: here:o022
module
public import Mathlib
import all LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology1
import all Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.BoundaryCoverSections.ExcisionBasic

noncomputable section
namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.BoundaryCoverSections.BoundaryHomology

section
namespace SideRegions
open Set Topology Metric

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.SideChart, obligation o191, Submission/Obl/hs_compression_surgery_open_region/NormalChart.lean:7-12, lib 73afa41051ce.
/-- A local product chart that identifies a closed side and its boundary. -/
structure SideChart {E : Type*} [TopologicalSpace E] (S K : Set E) where
  map : C(ℂ × ℝ, E)
  isOpenEmbedding_map : IsOpenEmbedding map
  surface_iff : ∀ q, map q ∈ S ↔ q.2 = 0
  side_iff : ∀ q, map q ∈ K ↔ 0 ≤ q.2

end SideRegions
end

section
namespace SideRegions
open Set Topology Metric
namespace SideChart
variable {E : Type*} [TopologicalSpace E] {S K : Set E}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.SideChart.core, obligation o191, Submission/Obl/hs_compression_surgery_open_region/NormalChart.lean:18-19, lib 73afa41051ce.
def core (c : SideChart S K) : C(ℂ, S) :=
  ⟨fun z => ⟨c.map (z, 0), (c.surface_iff _).2 rfl⟩, by fun_prop⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.SideChart.core_injective, obligation o191, Submission/Obl/hs_compression_surgery_open_region/NormalChart.lean:21-23, lib 73afa41051ce.
theorem core_injective (c : SideChart S K) : Function.Injective c.core := by
  intro z w h
  exact congrArg Prod.fst (c.isOpenEmbedding_map.injective (congrArg Subtype.val h))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.SideChart.core_image, obligation o191, Submission/Obl/hs_compression_surgery_open_region/NormalChart.lean:25-34, lib 73afa41051ce.
theorem core_image (c : SideChart S K) (U : Set ℂ) :
    c.core '' U = Subtype.val ⁻¹' (c.map '' (U ×ˢ (univ : Set ℝ))) := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨(z, 0), ⟨hz, mem_univ _⟩, rfl⟩
  · rintro ⟨⟨z, t⟩, ⟨hz, -⟩, h⟩
    have ht : t = 0 := (c.surface_iff _).1 (h ▸ x.property)
    subst t
    exact ⟨z, hz, Subtype.ext h⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.SideChart.core_openEmbedding, obligation o191, Submission/Obl/hs_compression_surgery_open_region/NormalChart.lean:36-42, lib 73afa41051ce.
theorem core_openEmbedding (c : SideChart S K) : IsOpenEmbedding c.core := by
  rw [isOpenEmbedding_iff_continuous_injective_isOpenMap]
  refine ⟨c.core.continuous, c.core_injective, ?_⟩
  intro U hU
  rw [c.core_image]
  exact (c.isOpenEmbedding_map.isOpenMap _ (hU.prod isOpen_univ)).preimage
    continuous_subtype_val

end SideChart
end SideRegions
end

section
namespace SideRegions
open Set Topology Metric

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.LocallyCollared, obligation o191, Submission/Obl/hs_compression_surgery_open_region/NormalChart.lean:54-56, lib 73afa41051ce.
/-- A fixed closed side has a product chart at every boundary point. -/
def LocallyCollared {E : Type*} [TopologicalSpace E] (S K : Set E) : Prop :=
  ∀ x : S, ∃ c : SideChart S K, c.map (0, 0) = x

end SideRegions
end

section
namespace GridRelativeFinitePosition
open Set

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_grid_relative_finite_position.scalarSlide, obligation o209, Submission/Obl/hs_grid_relative_finite_position/IntervalSlide.lean:9-10, lib 73afa41051ce.
/-- A piecewise affine slide fixing both ends of the interval. -/
def scalarSlide (b s : ℝ) : ℝ := s + b * (1 - |s|)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_grid_relative_finite_position.scalarSlide_strictMono, obligation o209, Submission/Obl/hs_grid_relative_finite_position/IntervalSlide.lean:12-20, lib 73afa41051ce.
theorem scalarSlide_strictMono {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    StrictMono (scalarSlide b) := by
  intro s t hst
  have h := abs_sub_abs_le_abs_sub t s
  rw [abs_of_pos (sub_pos.mpr hst)] at h
  have hm := mul_le_mul_of_nonneg_left h hb0
  have hp := mul_pos (sub_pos.mpr hb1) (sub_pos.mpr hst)
  dsimp [scalarSlide]
  nlinarith

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_grid_relative_finite_position.scalarSlide_neg_one, obligation o209, Submission/Obl/hs_grid_relative_finite_position/IntervalSlide.lean:22-23, lib 73afa41051ce.
@[local simp] theorem scalarSlide_neg_one (b : ℝ) : scalarSlide b (-1) = -1 := by
  simp [scalarSlide]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_grid_relative_finite_position.scalarSlide_one, obligation o209, Submission/Obl/hs_grid_relative_finite_position/IntervalSlide.lean:25-26, lib 73afa41051ce.
@[local simp] theorem scalarSlide_one (b : ℝ) : scalarSlide b 1 = 1 := by
  simp [scalarSlide]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_grid_relative_finite_position.scalarSlide_surjOn, obligation o209, Submission/Obl/hs_grid_relative_finite_position/IntervalSlide.lean:38-43, lib 73afa41051ce.
theorem scalarSlide_surjOn (b : ℝ) :
    SurjOn (scalarSlide b) (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1) := by
  have hc : Continuous (scalarSlide b) := by unfold scalarSlide; fun_prop
  have h := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hc.continuousOn
  intro y hy
  exact h (by simpa only [scalarSlide_neg_one, scalarSlide_one] using hy)

end GridRelativeFinitePosition
end


section
namespace LinkingCoordinates
open Set Topology unitInterval
open scoped ContinuousMap

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_linking_coordinates.exists_collar_contraction, obligation o084, Submission/Obl/hs_surface_linking_coordinates/CollaredCover.lean:25-58, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this proof tree: o006/x0109, commit fa1a0cea9628,
--     Submission/Obl/hs_surface_outer_data/CollaredCover.lean.
/-- A bicollar contracts to its zero section, fixing that section pointwise. -/
theorem exists_collar_contraction {X : Type*} [TopologicalSpace X]
    (F : Set X) [Nonempty F] (e : C(F × ℝ, X)) (he : IsOpenEmbedding e)
    (he0 : ∀ x : F, e (x, 0) = (x : X)) :
    ∃ K : I × X → X,
      ContinuousOn K (univ ×ˢ range e) ∧
      (∀ x ∈ range e, K (0, x) = x) ∧
      (∀ x ∈ range e, K (1, x) ∈ F) ∧
      (∀ t x, x ∈ range e → K (t, x) ∈ range e) ∧
      (∀ t x, x ∈ F → K (t, x) = x) := by
  let E := he.toOpenPartialHomeomorph e
  let K : I × X → X := fun tx => e ((E.symm tx.2).1, (1 - (tx.1 : ℝ)) * (E.symm tx.2).2)
  have hEc : ContinuousOn E.symm (range e) := by
    simpa only [E, IsOpenEmbedding.toOpenPartialHomeomorph_target] using E.continuousOn_symm
  have hE0 (x : F) : E.symm (x : X) = (x, 0) := by
    rw [← he0 x]
    exact he.toOpenPartialHomeomorph_left_inv e
  refine ⟨K, ?_, ?_, ?_, ?_, ?_⟩
  · have hc : ContinuousOn (fun tx : I × X => E.symm tx.2) (univ ×ˢ range e) :=
      hEc.comp continuous_snd.continuousOn (fun _ hx => hx.2)
    exact e.continuous.comp_continuousOn
      (hc.fst.prodMk (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).continuousOn).mul hc.snd))
  · intro x hx
    dsimp [K]
    simpa using he.toOpenPartialHomeomorph_right_inv e hx
  · intro x hx
    dsimp [K]
    simpa only [sub_self, zero_mul, he0] using (E.symm x).1.2
  · intro t x hx
    exact mem_range_self _
  · intro t x hx
    dsimp [K]
    rw [hE0 ⟨x, hx⟩]
    simpa using he0 ⟨x, hx⟩

end LinkingCoordinates
end

section
namespace LinkingCoordinates
open Set Topology unitInterval
open scoped ContinuousMap

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_linking_coordinates.exists_side_retraction, obligation o084, Submission/Obl/hs_surface_linking_coordinates/CollaredPasting.lean:23-84, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this proof tree: o006/x0109, commit fa1a0cea9628,
--     Submission/Obl/hs_surface_outer_data/CollaredPasting.lean.
/-- Paste a contraction near the boundary to the identity on a closed set. -/
theorem exists_side_retraction {X : Type*} [TopologicalSpace X]
    (A G N : Set X) (_hA : IsClosed A) (hG : IsOpen G) (hGA : G ⊆ A)
    (hAU : A ⊆ G ∪ N) (K : I × X → X)
    (hK : ContinuousOn K (univ ×ˢ N))
    (hK0 : ∀ x ∈ N, K (0, x) = x)
    (hK1 : ∀ x ∈ N, K (1, x) ∈ A)
    (hKN : ∀ t x, x ∈ N → K (t, x) ∈ N)
    (hKfix : ∀ t x, x ∈ frontier A → K (t, x) = x) :
    ∃ r : C(↥(G ∪ N), A),
      r.comp (ContinuousMap.inclusion hAU) = ContinuousMap.id A ∧
      ((ContinuousMap.inclusion hAU).comp r).Homotopic (ContinuousMap.id ↥(G ∪ N)) := by
  classical
  let U := G ∪ N
  let v : I × U → X := fun tx => tx.2
  have hv : Continuous v := continuous_subtype_val.comp continuous_snd
  let L : I × U → X := fun tx => if v tx ∈ A then v tx else K (tx.1, v tx)
  have hLN (tx : I × U) (hx : v tx ∉ A) : v tx ∈ N := by
    rcases tx.2.2 with hxG | hxN
    · exact (hx (hGA hxG)).elim
    · exact hxN
  have hLc : Continuous L := by
    apply continuous_if
    · intro tx htx
      have hx : v tx ∈ frontier A := hv.frontier_preimage_subset A htx
      exact (hKfix tx.1 (v tx) hx).symm
    · exact hv.continuousOn
    · apply hK.comp (continuous_fst.prodMk hv).continuousOn
      intro tx htx
      refine ⟨mem_univ _, ?_⟩
      have hx : v tx ∈ closure Aᶜ := hv.closure_preimage_subset Aᶜ htx
      rw [closure_compl] at hx
      rcases tx.2.2 with hxG | hxN
      · exact (hx ((hG.subset_interior_iff.mpr hGA) hxG)).elim
      · exact hxN
  have hLU (tx : I × U) : L tx ∈ U := by
    dsimp [L]
    split_ifs with hx
    · exact tx.2.2
    · exact Or.inr (hKN tx.1 (v tx) (hLN tx hx))
  have hL0 (x : U) : L (0, x) = (x : X) := by
    dsimp [L, v]
    split_ifs with hx
    · rfl
    · exact hK0 x (hLN (0, x) hx)
  have hL1 (x : U) : L (1, x) ∈ A := by
    dsimp [L]
    split_ifs with hx
    · exact hx
    · exact hK1 x (hLN (1, x) hx)
  let r : C(U, A) :=
    ⟨fun x => ⟨L (1, x), hL1 x⟩,
      (hLc.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  refine ⟨r, ?_, ?_⟩
  · ext x
    change (if (x : X) ∈ A then (x : X) else K (1, (x : X))) = x
    exact ite_eq_left x.2
  · apply ContinuousMap.Homotopic.symm
    refine ⟨{ toFun := fun tx => ⟨L tx, hLU tx⟩
              continuous_toFun := hLc.subtype_mk _
              map_zero_left := fun x => Subtype.ext (hL0 x)
              map_one_left := fun _ => rfl }⟩

end LinkingCoordinates
end

section
open Set Metric Topology Function
open scoped ContinuousMap
namespace PeriodicPlanarInvariantDisk
open Mathoverflow1973.SingularMayerVietoris
open Mathoverflow1973.PeriodTorusHigherHomology
open Newman.Cyclic.Relative

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_periodic_planar_invariant_disk.exists_retraction_of_clopen_inclusion, obligation o076, Submission/Obl/hs_periodic_planar_invariant_disk/Homology.lean:21-39, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     public import LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology1
/-- A nonempty subspace that is clopen in a larger subspace is a retract. -/
theorem exists_retraction_of_clopen_inclusion {X : Type} [TopologicalSpace X]
    {U V : Set X} (hUV : U ⊆ V)
    (hU : IsClopen (Subtype.val ⁻¹' U : Set V)) (z : U) :
    ∃ r : C(V, U), ∀ u : U, r ⟨u.val, hUV u.property⟩ = u := by
  classical
  let f : V → X := (Subtype.val ⁻¹' U : Set V).piecewise Subtype.val (fun _ => z.val)
  have hf : Continuous f := continuous_subtype_val.piecewise
    (by simp [hU.frontier_eq]) continuous_const
  have hfU : ∀ v, f v ∈ U := by
    intro v
    simp only [f, piecewise]
    split_ifs with h
    · exact h
    · exact z.property
  refine ⟨⟨fun v => ⟨f v, hfU v⟩, hf.subtype_mk _⟩, ?_⟩
  intro u
  apply Subtype.ext
  exact ite_eq_left u.property

end PeriodicPlanarInvariantDisk
end

section
namespace SurfaceGraphIsotopyExtension
variable {X : Type*} [TopologicalSpace X] {P : Set X}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_graph_isotopy_extension.extendClosedFamily, obligation o071, Submission/Obl/hs_surface_graph_isotopy_extension/LocalExtension.lean:17-20, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from session x0097, o039 commit 4404d98, Submission/Obl/hs_surface_cell_straightening/LocalExtension.lean.
/-- Extend a family on a subset by the identity on its complement. -/
noncomputable def extendClosedFamily (F : unitInterval × P → P) : unitInterval × X → X := by
  classical
  exact fun p => if h : p.2 ∈ P then (F (p.1, ⟨p.2, h⟩)).1 else p.2

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_graph_isotopy_extension.extendClosedFamily_of_mem, obligation o071, Submission/Obl/hs_surface_graph_isotopy_extension/LocalExtension.lean:23-25, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from session x0097, o039 commit 4404d98, Submission/Obl/hs_surface_cell_straightening/LocalExtension.lean.
omit [TopologicalSpace X] in
@[local simp] theorem extendClosedFamily_of_mem (F : unitInterval × P → P)
    (t : unitInterval) (x : P) : extendClosedFamily F (t, x.1) = (F (t, x)).1 := by
  simp [extendClosedFamily, x.2]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_graph_isotopy_extension.extendClosedFamily_of_not_mem, obligation o071, Submission/Obl/hs_surface_graph_isotopy_extension/LocalExtension.lean:28-30, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from session x0097, o039 commit 4404d98, Submission/Obl/hs_surface_cell_straightening/LocalExtension.lean.
omit [TopologicalSpace X] in
@[local simp] theorem extendClosedFamily_of_not_mem (F : unitInterval × P → P)
    (t : unitInterval) {x : X} (hx : x ∉ P) : extendClosedFamily F (t, x) = x := by
  simp [extendClosedFamily, hx]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_graph_isotopy_extension.continuous_extendClosedFamily, obligation o071, Submission/Obl/hs_surface_graph_isotopy_extension/LocalExtension.lean:32-63, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from session x0097, o039 commit 4404d98, Submission/Obl/hs_surface_cell_straightening/LocalExtension.lean.
/-- Joint continuity, including along the frontier of the supporting subset. -/
theorem continuous_extendClosedFamily (hP : IsClosed P)
    (F : C(unitInterval × P, P))
    (hfix : ∀ (t : unitInterval) (x : P), x.1 ∈ frontier P → F (t, x) = x) :
    Continuous (extendClosedFamily F) := by
  classical
  let Q : Set (unitInterval × X) := Prod.snd ⁻¹' P
  have hQ : IsClosed Q := hP.preimage continuous_snd
  have hlocal : ContinuousOn (extendClosedFamily F) Q := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : Q.domRestrict (extendClosedFamily F) =
        fun p : Q => (F (p.1.1, ⟨p.1.2, p.2⟩)).1 := by
      funext p
      exact extendClosedFamily_of_mem F p.1.1 ⟨p.1.2, p.2⟩
    rw [heq]
    exact continuous_subtype_val.comp (F.continuous.comp
      ((continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _)))
  have heq : Set.piecewise Q (extendClosedFamily F) Prod.snd = extendClosedFamily F := by
    funext p
    by_cases h : p.2 ∈ P
    · simp [Set.piecewise, Q, h]
    · simp [Set.piecewise, Q, h, extendClosedFamily]
  rw [← heq]
  apply continuous_piecewise
  · intro p hp
    have hpF : p.2 ∈ frontier P := continuous_snd.frontier_preimage_subset P hp
    have hpP : p.2 ∈ P := hP.frontier_subset hpF
    rw [show extendClosedFamily F p = (F (p.1, ⟨p.2, hpP⟩)).1 from
      extendClosedFamily_of_mem F p.1 ⟨p.2, hpP⟩, hfix p.1 _ hpF]
  · simpa only [hQ.closure_eq] using hlocal
  · exact continuous_snd.continuousOn

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_graph_isotopy_extension.extendClosedFamily_bijective, obligation o071, Submission/Obl/hs_surface_graph_isotopy_extension/LocalExtension.lean:66-89, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from session x0097, o039 commit 4404d98, Submission/Obl/hs_surface_cell_straightening/LocalExtension.lean.
omit [TopologicalSpace X] in
/-- Bijective slices extend to bijective ambient slices. -/
theorem extendClosedFamily_bijective (F : unitInterval × P → P)
    (hF : ∀ t, Function.Bijective (fun x : P => F (t, x))) (t : unitInterval) :
    Function.Bijective (fun x : X => extendClosedFamily F (t, x)) := by
  classical
  constructor
  · intro x y hxy
    by_cases hx : x ∈ P <;> by_cases hy : y ∈ P
    · have hsub : F (t, ⟨x, hx⟩) = F (t, ⟨y, hy⟩) := by
        apply Subtype.ext
        simpa only [extendClosedFamily, dite_eq_left hx, dite_eq_left hy] using hxy
      exact congrArg Subtype.val ((hF t).1 hsub)
    · have heq : (F (t, ⟨x, hx⟩)).1 = y := by
        simpa only [extendClosedFamily, dite_eq_left hx, dite_eq_right hy] using hxy
      exact False.elim (hy (heq ▸ (F (t, ⟨x, hx⟩)).2))
    · have heq : x = (F (t, ⟨y, hy⟩)).1 := by
        simpa only [extendClosedFamily, dite_eq_right hx, dite_eq_left hy] using hxy
      exact False.elim (hx (heq ▸ (F (t, ⟨y, hy⟩)).2))
    · simpa only [extendClosedFamily, dite_eq_right hx, dite_eq_right hy] using hxy
  · intro y
    by_cases hy : y ∈ P
    · obtain ⟨x, hx⟩ := (hF t).2 ⟨y, hy⟩
      exact ⟨x.1, (extendClosedFamily_of_mem F t x).trans (congrArg Subtype.val hx)⟩
    · exact ⟨y, extendClosedFamily_of_not_mem F t hy⟩

end SurfaceGraphIsotopyExtension
end

section
namespace SideRegions
open Set Topology Metric
variable {E : Type*} [TopologicalSpace E]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.attachedSet, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Attached.lean:9-11, lib 73afa41051ce.
/-- The closed region with an artificial exterior collar, realized in a product. -/
def attachedSet (S K : Set E) : Set (E × ℝ) :=
  (K ×ˢ ({0} : Set ℝ)) ∪ (S ×ˢ Ici 0)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.Attached, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Attached.lean:13-13, lib 73afa41051ce.
abbrev Attached (S K : Set E) := ↥(attachedSet S K)

end SideRegions
end

section
namespace SideRegions
open Set Topology Metric
variable {E : Type*} [TopologicalSpace E]
namespace SideChart
variable {S K : Set E}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.SideChart.attachFun, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Attached.lean:19-20, lib 73afa41051ce.
noncomputable def attachFun (c : SideChart S K) (q : ℂ × ℝ) : E × ℝ :=
  if 0 ≤ q.2 then (c.map q, 0) else (c.map (q.1, 0), -q.2)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.SideChart.attachFun_nonneg, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Attached.lean:22-23, lib 73afa41051ce.
theorem attachFun_nonneg (c : SideChart S K) (q : ℂ × ℝ) (hq : 0 ≤ q.2) :
    c.attachFun q = (c.map q, 0) := if_pos hq

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.SideChart.attachFun_nonpos, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Attached.lean:25-32, lib 73afa41051ce.
theorem attachFun_nonpos (c : SideChart S K) (q : ℂ × ℝ) (hq : q.2 ≤ 0) :
    c.attachFun q = (c.map (q.1, 0), -q.2) := by
  rcases q with ⟨z, t⟩
  rcases hq.lt_or_eq with h | h
  · exact if_neg (not_le.mpr h)
  · change t = 0 at h
    subst t
    simp [attachFun]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.SideChart.attachFun_mem, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Attached.lean:34-40, lib 73afa41051ce.
theorem attachFun_mem (c : SideChart S K) (q : ℂ × ℝ) :
    c.attachFun q ∈ attachedSet S K := by
  by_cases hq : 0 ≤ q.2
  · rw [c.attachFun_nonneg q hq]
    exact Or.inl ⟨(c.side_iff q).2 hq, rfl⟩
  · rw [c.attachFun_nonpos q (le_of_not_ge hq)]
    exact Or.inr ⟨(c.surface_iff _).2 rfl, neg_nonneg.mpr (le_of_not_ge hq)⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.SideChart.continuous_attachFun, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Attached.lean:42-51, lib 73afa41051ce.
theorem continuous_attachFun (c : SideChart S K) : Continuous c.attachFun := by
  apply continuous_if_le continuous_const continuous_snd
    (c.map.continuous.prodMk continuous_const).continuousOn
    ((c.map.continuous.comp (continuous_fst.prodMk continuous_const)).prodMk
      continuous_snd.neg).continuousOn
  intro q hq
  rcases q with ⟨z, t⟩
  dsimp at hq
  subst t
  simp

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.SideChart.attachedChart, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Attached.lean:53-54, lib 73afa41051ce.
noncomputable def attachedChart (c : SideChart S K) : C(ℂ × ℝ, Attached S K) :=
  ⟨fun q => ⟨c.attachFun q, c.attachFun_mem q⟩, c.continuous_attachFun.subtype_mk _⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.SideChart.attachedChart_injective, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Attached.lean:56-72, lib 73afa41051ce.
theorem attachedChart_injective (c : SideChart S K) : Function.Injective c.attachedChart := by
  intro q r h
  have h' : c.attachFun q = c.attachFun r := congrArg Subtype.val h
  by_cases hq : 0 ≤ q.2 <;> by_cases hr : 0 ≤ r.2
  · rw [c.attachFun_nonneg q hq, c.attachFun_nonneg r hr] at h'
    exact c.isOpenEmbedding_map.injective (congrArg Prod.fst h')
  · rw [c.attachFun_nonneg q hq, c.attachFun_nonpos r (le_of_not_ge hr)] at h'
    have ht := congrArg Prod.snd h'
    exact (hr (by dsimp at ht; linarith)).elim
  · rw [c.attachFun_nonpos q (le_of_not_ge hq), c.attachFun_nonneg r hr] at h'
    have ht := congrArg Prod.snd h'
    exact (hq (by dsimp at ht; linarith)).elim
  · rw [c.attachFun_nonpos q (le_of_not_ge hq),
      c.attachFun_nonpos r (le_of_not_ge hr)] at h'
    have hz := congrArg Prod.fst (c.isOpenEmbedding_map.injective (congrArg Prod.fst h'))
    have ht : q.2 = r.2 := neg_injective (congrArg Prod.snd h')
    exact Prod.ext hz ht

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.SideChart.attachedChart_mem_interior, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Attached.lean:74-112, lib 73afa41051ce.
/-- The interior of a compact coordinate block is interior also in the attached space. -/
theorem attachedChart_mem_interior (c : SideChart S K) {R : ℝ} (hR : 0 < R)
    {q : ℂ × ℝ} (hq : q ∈ ball (0 : ℂ) R ×ˢ Ioo (-3 : ℝ) 3) :
    c.attachedChart q ∈ interior
      (c.attachedChart '' (closedBall (0 : ℂ) R ×ˢ Icc (-3 : ℝ) 3)) := by
  let V := c.map '' (ball (0 : ℂ) R ×ˢ Ioo (-3 : ℝ) 3)
  let U : Set (Attached S K) := Subtype.val ⁻¹' (V ×ˢ Iio (3 : ℝ))
  have hV : IsOpen V := c.isOpenEmbedding_map.isOpenMap _ (isOpen_ball.prod isOpen_Ioo)
  have hU : IsOpen U := (hV.prod isOpen_Iio).preimage continuous_subtype_val
  have hmem : c.attachedChart q ∈ U := by
    change c.attachFun q ∈ V ×ˢ Iio (3 : ℝ)
    by_cases ht : 0 ≤ q.2
    · rw [c.attachFun_nonneg q ht]
      exact ⟨mem_image_of_mem _ hq, by norm_num⟩
    · rw [c.attachFun_nonpos q (le_of_not_ge ht)]
      refine ⟨⟨(q.1, 0), ⟨hq.1, by norm_num⟩, rfl⟩, ?_⟩
      change -q.2 < 3
      linarith [hq.2.1]
  refine mem_interior.mpr ⟨U, ?_, hU, hmem⟩
  intro x hx
  obtain ⟨⟨z, t⟩, ⟨hz, ht⟩, hzt⟩ := hx.1
  have hheight : x.val.2 < 3 := hx.2
  rcases x.property with ⟨hxK, hx0⟩ | ⟨hxS, hxt⟩
  · have ht0 : 0 ≤ t := (c.side_iff _).1 (hzt ▸ hxK)
    refine ⟨(z, t), ⟨ball_subset_closedBall hz, ht.1.le, ht.2.le⟩, ?_⟩
    apply Subtype.ext
    change c.attachFun (z, t) = x.val
    rw [c.attachFun_nonneg _ ht0]
    exact Prod.ext hzt hx0.symm
  · have ht0 : t = 0 := (c.surface_iff _).1 (hzt ▸ hxS)
    subst t
    refine ⟨(z, -x.val.2), ⟨ball_subset_closedBall hz, ?_, ?_⟩, ?_⟩
    · linarith
    · have hnonneg : 0 ≤ x.val.2 := hxt
      linarith
    · apply Subtype.ext
      change c.attachFun (z, -x.val.2) = x.val
      rw [c.attachFun_nonpos _ (neg_nonpos.mpr hxt), neg_neg]
      exact Prod.ext hzt rfl

end SideChart
end SideRegions
end

section
namespace SupportedHomology
open Set Function Topology
open SideRegions

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.locallyCollared_other_side, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/Collars.lean:69-93, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from same-tree o306, sessions x0562 and x0653, commit 8b7b434.
/-- The other side has the same local collars with reversed time. -/
theorem locallyCollared_other_side {Y : Type*} [TopologicalSpace Y]
    {B V : Set Y} (h : LocallyCollared B V) : LocallyCollared B (Vᶜ ∪ B) := by
  intro x
  obtain ⟨c, hc⟩ := h x
  let T : (ℂ × ℝ) ≃ₜ (ℂ × ℝ) := (Homeomorph.refl ℂ).prodCongr (Homeomorph.neg ℝ)
  let d : SideChart B (Vᶜ ∪ B) :=
    { map := c.map.comp (T : C(ℂ × ℝ, ℂ × ℝ))
      isOpenEmbedding_map := c.isOpenEmbedding_map.comp T.isOpenEmbedding
      surface_iff := fun z => by
        change c.map (z.1, -z.2) ∈ B ↔ z.2 = 0
        rw [c.surface_iff]
        exact neg_eq_zero
      side_iff := fun z => by
        change (c.map (z.1, -z.2) ∈ Vᶜ ∨ c.map (z.1, -z.2) ∈ B) ↔ 0 ≤ z.2
        rw [mem_compl_iff, c.side_iff, c.surface_iff]
        dsimp only [Prod.snd]
        constructor
        · rintro (hz | hz) <;> linarith
        · intro hz
          by_cases he : z.2 = 0
          · right; simp [he]
          · left; intro hn; apply he; linarith }
  refine ⟨d, ?_⟩
  change c.map (0,-(0 : ℝ)) = _
  rw [neg_zero]
  exact hc

end SupportedHomology
end

section
namespace SideRegions
open Set Topology Metric
open GridRelativeFinitePosition (scalarSlide scalarSlide_strictMono scalarSlide_surjOn)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.slide3, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Slide.lean:9-9, lib 73afa41051ce.
noncomputable def slide3 (b u : ℝ) : ℝ := 3 * scalarSlide b (u / 3)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.slide3_eq, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Slide.lean:11-15, lib 73afa41051ce.
theorem slide3_eq (b u : ℝ) : slide3 b u = u + b * (3 - |u|) := by
  unfold slide3 scalarSlide
  rw [abs_div]
  norm_num
  ring

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.strictMono_slide3, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Slide.lean:17-20, lib 73afa41051ce.
theorem strictMono_slide3 {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) : StrictMono (slide3 b) := by
  intro u v huv
  exact mul_lt_mul_of_pos_left
    (scalarSlide_strictMono hb0 hb1 (div_lt_div_of_pos_right huv (by norm_num))) (by norm_num)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.slide3_lower, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Slide.lean:22-22, lib 73afa41051ce.
theorem slide3_lower (b : ℝ) : slide3 b (-3) = -3 := by simp [slide3_eq]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.slide3_upper, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Slide.lean:23-23, lib 73afa41051ce.
theorem slide3_upper (b : ℝ) : slide3 b 3 = 3 := by simp [slide3_eq]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.slide3_zero, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Slide.lean:24-24, lib 73afa41051ce.
theorem slide3_zero (u : ℝ) : slide3 0 u = u := by simp [slide3_eq]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.slide3_mem, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Slide.lean:26-30, lib 73afa41051ce.
theorem slide3_mem {b u : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) (hu : u ∈ Icc (-3 : ℝ) 3) :
    slide3 b u ∈ Icc (-3 : ℝ) 3 := by
  have h := (strictMono_slide3 hb0 hb1).monotone
  exact ⟨by simpa only [slide3_lower] using h hu.1,
    by simpa only [slide3_upper] using h hu.2⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.surjOn_slide3, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Slide.lean:32-40, lib 73afa41051ce.
theorem surjOn_slide3 (b : ℝ) : SurjOn (slide3 b) (Icc (-3 : ℝ) 3) (Icc (-3 : ℝ) 3) := by
  intro y hy
  obtain ⟨u, hu, heq⟩ := scalarSlide_surjOn b (show y / 3 ∈ Icc (-1 : ℝ) 1 by
    constructor <;> linarith [hy.1, hy.2])
  refine ⟨3 * u, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
  simp only [slide3]
  have hdiv : 3 * u / 3 = u := by ring
  rw [hdiv, heq]
  ring

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.peelCoefficient, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Slide.lean:42-42, lib 73afa41051ce.
noncomputable def peelCoefficient (a b : ℝ) : ℝ := a * b / (3 - a)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.peelCoefficient_bounds, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Slide.lean:44-49, lib 73afa41051ce.
theorem peelCoefficient_bounds {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) : 0 ≤ peelCoefficient a b ∧ peelCoefficient a b < 1 := by
  have hpos : 0 < 3 - a := by linarith [ha.2]
  refine ⟨div_nonneg (mul_nonneg ha.1 hb.1) hpos.le, (div_lt_one hpos).2 ?_⟩
  have hmul : a * b ≤ a := by nlinarith [mul_nonneg ha.1 (sub_nonneg.mpr hb.2)]
  linarith [ha.2]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.slide3_peel_boundary, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Slide.lean:51-56, lib 73afa41051ce.
theorem slide3_peel_boundary {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    slide3 (peelCoefficient a b) (-a) = -((1 - b) * a) := by
  rw [slide3_eq, abs_neg, abs_of_nonneg ha.1]
  unfold peelCoefficient
  rw [div_mul_cancel₀ _ (show 3 - a ≠ 0 by linarith [ha.2])]
  ring

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.block, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Slide.lean:58-58, lib 73afa41051ce.
def block : Set (ℂ × ℝ) := closedBall (0 : ℂ) 2 ×ˢ Icc (-3 : ℝ) 3

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.isCompact_block, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Slide.lean:60-60, lib 73afa41051ce.
theorem isCompact_block : IsCompact block := (isCompact_closedBall _ _).prod isCompact_Icc

end SideRegions
end

section
namespace SideRegions
open Set Topology Metric
open GridRelativeFinitePosition (scalarSlide scalarSlide_strictMono scalarSlide_surjOn)
variable {E : Type*} [TopologicalSpace E] {S K : Set E}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.exists_block_slide, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Slide.lean:64-94, lib 73afa41051ce.
theorem exists_block_slide (c : SideChart S K) (α β : C(S, ℝ))
    (hα : ∀ s, α s ∈ Icc (0 : ℝ) 1) (hβ : ∀ s, β s ∈ Icc (0 : ℝ) 1) :
    ∃ g : C(block, block), Function.Bijective g ∧
      ∀ q : block, (g q).val =
        (q.val.1, slide3 (peelCoefficient (α (c.core q.val.1)) (β (c.core q.val.1))) q.val.2) := by
  let f : block → block := fun q =>
    ⟨(q.val.1, slide3 (peelCoefficient (α (c.core q.val.1)) (β (c.core q.val.1))) q.val.2),
      q.property.1, slide3_mem (peelCoefficient_bounds (hα _) (hβ _)).1
        (peelCoefficient_bounds (hα _) (hβ _)).2 q.property.2⟩
  have hc : Continuous f := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk (continuous_fst.comp continuous_subtype_val)
    simp only [slide3_eq, peelCoefficient]
    have hden (q : block) : 3 - α (c.core q.val.1) ≠ 0 := by
      linarith [(hα (c.core q.val.1)).2]
    fun_prop (disch := exact hden _)
  refine ⟨⟨f, hc⟩, ⟨?_, ?_⟩, fun _ => rfl⟩
  · intro q r h
    have hz := congrArg (fun q : block => q.val.1) h
    change q.val.1 = r.val.1 at hz
    have ht := congrArg (fun q : block => q.val.2) h
    change slide3 (peelCoefficient (α (c.core q.val.1)) (β (c.core q.val.1))) q.val.2 =
      slide3 (peelCoefficient (α (c.core r.val.1)) (β (c.core r.val.1))) r.val.2 at ht
    rw [← hz] at ht
    exact Subtype.ext (Prod.ext hz
      ((strictMono_slide3 (peelCoefficient_bounds (hα _) (hβ _)).1
        (peelCoefficient_bounds (hα _) (hβ _)).2).injective ht))
  · intro q
    obtain ⟨t, ht, heq⟩ := surjOn_slide3
      (peelCoefficient (α (c.core q.val.1)) (β (c.core q.val.1))) q.property.2
    exact ⟨⟨(q.val.1, t), q.property.1, ht⟩, Subtype.ext (Prod.ext rfl heq)⟩

end SideRegions
end

section
namespace SupportedHomology
open Set Function Topology CategoryTheory

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.homology_subsingleton_of_retract_coeff, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/RelativeHomology.lean:31-50, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from same-tree o306, session x0653, commit f413b51,
--     RelativeHomology.lean, as announced in the 2026-10-15T08:08Z API post.
/-- Homology vanishing with arbitrary coefficients passes to a retract. -/
theorem homology_subsingleton_of_retract_coeff
    (A : ModuleCat.{0} ℤ) (n : ℕ) {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y]
    (i : C(X, Y)) (r : C(Y, X)) (hri : ∀ x, r (i x) = x)
    [Subsingleton ((TopCat.toSSet.obj (TopCat.of Y)).homology A n : ModuleCat.{0} ℤ)] :
    Subsingleton ((TopCat.toSSet.obj (TopCat.of X)).homology A n : ModuleCat.{0} ℤ) := by
  let F := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj A
  let : Subsingleton (F.obj (TopCat.of Y)) :=
    ‹Subsingleton ((TopCat.toSSet.obj (TopCat.of Y)).homology A n : ModuleCat.{0} ℤ)›
  have hcomp : TopCat.ofHom i ≫ TopCat.ofHom r = 𝟙 (TopCat.of X) := by
    ext x
    exact hri x
  have hleft : Function.LeftInverse (F.map (TopCat.ofHom r)).hom
      (F.map (TopCat.ofHom i)).hom := by
    intro a
    have he : F.map (TopCat.ofHom i) ≫ F.map (TopCat.ofHom r) = 𝟙 _ := by
      rw [← F.map_comp, hcomp, F.map_id]
    exact congrArg (fun k => k.hom a) he
  exact hleft.injective.subsingleton

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.homology_subsingleton_connectedComponent_coeff, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/RelativeHomology.lean:52-67, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from same-tree o306, session x0653, commit f413b51,
--     RelativeHomology.lean, as announced in the 2026-10-15T08:08Z API post.
/-- Homology vanishing passes to every component of a locally connected space. -/
theorem homology_subsingleton_connectedComponent_coeff
    (A : ModuleCat.{0} ℤ) (n : ℕ) {X : Type} [TopologicalSpace X]
    [LocallyConnectedSpace X]
    [Subsingleton ((TopCat.toSSet.obj (TopCat.of X)).homology A n : ModuleCat.{0} ℤ)]
    (x : X) : Subsingleton
      ((TopCat.toSSet.obj (TopCat.of (connectedComponent x))).homology A n : ModuleCat.{0} ℤ) := by
  obtain ⟨r, hr⟩ :=
    PeriodicPlanarInvariantDisk.exists_retraction_of_clopen_inclusion
      (subset_univ (connectedComponent x))
      (isClopen_connectedComponent.preimage continuous_subtype_val)
      ⟨x, mem_connectedComponent⟩
  let j : C(X, (univ : Set X)) :=
    ⟨fun y => ⟨y, mem_univ y⟩, continuous_id.subtype_mk _⟩
  exact homology_subsingleton_of_retract_coeff A n
    ⟨Subtype.val, continuous_subtype_val⟩ (r.comp j) hr

end SupportedHomology
end

section
namespace SurfaceGraphIsotopyExtension
open Set

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_graph_isotopy_extension.extend_compact_embedding_family, obligation o071, Submission/Obl/hs_surface_graph_isotopy_extension/CompactFamily.lean:9-48, lib 73afa41051ce.
/-- A bijective family on a compact embedded model extends by the identity if
it fixes every point mapping to the frontier. The ambient space need not be compact. -/
theorem extend_compact_embedding_family {Z X : Type*}
    [TopologicalSpace Z] [CompactSpace Z] [TopologicalSpace X] [T2Space X]
    (d : C(Z, X)) (hd : Function.Injective d)
    (F : C(unitInterval × Z, Z))
    (hF : ∀ t, Function.Bijective (fun z => F (t, z)))
    (hfix : ∀ t z, d z ∈ frontier (range d) → F (t, z) = z) :
    ∃ G : C(unitInterval × X, X),
      (∀ t, Function.Bijective (fun x => G (t, x))) ∧
      (∀ t z, G (t, d z) = d (F (t, z))) ∧
      (∀ t x, x ∉ range d → G (t, x) = x) ∧
      ∀ s, (∀ z, F (s, z) = z) → ∀ x, G (s, x) = x := by
  let e : Z ≃ₜ range d := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofInjective d hd) (d.continuous.subtype_mk (fun z => ⟨z, rfl⟩))
  let H : C(unitInterval × range d, range d) :=
    ⟨fun p => e (F (p.1, e.symm p.2)), e.continuous.comp
      (F.continuous.comp (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))⟩
  have hHbij : ∀ t, Function.Bijective (fun x => H (t, x)) :=
    fun t => e.bijective.comp ((hF t).comp e.symm.bijective)
  have hHfix : ∀ t (x : range d), x.1 ∈ frontier (range d) → H (t, x) = x := by
    intro t x hx
    have he : d (e.symm x) = x.1 := congrArg Subtype.val (e.apply_symm_apply x)
    change e (F (t, e.symm x)) = x
    rw [hfix t _ (he.symm ▸ hx), e.apply_symm_apply]
  let G : C(unitInterval × X, X) :=
    ⟨extendClosedFamily H,
      continuous_extendClosedFamily (isCompact_range d.continuous).isClosed H hHfix⟩
  have hagree (t : unitInterval) (z : Z) : G (t, d z) = d (F (t, z)) := by
    have h := extendClosedFamily_of_mem H t (e z)
    change G (t, d z) = d (F (t, e.symm (e z))) at h
    simpa only [e.symm_apply_apply] using h
  have hout (t : unitInterval) (x : X) (hx : x ∉ range d) : G (t, x) = x :=
    extendClosedFamily_of_not_mem H t hx
  refine ⟨G, extendClosedFamily_bijective H hHbij, hagree, hout, ?_⟩
  intro s hs x
  by_cases hx : x ∈ range d
  · obtain ⟨z, rfl⟩ := hx
    rw [hagree, hs]
  · exact hout s x hx

end SurfaceGraphIsotopyExtension
end

section
namespace SideRegions
open Set Topology Metric
variable {E : Type*} [TopologicalSpace E] {S K : Set E}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.widthSet, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Width.lean:9-10, lib 73afa41051ce.
def widthSet (α : C(S, ℝ)) : Set (Attached S K) :=
  {p | p.val.2 = 0 ∨ ∃ s : S, p.val.1 = s.val ∧ p.val.2 ≤ α s}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.external, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Width.lean:12-13, lib 73afa41051ce.
def external (s : S) (t : ℝ) (ht : 0 ≤ t) : Attached S K :=
  ⟨(s.val, t), Or.inr ⟨s.property, ht⟩⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.attached_height_nonneg, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Width.lean:19-22, lib 73afa41051ce.
theorem attached_height_nonneg (p : Attached S K) : 0 ≤ p.val.2 := by
  rcases p.property with ⟨-, h⟩ | ⟨-, h⟩
  · rw [mem_singleton_iff.mp h]
  · exact h

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.widthSet_zero, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Width.lean:24-31, lib 73afa41051ce.
theorem widthSet_zero (hSK : S ⊆ K) (p : Attached S K)
    (hp : p ∈ widthSet (ContinuousMap.const S (0 : ℝ))) : p.val.1 ∈ K ∧ p.val.2 = 0 := by
  have ht : p.val.2 = 0 := by
    rcases hp with h | ⟨s, -, h⟩
    · exact h
    · exact le_antisymm h (attached_height_nonneg p)
  refine ⟨?_, ht⟩
  exact p.property.elim (fun h => h.1) (fun h => hSK h.1)

end SideRegions
end

section
namespace SideRegions
open Set Topology Metric
variable {E : Type*} [TopologicalSpace E] {S K : Set E}
namespace SideChart

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.SideChart.attachedChart_nonpos, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Width.lean:35-38, lib 73afa41051ce.
theorem attachedChart_nonpos (c : SideChart S K) (z : ℂ) (u : ℝ) (hu : u ≤ 0) :
    c.attachedChart (z, u) = external (c.core z) (-u) (neg_nonneg.mpr hu) := by
  apply Subtype.ext
  exact c.attachFun_nonpos _ hu

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.SideChart.attachedChart_external_iff, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Width.lean:40-64, lib 73afa41051ce.
theorem attachedChart_external_iff (c : SideChart S K) (q : ℂ × ℝ)
    (s : S) (t : ℝ) (ht : 0 ≤ t) :
    c.attachedChart q = external s t ht ↔ c.core q.1 = s ∧ q.2 = -t := by
  constructor
  · intro h
    have hval := congrArg Subtype.val h
    change c.attachFun q = (s.val, t) at hval
    by_cases hq : 0 ≤ q.2
    · rw [c.attachFun_nonneg q hq] at hval
      have hf := congrArg Prod.fst hval
      change c.map q = s.val at hf
      have hqt : q.2 = 0 := (c.surface_iff q).1 (hf ▸ s.property)
      have ht0 : 0 = t := congrArg Prod.snd hval
      refine ⟨?_, by rw [hqt, ← ht0, neg_zero]⟩
      apply Subtype.ext
      change c.map (q.1, 0) = s.val
      simpa only [← hqt, Prod.mk.eta] using hf
    · rw [c.attachFun_nonpos q (le_of_not_ge hq)] at hval
      exact ⟨Subtype.ext (congrArg Prod.fst hval),
        by have := congrArg Prod.snd hval; dsimp at this; linarith⟩
  · rintro ⟨hz, hu⟩
    have hq : q = (q.1, -t) := Prod.ext rfl hu
    rw [hq, c.attachedChart_nonpos _ _ (neg_nonpos.mpr ht)]
    apply Subtype.ext
    simp only [external, neg_neg, hz]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.SideChart.attachedChart_mem_width_iff, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Width.lean:66-86, lib 73afa41051ce.
theorem attachedChart_mem_width_iff (c : SideChart S K) (α : C(S, ℝ))
    (hα : ∀ s, 0 ≤ α s) (q : ℂ × ℝ) :
    c.attachedChart q ∈ widthSet α ↔ -α (c.core q.1) ≤ q.2 := by
  by_cases hq : 0 ≤ q.2
  · have hm : c.attachedChart q ∈ widthSet α := by
      left
      change (c.attachFun q).2 = 0
      rw [c.attachFun_nonneg q hq]
    exact iff_of_true hm ((neg_nonpos.mpr (hα _)).trans hq)
  · have hqn : q.2 ≤ 0 := le_of_not_ge hq
    have hqt : q = (q.1, q.2) := rfl
    rw [hqt, c.attachedChart_nonpos _ _ hqn]
    change (-q.2 = 0 ∨ ∃ s : S, (c.core q.1).val = s.val ∧ -q.2 ≤ α s) ↔ _
    constructor
    · rintro (h | ⟨s, hs, ht⟩)
      · exact (hq (by linarith)).elim
      · have he : s = c.core q.1 := (Subtype.ext hs).symm
        rw [he] at ht
        linarith
    · intro h
      exact Or.inr ⟨c.core q.1, rfl, by linarith⟩

end SideChart
end SideRegions
end

section
namespace SideRegions
open Set Topology Metric
variable {E : Type*} [TopologicalSpace E] [T2Space E] {S K : Set E}
namespace SideChart

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.SideChart.blockMap, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Patch.lean:12-13, lib 73afa41051ce.
noncomputable def blockMap (c : SideChart S K) : C(block, Attached S K) :=
  c.attachedChart.comp ⟨Subtype.val, continuous_subtype_val⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.SideChart.range_blockMap, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Patch.lean:15-23, lib 73afa41051ce.
theorem range_blockMap (c : SideChart S K) :
    range c.blockMap = c.attachedChart '' block := by
  ext x
  simp only [mem_range, mem_image]
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨q.val, q.property, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨⟨q, hq⟩, rfl⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.SideChart.blockMap_frontier, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Patch.lean:25-38, lib 73afa41051ce.
theorem blockMap_frontier (c : SideChart S K) (q : block)
    (hq : c.blockMap q ∈ frontier (range c.blockMap)) :
    ‖q.val.1‖ = 2 ∨ q.val.2 = -3 ∨ q.val.2 = 3 := by
  have hz : ‖q.val.1‖ ≤ 2 := by simpa using q.property.1
  by_contra hn
  push_neg at hn
  have hi := c.attachedChart_mem_interior (by norm_num : (0 : ℝ) < 2)
    (q := q.val) (show q.val ∈ ball (0 : ℂ) 2 ×ˢ Ioo (-3 : ℝ) 3 from
      ⟨by simpa using lt_of_le_of_ne hz hn.1,
        lt_of_le_of_ne q.property.2.1 hn.2.1.symm,
        lt_of_le_of_ne q.property.2.2 hn.2.2⟩)
  change c.attachedChart q.val ∈ interior (c.attachedChart '' block) at hi
  rw [← c.range_blockMap] at hi
  exact hq.2 hi

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.SideChart.extend_block, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Patch.lean:40-52, lib 73afa41051ce.
/-- A compact coordinate change that fixes the edge of the block extends to the attached space. -/
theorem extend_block (c : SideChart S K) (g : C(block, block)) (hg : Function.Bijective g)
    (hfix : ∀ q : block, ‖q.val.1‖ = 2 ∨ q.val.2 = -3 ∨ q.val.2 = 3 → g q = q) :
    ∃ G : C(Attached S K, Attached S K), Function.Bijective G ∧
      (∀ q : block, G (c.blockMap q) = c.blockMap (g q)) ∧
      ∀ x, x ∉ range c.blockMap → G x = x := by
  letI : CompactSpace block := isCompact_iff_compactSpace.mp isCompact_block
  let F : C(unitInterval × block, block) := ⟨fun p => g p.2, by fun_prop⟩
  obtain ⟨H, hH, hagree, hout, -⟩ :=
    SurfaceGraphIsotopyExtension.extend_compact_embedding_family c.blockMap
      (c.attachedChart_injective.comp Subtype.val_injective) F (fun _ => hg)
      (fun _ q hq => hfix q (c.blockMap_frontier q hq))
  exact ⟨⟨fun x => H (0, x), by fun_prop⟩, hH 0, hagree 0, hout 0⟩

end SideChart
end SideRegions
end

section
namespace SideRegions
open Set Topology Metric
variable {E : Type*} [TopologicalSpace E] {S K : Set E}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.reduceWidth, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Peel.lean:9-10, lib 73afa41051ce.
noncomputable def reduceWidth (α β : C(S, ℝ)) : C(S, ℝ) :=
  ⟨fun s => (1 - β s) * α s, by fun_prop⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.reduceWidth_bounds, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Peel.lean:12-18, lib 73afa41051ce.
theorem reduceWidth_bounds (α β : C(S, ℝ))
    (hα : ∀ s, α s ∈ Icc (0 : ℝ) 1) (hβ : ∀ s, β s ∈ Icc (0 : ℝ) 1) (s : S) :
    reduceWidth α β s ∈ Icc (0 : ℝ) 1 := by
  change 0 ≤ (1 - β s) * α s ∧ (1 - β s) * α s ≤ 1
  constructor
  · exact mul_nonneg (sub_nonneg.mpr (hβ s).2) (hα s).1
  · nlinarith [mul_nonneg (hβ s).1 (hα s).1, (hα s).2]

end SideRegions
end

section
namespace SideRegions
open Set Topology Metric
variable {E : Type*} [TopologicalSpace E] {S K : Set E}
namespace SideChart
variable [T2Space E]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.SideChart.external_mem_block_of_beta_ne_zero, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Peel.lean:24-35, lib 73afa41051ce.
theorem external_mem_block_of_beta_ne_zero (c : SideChart S K) (β : C(S, ℝ))
    (hβ0 : ∀ s, s ∉ c.core '' ball (0 : ℂ) 2 → β s = 0)
    (s : S) (hs : β s ≠ 0) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    external (K := K) s t ht.1 ∈ range c.blockMap := by
  have hm : s ∈ c.core '' ball (0 : ℂ) 2 := by
    by_contra h
    exact hs (hβ0 s h)
  obtain ⟨z, hz, hzs⟩ := hm
  have hq : (z, -t) ∈ block :=
    ⟨ball_subset_closedBall hz, by constructor <;> linarith [ht.1, ht.2]⟩
  refine ⟨⟨(z, -t), hq⟩, ?_⟩
  exact (c.attachedChart_external_iff (z, -t) s t ht.1).2 ⟨hzs, rfl⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.SideChart.peel, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Peel.lean:37-106, lib 73afa41051ce.
/-- One local chart shortens the artificial collar by a continuous cutoff. -/
theorem peel (c : SideChart S K) (α β : C(S, ℝ))
    (hα : ∀ s, α s ∈ Icc (0 : ℝ) 1) (hβ : ∀ s, β s ∈ Icc (0 : ℝ) 1)
    (hβ0 : ∀ s, s ∉ c.core '' ball (0 : ℂ) 2 → β s = 0) :
    ∃ G : C(Attached S K, Attached S K), Function.Injective G ∧
      MapsTo G (widthSet α) (widthSet (reduceWidth α β)) ∧
      ∀ s : S, G (external s (α s) (hα s).1) =
        external s (reduceWidth α β s) (reduceWidth_bounds α β hα hβ s).1 := by
  obtain ⟨g, hg, hgeq⟩ := exists_block_slide c α β hα hβ
  have hfix : ∀ q : block, ‖q.val.1‖ = 2 ∨ q.val.2 = -3 ∨ q.val.2 = 3 → g q = q := by
    intro q hq
    apply Subtype.ext
    rw [hgeq]
    rcases hq with hz | ht | ht
    · have hz0 : β (c.core q.val.1) = 0 := by
        apply hβ0
        intro hm
        have hmem := c.core_injective.mem_set_image.mp hm
        have hlt : ‖q.val.1‖ < 2 := by simpa using hmem
        linarith
      simp only [hz0, peelCoefficient, mul_zero, zero_div, slide3_zero, Prod.mk.eta]
    · rw [ht, slide3_lower]
      exact Prod.ext rfl ht.symm
    · rw [ht, slide3_upper]
      exact Prod.ext rfl ht.symm
  obtain ⟨G, hG, hagree, hout⟩ := c.extend_block g hg hfix
  have hformula (q : ℂ × ℝ) (hq : q ∈ block) :
      G (c.attachedChart q) = c.attachedChart
        (q.1, slide3 (peelCoefficient (α (c.core q.1)) (β (c.core q.1))) q.2) := by
    exact (hagree ⟨q, hq⟩).trans (congrArg c.attachedChart (hgeq ⟨q, hq⟩))
  refine ⟨G, hG.injective, ?_, ?_⟩
  · intro p hp
    by_cases hpin : p ∈ range c.blockMap
    · obtain ⟨q, rfl⟩ := hpin
      change c.attachedChart q.val ∈ widthSet α at hp
      have hq := (c.attachedChart_mem_width_iff α (fun s => (hα s).1) q.val).1 hp
      change G (c.attachedChart q.val) ∈ _
      rw [hformula q.val q.property]
      apply (c.attachedChart_mem_width_iff (reduceWidth α β)
        (fun s => (reduceWidth_bounds α β hα hβ s).1) _).2
      have hbnd := peelCoefficient_bounds (hα (c.core q.val.1)) (hβ (c.core q.val.1))
      have hmono := (strictMono_slide3 hbnd.1 hbnd.2).monotone hq
      rw [slide3_peel_boundary (hα _)] at hmono
      exact hmono
    · rw [hout p hpin]
      rcases hp with ht | ⟨s, hs, ht⟩
      · exact Or.inl ht
      · have hbzero : β s = 0 := by
          by_contra h
          have h0 : 0 ≤ p.val.2 := attached_height_nonneg p
          have hext : p = external s p.val.2 h0 := Subtype.ext (Prod.ext hs rfl)
          rw [hext] at hpin
          exact hpin (c.external_mem_block_of_beta_ne_zero β hβ0 s h _ ⟨h0, ht.trans (hα s).2⟩)
        refine Or.inr ⟨s, hs, ?_⟩
        simpa only [reduceWidth, ContinuousMap.coe_mk, hbzero, sub_zero, one_mul] using ht
  · intro s
    by_cases hpin : external (K := K) s (α s) (hα s).1 ∈ range c.blockMap
    · obtain ⟨q, hq⟩ := hpin
      have hcoord := (c.attachedChart_external_iff q.val s (α s) (hα s).1).1 hq
      rw [← hq]
      change G (c.attachedChart q.val) = _
      rw [hformula q.val q.property, hcoord.1, hcoord.2, slide3_peel_boundary (hα s)]
      apply (c.attachedChart_external_iff _ s _ _).2
      exact ⟨hcoord.1, rfl⟩
    · have hbzero : β s = 0 := by
        by_contra h
        exact hpin (c.external_mem_block_of_beta_ne_zero β hβ0 s h _ (hα s))
      rw [hout _ hpin]
      apply Subtype.ext
      simp [external, reduceWidth, hbzero]

end SideChart
end SideRegions
end

section
namespace SideRegions
open Set Topology Metric
variable {E : Type*} [TopologicalSpace E] [T2Space E] {S K : Set E}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.SideChart.exists_cutoff, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Cutoff.lean:9-24, lib 73afa41051ce.
theorem SideChart.exists_cutoff [NormalSpace S] (c : SideChart S K) :
    ∃ β : C(S, ℝ), (∀ s, β s ∈ Icc (0 : ℝ) 1) ∧
      (∀ s, s ∉ c.core '' ball (0 : ℂ) 2 → β s = 0) ∧
      ∀ s, s ∈ c.core '' ball (0 : ℂ) 1 → β s = 1 := by
  let A : Set S := c.core '' closedBall (0 : ℂ) 1
  let U : Set S := c.core '' ball (0 : ℂ) 2
  have hA : IsClosed A := ((isCompact_closedBall _ _).image c.core.continuous).isClosed
  have hU : IsOpen U := c.core_openEmbedding.isOpenMap _ isOpen_ball
  have hAU : A ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, closedBall_subset_ball (by norm_num) hz, rfl⟩
  obtain ⟨β, hzero, hone, hb⟩ := exists_continuous_zero_one_of_isClosed
    hU.isClosed_compl hA (Set.disjoint_left.2 fun s hs hsa => hs (hAU hsa))
  refine ⟨β, hb, fun s hs => hzero hs, ?_⟩
  intro s hs
  exact hone ((image_mono ball_subset_closedBall) hs)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.absorb_attached_collar, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Cutoff.lean:26-78, lib 73afa41051ce.
/-- Finitely many local collar moves absorb a whole artificial collar. -/
theorem absorb_attached_collar (hS : IsCompact S) (hloc : LocallyCollared S K) :
    ∃ F : C(Attached S K, Attached S K), Function.Injective F ∧
      MapsTo F (widthSet (ContinuousMap.const S (1 : ℝ)))
        (widthSet (ContinuousMap.const S (0 : ℝ))) ∧
      ∀ s : S, (F (external s 1 zero_le_one)).val.1 = s.val := by
  classical
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
  choose c hc using hloc
  choose β hβ hβzero hβone using fun s => (c s).exists_cutoff
  let U : S → Set S := fun s => (c s).core '' ball (0 : ℂ) 1
  have hU (s : S) : IsOpen (U s) := (c s).core_openEmbedding.isOpenMap _ isOpen_ball
  have hcover : (univ : Set S) ⊆ ⋃ s : S, U s := by
    intro s _
    refine mem_iUnion.2 ⟨s, 0, by simp, ?_⟩
    exact Subtype.ext (hc s)
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover U hU hcover
  have hfinite : ∀ T : Finset S, ∃ (α : C(S, ℝ)) (F : C(Attached S K, Attached S K)),
      (∀ s, α s ∈ Icc (0 : ℝ) 1) ∧ Function.Injective F ∧
      MapsTo F (widthSet (ContinuousMap.const S (1 : ℝ))) (widthSet α) ∧
      (∀ s : S, ∀ ha : 0 ≤ α s, F (external s 1 zero_le_one) = external s (α s) ha) ∧
      ∀ i ∈ T, ∀ s ∈ U i, α s = 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      refine ⟨ContinuousMap.const S 1, ContinuousMap.id _, fun _ => ⟨zero_le_one, le_rfl⟩,
        Function.injective_id, fun _ h => h, fun _ _ => rfl, ?_⟩
      simp
    | @insert i T hi ih =>
      obtain ⟨α, F, hα, hF, hmap, hcore, hzero⟩ := ih
      obtain ⟨G, hG, hGmap, hGcore⟩ := (c i).peel α (β i) hα (hβ i) (hβzero i)
      refine ⟨reduceWidth α (β i), G.comp F, reduceWidth_bounds α (β i) hα (hβ i),
        hG.comp hF, hGmap.comp hmap, ?_, ?_⟩
      · intro s ha
        change G (F (external s 1 zero_le_one)) = _
        rw [hcore s (hα s).1]
        exact hGcore s
      · intro j hj s hs
        rcases Finset.mem_insert.1 hj with hji | hj
        · subst j
          change (1 - β i s) * α s = 0
          rw [hβone i s hs, sub_self, zero_mul]
        · change (1 - β i s) * α s = 0
          rw [hzero j hj s hs, mul_zero]
  obtain ⟨α, F, hα, hF, hmap, hcore, hzero⟩ := hfinite T
  have hαzero : α = ContinuousMap.const S 0 := by
    ext s
    obtain ⟨i, hi, hsi⟩ := mem_iUnion₂.1 (hT (mem_univ s))
    exact hzero i hi s hsi
  refine ⟨F, hF, ?_, ?_⟩
  · simpa only [hαzero] using hmap
  · intro s
    exact congrArg (fun p => p.val.1) (hcore s (hα s).1)

end SideRegions
end

section
namespace SideRegions
open Set Topology Metric
variable {E : Type*} [TopologicalSpace E] [T2Space E] {S K : Set E}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.exists_one_sided_collar, obligation o191, Submission/Obl/hs_compression_surgery_open_region/OneSided.lean:9-46, lib 73afa41051ce.
/-- A compact locally collared closed side admits a collar with its prescribed zero section. -/
theorem exists_one_sided_collar (hS : IsCompact S) (hSK : S ⊆ K)
    (hloc : LocallyCollared S K) :
    ∃ f : C(S × unitInterval, E), Function.Injective f ∧
      (∀ s : S, f (s, 0) = s.val) ∧
      (∀ p, f p ∈ K) ∧ ∀ (s : S) (t : unitInterval), 0 < t → f (s, t) ∉ S := by
  obtain ⟨F, hF, hmap, hcore⟩ := absorb_attached_collar hS hloc
  let d : C(S × unitInterval, Attached S K) :=
    ⟨fun p => external p.1 (1 - p.2) (sub_nonneg.mpr p.2.property.2), by
      apply Continuous.subtype_mk
      exact (continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_const.sub (continuous_subtype_val.comp continuous_snd))⟩
  have hd (p : S × unitInterval) : d p ∈ widthSet (ContinuousMap.const S (1 : ℝ)) :=
    Or.inr ⟨p.1, rfl, by change 1 - (p.2 : ℝ) ≤ 1; linarith [p.2.property.1]⟩
  have hgood (p : S × unitInterval) : (F (d p)).val.1 ∈ K ∧ (F (d p)).val.2 = 0 :=
    widthSet_zero hSK _ (hmap (hd p))
  let f : C(S × unitInterval, E) :=
    ⟨fun p => (F (d p)).val.1, by fun_prop⟩
  have hf0 (s : S) : f (s, 0) = s.val := by
    change (F (external s (1 - (0 : ℝ)) (by norm_num))).val.1 = s.val
    simpa only [sub_zero] using hcore s
  have hfi : Function.Injective f := by
    intro p q hpq
    have hFpq : F (d p) = F (d q) := by
      apply Subtype.ext
      exact Prod.ext hpq ((hgood p).2.trans (hgood q).2.symm)
    have hext : d p = d q := hF hFpq
    have hs : p.1 = q.1 := Subtype.ext (congrArg (fun z => z.val.1) hext)
    apply Prod.ext hs
    apply Subtype.ext
    have ht : 1 - (p.2 : ℝ) = 1 - (q.2 : ℝ) := congrArg (fun z => z.val.2) hext
    linarith
  refine ⟨f, hfi, hf0, fun p => (hgood p).1, ?_⟩
  intro s t ht hs
  let y : S := ⟨f (s, t), hs⟩
  have heq : f (s, t) = f (y, 0) := (hf0 y).symm
  have ht0 : t = 0 := congrArg Prod.snd (hfi heq)
  exact ht.ne' ht0

end SideRegions
end

section
namespace SupportedHomology
open Set Function Topology CategoryTheory
open SideRegions

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.homology_subsingleton_of_homotopy_retract_coeff, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/BoundaryHomology.lean:20-42, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from same-tree o306, sessions x0562 and x0653, commit 8b7b434.
/-- Homology vanishing with arbitrary coefficients passes to a homotopy retract. -/
theorem homology_subsingleton_of_homotopy_retract_coeff
    (A : ModuleCat.{0} ℤ) (n : ℕ) {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y]
    (i : C(X, Y)) (r : C(Y, X))
    (hri : (r.comp i).Homotopic (ContinuousMap.id X))
    [Subsingleton ((TopCat.toSSet.obj (TopCat.of Y)).homology A n : ModuleCat.{0} ℤ)] :
    Subsingleton ((TopCat.toSSet.obj (TopCat.of X)).homology A n : ModuleCat.{0} ℤ) := by
  let F := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj A
  let : Subsingleton (F.obj (TopCat.of Y)) :=
    ‹Subsingleton ((TopCat.toSSet.obj (TopCat.of Y)).homology A n : ModuleCat.{0} ℤ)›
  obtain ⟨H⟩ := hri
  have he : F.map (TopCat.ofHom i) ≫ F.map (TopCat.ofHom r) = 𝟙 _ := by
    rw [← F.map_comp]
    have hcomp : TopCat.ofHom i ≫ TopCat.ofHom r = TopCat.ofHom (r.comp i) := by ext x; rfl
    rw [hcomp]
    have hH := TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
      (show TopCat.Homotopy (TopCat.ofHom (r.comp i)) (𝟙 (TopCat.of X)) from H) A n
    change F.map (TopCat.ofHom (r.comp i)) = F.map (𝟙 (TopCat.of X)) at hH
    simpa only [F.map_id] using hH
  have hleft : Function.LeftInverse (F.map (TopCat.ofHom r)).hom
      (F.map (TopCat.ofHom i)).hom := fun a => congrArg (fun k => k.hom a) he
  exact hleft.injective.subsingleton

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.exists_small_one_sided_collar, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/BoundaryHomology.lean:44-68, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from same-tree o306, sessions x0562 and x0653, commit 8b7b434.
/-- Compactness keeps a uniformly short initial segment of a one-sided collar
inside any neighborhood of its zero section. -/
theorem exists_small_one_sided_collar
    {B Y : Type*} [TopologicalSpace B] [CompactSpace B] [TopologicalSpace Y]
    (g : C(B × unitInterval, Y)) {N : Set Y} (hN : IsOpen N)
    (hzero : ∀ x, g (x, 0) ∈ N) :
    ∃ η : unitInterval, 0 < (η : ℝ) ∧
      ∀ x (t : unitInterval), t ≤ η → g (x, t) ∈ N := by
  obtain ⟨U, J, hU, hJ, hBU, h0J, hUJ⟩ :=
    generalized_tube_lemma (isCompact_univ : IsCompact (univ : Set B))
      (isCompact_singleton : IsCompact ({0} : Set unitInterval))
      (hN.preimage g.continuous) (by
        rintro ⟨x, t⟩ ⟨-, ht⟩
        have ht0 : t = 0 := ht
        subst t
        exact hzero x)
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp (hJ.mem_nhds (h0J (mem_singleton 0)))
  let η : unitInterval := ⟨min (ε / 2) (1 / 2), ⟨le_min (by positivity) (by norm_num),
    (min_le_right _ _).trans (by norm_num)⟩⟩
  have hη : 0 < (η : ℝ) := lt_min (by positivity) (by norm_num)
  have hηε : (η : ℝ) < ε := (min_le_left _ _).trans_lt (by linarith)
  refine ⟨η, hη, fun x t ht => hUJ ⟨hBU (mem_univ x), he ?_⟩⟩
  have htε : (t : ℝ) < ε := (show (t : ℝ) ≤ η from ht).trans_lt hηε
  change |(t : ℝ) - 0| < ε
  simpa only [sub_zero, abs_of_nonneg t.property.1] using htε

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.boundary_homotopy_retract_exterior, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/BoundaryHomology.lean:70-124, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from same-tree o306, sessions x0562 and x0653, commit 8b7b434.
/-- A compact boundary is a homotopy retract of the part of a collar lying
outside its closed side. The two collar parametrizations need not agree. -/
theorem boundary_homotopy_retract_exterior
    {Y : Type} [TopologicalSpace Y] [T2Space Y] {B V : Set Y}
    (hBc : IsCompact B) (c : C(B × ℝ, Y)) (hc : IsOpenEmbedding c)
    (hc0 : ∀ x : B, c (x, 0) = x.val)
    (hloc : LocallyCollared B V)
    (W : Set Y) (hW : W = interior V ∪ range c) :
    ∃ i : C(B, {y : W | (y : Y) ∈ Vᶜ}),
      ∃ r : C({y : W | (y : Y) ∈ Vᶜ}, B),
        (r.comp i).Homotopic (ContinuousMap.id B) := by
  let : CompactSpace B := isCompact_iff_compactSpace.mp hBc
  let N := range c
  have hBN (x : B) : (x : Y) ∈ N := ⟨(x, 0), hc0 x⟩
  let R : C(N, B) := ContinuousMap.fst.comp
    (hc.isEmbedding.toHomeomorph.symm : C(N, B × ℝ))
  have hR0 (x : B) : R ⟨x, hBN x⟩ = x := by
    have hx : (⟨x, hBN x⟩ : N) = hc.isEmbedding.toHomeomorph (x, 0) :=
      Subtype.ext (hc0 x).symm
    change (hc.isEmbedding.toHomeomorph.symm ⟨x, hBN x⟩).1 = x
    rw [hx, Homeomorph.symm_apply_apply]
  obtain ⟨g, -, hg0, hgV, hgB⟩ := exists_one_sided_collar hBc subset_union_right
    (locallyCollared_other_side hloc)
  obtain ⟨η, hη, hgN⟩ := exists_small_one_sided_collar g hc.isOpen_range
    (fun x => by rw [hg0]; exact hBN x)
  have hgout (x : B) : g (x, η) ∈ Vᶜ := (hgV (x, η)).resolve_right (hgB x η hη)
  have hηW (x : B) : g (x, η) ∈ W := by rw [hW]; exact Or.inr (hgN x η le_rfl)
  let i : C(B, {y : W | (y : Y) ∈ Vᶜ}) :=
    ⟨fun x => ⟨⟨g (x, η), hηW x⟩, hgout x⟩, by
      apply Continuous.subtype_mk
      apply Continuous.subtype_mk
      exact g.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have hCN (y : {y : W | (y : Y) ∈ Vᶜ}) : ((y : W) : Y) ∈ N := by
    have hy : y.val.val ∈ interior V ∪ range c := hW.subset y.val.property
    exact hy.resolve_left (fun h => y.property (interior_subset h))
  let r : C({y : W | (y : Y) ∈ Vᶜ}, B) := R.comp
    ⟨fun y => ⟨y.val.val, hCN y⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  have htime (t : unitInterval) : t * η ≤ η := by
    change (t : ℝ) * (η : ℝ) ≤ η
    nlinarith [t.property.2, η.property.1]
  refine ⟨i, r, ContinuousMap.Homotopic.symm ⟨{
    toFun := fun tx => R ⟨g (tx.2, tx.1 * η), hgN tx.2 _ (htime tx.1)⟩
    continuous_toFun := ?_
    map_zero_left := ?_
    map_one_left := ?_ }⟩⟩
  · exact R.continuous.comp ((g.continuous.comp
      (continuous_snd.prodMk (continuous_fst.mul continuous_const))).subtype_mk _)
  · intro x
    change R ⟨g (x, 0 * η), _⟩ = x
    simp only [zero_mul, hg0]
    exact hR0 x
  · intro x
    change R ⟨g (x, 1 * η), _⟩ = R ⟨g (x, η), _⟩
    simp only [one_mul]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.boundary_homology_zero_of_supported_homology_zero, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/BoundaryHomology.lean:126-178, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from same-tree o306, sessions x0562 and x0653, commit 8b7b434.
/-- Excision and an exterior collar transfer supported relative vanishing to
the boundary. This works in every degree and with arbitrary abelian coefficients. -/
theorem boundary_homology_zero_of_supported_homology_zero
    {Y : Type} [TopologicalSpace Y] [T2Space Y]
    (A : ModuleCat.{0} ℤ) (n : ℕ) (V B : Set Y)
    (hVc : IsClosed V) (hfront : frontier V = B) (hBc : IsCompact B) [Nonempty B]
    (c : C(B × ℝ, Y)) (hc : IsOpenEmbedding c) (hc0 : ∀ x : B, c (x, 0) = x.val)
    (hloc : LocallyCollared B V)
    (hV : Subsingleton ((TopCat.toSSet.obj (TopCat.of V)).homology A n : ModuleCat.{0} ℤ))
    (hsupport : Subsingleton (OpenPair.relativeHomology A Vᶜ (n + 1))) :
    Subsingleton ((TopCat.toSSet.obj (TopCat.of B)).homology A n : ModuleCat.{0} ℤ) := by
  let N := range c
  let W := interior V ∪ N
  have hN : IsOpen N := hc.isOpen_range
  have hW : IsOpen W := isOpen_interior.union hN
  have hBV : B ⊆ V := by
    rw [← hfront]
    exact frontier_subset_closure.trans (le_of_eq hVc.closure_eq)
  have hBN : B ⊆ N := fun y hy => ⟨(⟨y, hy⟩, 0), hc0 ⟨y, hy⟩⟩
  have hVW : V ⊆ W := by
    intro y hy
    by_cases hi : y ∈ interior V
    · exact Or.inl hi
    · exact Or.inr (hBN (hfront.subset ⟨subset_closure hy, hi⟩))
  obtain ⟨K, hK, hK0, hK1, hKN, hKfix⟩ :=
    LinkingCoordinates.exists_collar_contraction B c hc hc0
  obtain ⟨rW, hrW, hWr⟩ := LinkingCoordinates.exists_side_retraction
    V (interior V) N hVc isOpen_interior interior_subset hVW K
    hK hK0 (fun y hy => hBV (hK1 y hy)) hKN
    (fun t y hy => hKfix t y (hfront.subset hy))
  let := hV
  let hWzero : Subsingleton
      ((TopCat.toSSet.obj (TopCat.of W)).homology A n : ModuleCat.{0} ℤ) :=
    homology_subsingleton_of_homotopy_retract_coeff A n rW (ContinuousMap.inclusion hVW) hWr
  let := hsupport
  have hcover : Vᶜ ∪ W = univ := by
    apply eq_univ_of_forall
    intro y
    by_cases hy : y ∈ V
    · exact Or.inr (hVW hy)
    · exact Or.inl hy
  have hexc := OpenPair.excision_bijective
    A Vᶜ W hVc.isOpen_compl hW hcover (n + 1)
  let hrel : Subsingleton (OpenPair.relativeHomology
      A ((Subtype.val : W → Y) ⁻¹' Vᶜ) (n + 1)) := hexc.injective.subsingleton
  let : Subsingleton ((OpenPair.pair
      ((Subtype.val : W → Y) ⁻¹' Vᶜ)).right.homology A n : ModuleCat.{0} ℤ) := hWzero
  let hext : Subsingleton ((TopCat.toSSet.obj (TopCat.of {y : W | (y : Y) ∈ Vᶜ})).homology
      A n : ModuleCat.{0} ℤ) :=
    pair_left_homology_subsingleton
      (OpenPair.pair ((Subtype.val : W → Y) ⁻¹' Vᶜ)) A n
  obtain ⟨i, r, hri⟩ := boundary_homotopy_retract_exterior hBc c hc hc0 hloc W rfl
  exact homology_subsingleton_of_homotopy_retract_coeff A n i r hri

end SupportedHomology
end

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.BoundaryCoverSections.BoundaryHomology
end
