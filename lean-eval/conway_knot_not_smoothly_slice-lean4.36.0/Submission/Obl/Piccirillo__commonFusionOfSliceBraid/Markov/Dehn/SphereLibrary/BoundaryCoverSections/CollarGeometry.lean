-- Adapted from this LOT tree, o022/x0272 at 891cb6e, Submission/Lib/BoundaryCoverSections/CollarGeometry.lean.
-- Adapted from: here:o022
module
public import Mathlib
import all Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.BoundaryCoverSections.ExcisionBasic
import all Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.BoundaryCoverSections.BoundaryExterior

noncomputable section
namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.BoundaryCoverSections.BoundaryHomology

section
namespace SideRegions
open Set Topology Metric

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.J, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Bicollar.lean:8-8, lib 73afa41051ce.
abbrev J := Icc (-1 : ℝ) 1

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.absoluteTime, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Bicollar.lean:10-11, lib 73afa41051ce.
noncomputable def absoluteTime (t : J) : unitInterval :=
  ⟨|t.val|, abs_nonneg _, abs_le.2 t.property⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.continuous_absoluteTime, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Bicollar.lean:13-13, lib 73afa41051ce.
theorem continuous_absoluteTime : Continuous absoluteTime := by unfold absoluteTime; fun_prop

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.normalTime, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Bicollar.lean:15-20, lib 73afa41051ce.
noncomputable def normalTime (t : ℝ) : J :=
  ⟨Homeomorph.unitBall t, abs_le.1 (by
    have h : |(Homeomorph.unitBall t : ℝ)| < 1 := by
      simpa only [mem_ball, dist_zero_right, Real.norm_eq_abs] using
        (Homeomorph.unitBall t).property
    exact h.le)⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.continuous_normalTime, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Bicollar.lean:22-24, lib 73afa41051ce.
theorem continuous_normalTime : Continuous normalTime := by
  apply Continuous.subtype_mk
  exact continuous_subtype_val.comp Homeomorph.unitBall.continuous

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.normalTime_injective, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Bicollar.lean:26-31, lib 73afa41051ce.
theorem normalTime_injective : Function.Injective normalTime := by
  intro t u h
  have hv := congrArg (fun t : J => t.val) h
  change (Homeomorph.unitBall t : ℝ) = (Homeomorph.unitBall u : ℝ) at hv
  apply Homeomorph.unitBall.injective
  exact Subtype.ext hv

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.normalTime_zero, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Bicollar.lean:33-34, lib 73afa41051ce.
theorem normalTime_zero : normalTime 0 = ⟨0, by norm_num⟩ :=
  Subtype.ext Homeomorph.coe_unitBall_apply_zero

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.paste_one_sided, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Bicollar.lean:36-99, lib 73afa41051ce.
theorem paste_one_sided {E : Type*} [TopologicalSpace E] {S K L : Set E}
    (hKL : K ∩ L ⊆ S) (f g : C(S × unitInterval, E))
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hf0 : ∀ s : S, f (s, 0) = s.val) (hg0 : ∀ s : S, g (s, 0) = s.val)
    (hfK : ∀ p, f p ∈ K) (hgL : ∀ p, g p ∈ L)
    (hfS : ∀ (s : S) (t : unitInterval), 0 < t → f (s, t) ∉ S)
    (hgS : ∀ (s : S) (t : unitInterval), 0 < t → g (s, t) ∉ S) :
    ∃ b : C(S × ℝ, E), Function.Injective b ∧ ∀ s : S, b (s, 0) = s.val := by
  classical
  let F : S × J → E := fun p =>
    if 0 ≤ (p.2 : ℝ) then f (p.1, absoluteTime p.2) else g (p.1, absoluteTime p.2)
  have hFcont : Continuous F := by
    apply Continuous.if_le
      (f.continuous.comp (continuous_fst.prodMk (continuous_absoluteTime.comp continuous_snd)))
      (g.continuous.comp (continuous_fst.prodMk (continuous_absoluteTime.comp continuous_snd)))
      continuous_const (continuous_subtype_val.comp continuous_snd)
    intro p hp
    dsimp only [Function.comp_def] at hp ⊢
    have ha : absoluteTime p.2 = 0 := Subtype.ext (by change |(p.2 : ℝ)| = 0; rw [← hp, abs_zero])
    rw [ha, hf0, hg0]
  have hFinj : Function.Injective F := by
    intro p q hpq
    change (if 0 ≤ (p.2 : ℝ) then _ else _) = (if 0 ≤ (q.2 : ℝ) then _ else _) at hpq
    by_cases hp : 0 ≤ (p.2 : ℝ) <;> by_cases hq : 0 ≤ (q.2 : ℝ)
    · rw [if_pos hp, if_pos hq] at hpq
      have heq := hf hpq
      apply Prod.ext
      · exact congrArg (fun r : S × unitInterval => r.1) heq
      apply Subtype.ext
      have ht := congrArg (fun r : S × unitInterval => (r.2 : ℝ)) heq
      change |(p.2 : ℝ)| = |(q.2 : ℝ)| at ht
      simpa only [abs_of_nonneg hp, abs_of_nonneg hq] using ht
    · rw [if_pos hp, if_neg hq] at hpq
      exfalso
      have hpos : 0 < absoluteTime q.2 := abs_pos.2 (ne_of_lt (lt_of_not_ge hq))
      exact hgS q.1 _ hpos (hKL ⟨hpq ▸ hfK _, hgL _⟩)
    · rw [if_neg hp, if_pos hq] at hpq
      exfalso
      have hpos : 0 < absoluteTime p.2 := abs_pos.2 (ne_of_lt (lt_of_not_ge hp))
      exact hgS p.1 _ hpos (hKL ⟨hpq.symm ▸ hfK _, hgL _⟩)
    · rw [if_neg hp, if_neg hq] at hpq
      have heq := hg hpq
      apply Prod.ext
      · exact congrArg (fun r : S × unitInterval => r.1) heq
      apply Subtype.ext
      have ht := congrArg (fun r : S × unitInterval => (r.2 : ℝ)) heq
      change |(p.2 : ℝ)| = |(q.2 : ℝ)| at ht
      rw [abs_of_nonpos (le_of_not_ge hp), abs_of_nonpos (le_of_not_ge hq)] at ht
      exact neg_injective ht
  let d : C(S × ℝ, S × J) := ⟨fun p => (p.1, normalTime p.2), by
    exact continuous_fst.prodMk (continuous_normalTime.comp continuous_snd)⟩
  have hdinj : Function.Injective d := by
    intro p q h
    apply Prod.ext
    · exact congrArg (fun r : S × J => r.1) h
    · have ht := congrArg Prod.snd h
      change normalTime p.2 = normalTime q.2 at ht
      exact normalTime_injective ht
  refine ⟨(⟨F, hFcont⟩ : C(S × J, E)).comp d, hFinj.comp hdinj, ?_⟩
  intro s
  change F (s, normalTime 0) = s.val
  rw [normalTime_zero]
  simp only [F, le_refl, if_pos, absoluteTime, abs_zero]
  exact hf0 s

end SideRegions
end

section
namespace SideRegions
open Set Topology

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.LocallyCollared.plane_charts, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Domain.lean:52-62, lib 73afa41051ce.
theorem LocallyCollared.plane_charts {E : Type*} [TopologicalSpace E] {S K : Set E}
    (hloc : LocallyCollared S K) : Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 2)) S) := by
  classical
  choose c hc using hloc
  let e : S → OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)) := fun s =>
    ((c s).core_openEmbedding.toOpenPartialHomeomorph (c s).core).symm.transHomeomorph
      Complex.orthonormalBasisOneI.repr.toHomeomorph
  refine ⟨{ atlas := range e, chartAt := e, mem_chart_source := ?_, chart_mem_atlas := ?_ }⟩
  · intro s
    exact ⟨0, mem_univ _, Subtype.ext (hc s)⟩
  · exact fun s => mem_range_self s

end SideRegions
end

section
namespace ThreeCellRelativeCompression
open Set Metric Topology

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_three_cell_relative_compression.Space, obligation o256, Submission/Obl/hs_three_cell_relative_compression/Interior.lean:9-9, lib 73afa41051ce.
abbrev Space := EuclideanSpace ℝ (Fin 3)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_three_cell_relative_compression.DomainPrinciple, obligation o256, Submission/Obl/hs_three_cell_relative_compression/Interior.lean:12-14, lib 73afa41051ce.
def DomainPrinciple : Prop :=
  ∀ (U : Set Space) (g : Space → Space),
    IsOpen U → ContinuousOn g U → InjOn g U → IsOpen (g '' U)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_three_cell_relative_compression.isOpen_range_charted, obligation o256, Submission/Obl/hs_three_cell_relative_compression/Interior.lean:25-40, lib 73afa41051ce.
/-- Read the domain principle in the source charts. -/
theorem isOpen_range_charted (h : DomainPrinciple)
    {X : Type*} [TopologicalSpace X] [ChartedSpace Space X]
    (f : X → Space) (hc : Continuous f) (hi : Function.Injective f) :
    IsOpen (range f) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro _ ⟨x, rfl⟩
  let c := chartAt Space x
  have ho : IsOpen ((f ∘ c.symm) '' c.target) :=
    h _ _ c.open_target (hc.comp_continuousOn c.continuousOn_symm)
      (fun y hy z hz he => c.symm.injOn hy hz (hi he))
  refine ⟨(f ∘ c.symm) '' c.target, ?_, ho, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact mem_range_self _
  · exact ⟨c x, c.map_source (mem_chart_source _ x),
      congrArg f (c.left_inv (mem_chart_source _ x))⟩

end ThreeCellRelativeCompression
end

section
namespace SupportedHomology
open Set Topology Filter

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.stronglyLocallyContractible_convex, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/LocalContractibility.lean:13-24, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from same-tree o306, sessions x0562 and x0653, commit 8b7b434.
/-- Convex subspaces of real normed spaces have contractible metric-ball bases. -/
theorem stronglyLocallyContractible_convex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : Convex ℝ S) : StronglyLocallyContractibleSpace S := by
  refine StronglyLocallyContractibleSpace.of_bases
    (fun x : S => Metric.nhds_basis_ball) ?_
  intro x r hr
  let h := Topology.IsEmbedding.subtypeVal.homeomorphImage (Metric.ball x r)
  apply h.contractibleSpace_iff.mpr
  rw [Subtype.image_ball]
  exact ((convex_ball x.val r).inter hS).contractibleSpace
    ⟨x.val, Metric.mem_ball_self hr, x.property⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.stronglyLocallyContractible_chartedSpace, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/LocalContractibility.lean:35-56, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from same-tree o306, sessions x0562 and x0653, commit 8b7b434.
/-- Strong local contractibility transfers from a chart model to a charted space. -/
theorem stronglyLocallyContractible_chartedSpace
    (H X : Type*) [TopologicalSpace H] [TopologicalSpace X]
    [StronglyLocallyContractibleSpace H] [ChartedSpace H X] :
    StronglyLocallyContractibleSpace X := by
  constructor
  intro x
  rw [hasBasis_self]
  intro U hU
  let e := chartAt H x
  let x' : e.source := ⟨x, mem_chart_source H x⟩
  let : StronglyLocallyContractibleSpace e.target := e.open_target.stronglyLocallyContractibleSpace
  let : StronglyLocallyContractibleSpace e.source :=
    e.toHomeomorphSourceTarget.isOpenEmbedding.stronglyLocallyContractibleSpace
  have hpre : (Subtype.val : e.source → X) ⁻¹' U ∈ 𝓝 x' :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds hU
  obtain ⟨s, ⟨hs, hsc⟩, hsU⟩ := (contractible_basis x').mem_iff.mp hpre
  refine ⟨Subtype.val '' s, ?_, ?_, image_subset_iff.mpr hsU⟩
  · have himage : Subtype.val '' s ∈ Filter.map (Subtype.val : e.source → X) (𝓝 x') :=
      Filter.image_mem_map hs
    rwa [e.open_source.isOpenEmbedding_subtypeVal.map_nhds_eq] at himage
  · exact (Topology.IsEmbedding.subtypeVal.homeomorphImage s).contractibleSpace_iff.mp hsc

end SupportedHomology
end

section
namespace SupportedHomology
open Set Function Topology
open SideRegions

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.isOpenMap_of_injective_three_charted, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/Collars.lean:95-123, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from same-tree o306, sessions x0562 and x0653, commit 8b7b434.
/-- Invariance of domain applies in both source and target three-dimensional charts. -/
theorem isOpenMap_of_injective_three_charted
    (dom : ThreeCellRelativeCompression.DomainPrinciple)
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    {f : M → N} (hf : Continuous f) (hi : Injective f) : IsOpenMap f := by
  intro V hV
  apply isOpen_iff_forall_mem_open.mpr
  rintro _ ⟨x, hx, rfl⟩
  let e := chartAt (EuclideanSpace ℝ (Fin 3)) (f x)
  let W := V ∩ f ⁻¹' e.source
  have hW : IsOpen W := hV.inter (e.open_source.preimage hf)
  have hxW : x ∈ W := ⟨hx, mem_chart_source _ _⟩
  let : Nonempty W := ⟨⟨x, hxW⟩⟩
  let : ChartedSpace M W := hW.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) W :=
    ChartedSpace.comp (EuclideanSpace ℝ (Fin 3)) M W
  let g : W → EuclideanSpace ℝ (Fin 3) := fun z => e (f z.val)
  have hgc : Continuous g := e.continuousOn.comp_continuous
    (hf.comp continuous_subtype_val) (fun z => z.property.2)
  have hgi : Injective g := fun z w h =>
    Subtype.ext (hi (e.injOn z.property.2 w.property.2 h))
  have hg := ThreeCellRelativeCompression.isOpen_range_charted
    dom g hgc hgi
  refine ⟨e.source ∩ e ⁻¹' range g, ?_,
    e.continuousOn.isOpen_inter_preimage e.open_source hg, ?_⟩
  · rintro y ⟨hye, z, hz⟩
    exact ⟨z.val, z.property.1, e.injOn z.property.2 hye hz⟩
  · exact ⟨mem_chart_source _ _, ⟨x, hxW⟩, rfl⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.bicollar_of_locallyCollared, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/Collars.lean:125-150, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from same-tree o306, sessions x0562 and x0653, commit 8b7b434.
/-- Compact locally collared hypersurfaces in a three-manifold have a global bicollar. -/
theorem bicollar_of_locallyCollared
    (dom : ThreeCellRelativeCompression.DomainPrinciple)
    {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    {B V : Set Y} (hBc : IsCompact B) (hBV : B ⊆ V)
    (hloc : LocallyCollared B V) :
    ∃ c : C(B × ℝ, Y), IsOpenEmbedding c ∧ ∀ x : B, c (x, 0) = x.val := by
  obtain ⟨f, hf, hf0, hfV, hfB⟩ := exists_one_sided_collar hBc hBV hloc
  obtain ⟨g, hg, hg0, hgV, hgB⟩ := exists_one_sided_collar hBc subset_union_right
    (locallyCollared_other_side hloc)
  have hVB : V ∩ (Vᶜ ∪ B) ⊆ B := by
    rintro x ⟨hx, hn | hb⟩
    · exact (hn hx).elim
    · exact hb
  obtain ⟨c, hc, hc0⟩ := paste_one_sided hVB f g hf hg hf0 hg0 hfV hgV hfB hgB
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) B := hloc.plane_charts.some
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2) × ℝ) (B × ℝ) :=
    prodChartedSpace _ _ _ _
  let L : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 2) × ℝ) :=
    L.toHomeomorph.isOpenEmbedding.singletonChartedSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (B × ℝ) :=
    ChartedSpace.comp (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 2) × ℝ) (B × ℝ)
  exact ⟨c, .of_continuous_injective_isOpenMap c.continuous hc
    (isOpenMap_of_injective_three_charted dom c.continuous hc), hc0⟩

end SupportedHomology
end

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.BoundaryCoverSections.BoundaryHomology
end
