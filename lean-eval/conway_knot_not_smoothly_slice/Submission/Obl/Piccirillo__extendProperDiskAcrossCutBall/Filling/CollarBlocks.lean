-- Adapted from this LOT tree, o093/x0192 at 34cb04e, Submission/Obl/Piccirillo__boundaryProductOfIncompressibleTorus/CollarBlocks.lean.
import Submission.Obl.Piccirillo__productTubeOfEdgeCircle.OpenChart

/-! Attach local half-collars and slide their width inside a compact block. -/

noncomputable section

namespace Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.Filling.CollarPatching

section
open Set

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_grid_relative_finite_position.scalarSlide, obligation o209, Submission/Obl/hs_grid_relative_finite_position/IntervalSlide.lean:9-10, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_grid_relative_finite_position | open Set
/-- A piecewise affine slide fixing both ends of the interval. -/
def scalarSlide (b s : ℝ) : ℝ := s + b * (1 - |s|)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_grid_relative_finite_position.scalarSlide_strictMono, obligation o209, Submission/Obl/hs_grid_relative_finite_position/IntervalSlide.lean:12-20, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_grid_relative_finite_position | open Set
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
--   where it stands there: namespace Submission.Obl.hs_grid_relative_finite_position | open Set
@[scoped simp] theorem scalarSlide_neg_one (b : ℝ) : scalarSlide b (-1) = -1 := by
  simp [scalarSlide]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_grid_relative_finite_position.scalarSlide_one, obligation o209, Submission/Obl/hs_grid_relative_finite_position/IntervalSlide.lean:25-26, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_grid_relative_finite_position | open Set
@[scoped simp] theorem scalarSlide_one (b : ℝ) : scalarSlide b 1 = 1 := by
  simp [scalarSlide]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_grid_relative_finite_position.scalarSlide_surjOn, obligation o209, Submission/Obl/hs_grid_relative_finite_position/IntervalSlide.lean:38-43, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_grid_relative_finite_position | open Set
theorem scalarSlide_surjOn (b : ℝ) :
    SurjOn (scalarSlide b) (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1) := by
  have hc : Continuous (scalarSlide b) := by unfold scalarSlide; fun_prop
  have h := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hc.continuousOn
  intro y hy
  exact h (by simpa only [scalarSlide_neg_one, scalarSlide_one] using hy)

end

section
open Set Topology Metric

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.Space, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Compact.lean:7-7, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_compression_surgery_open_region | open Set Topology Metric
abbrev Space := EuclideanSpace ℝ (Fin 3)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.SideChart, obligation o191, Submission/Obl/hs_compression_surgery_open_region/NormalChart.lean:7-12, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_compression_surgery_open_region | open Set Topology Metric
/-- A local product chart that identifies a closed side and its boundary. -/
structure SideChart {E : Type*} [TopologicalSpace E] (S K : Set E) where
  map : C(ℂ × ℝ, E)
  isOpenEmbedding_map : IsOpenEmbedding map
  surface_iff : ∀ q, map q ∈ S ↔ q.2 = 0
  side_iff : ∀ q, map q ∈ K ↔ 0 ≤ q.2

end

section
open Set Topology Metric
namespace SideChart
variable {E : Type*} [TopologicalSpace E] {S K : Set E}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.SideChart.core, obligation o191, Submission/Obl/hs_compression_surgery_open_region/NormalChart.lean:18-19, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_compression_surgery_open_region | open Set Topology Metric | namespace SideChart | variable {E : Type*} [TopologicalSpace E] {S K : Set E}
def core (c : SideChart S K) : C(ℂ, S) :=
  ⟨fun z => ⟨c.map (z, 0), (c.surface_iff _).2 rfl⟩, by fun_prop⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.SideChart.core_injective, obligation o191, Submission/Obl/hs_compression_surgery_open_region/NormalChart.lean:21-23, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_compression_surgery_open_region | open Set Topology Metric | namespace SideChart | variable {E : Type*} [TopologicalSpace E] {S K : Set E}
theorem core_injective (c : SideChart S K) : Function.Injective c.core := by
  intro z w h
  exact congrArg Prod.fst (c.isOpenEmbedding_map.injective (congrArg Subtype.val h))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.SideChart.core_image, obligation o191, Submission/Obl/hs_compression_surgery_open_region/NormalChart.lean:25-34, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_compression_surgery_open_region | open Set Topology Metric | namespace SideChart | variable {E : Type*} [TopologicalSpace E] {S K : Set E}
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
--   where it stands there: namespace Submission.Obl.hs_compression_surgery_open_region | open Set Topology Metric | namespace SideChart | variable {E : Type*} [TopologicalSpace E] {S K : Set E}
theorem core_openEmbedding (c : SideChart S K) : IsOpenEmbedding c.core := by
  rw [isOpenEmbedding_iff_continuous_injective_isOpenMap]
  refine ⟨c.core.continuous, c.core_injective, ?_⟩
  intro U hU
  rw [c.core_image]
  exact (c.isOpenEmbedding_map.isOpenMap _ (hU.prod isOpen_univ)).preimage
    continuous_subtype_val

end SideChart
end

section
open Set Topology Metric

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.LocallyCollared, obligation o191, Submission/Obl/hs_compression_surgery_open_region/NormalChart.lean:54-56, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_compression_surgery_open_region | open Set Topology Metric
/-- A fixed closed side has a product chart at every boundary point. -/
def LocallyCollared {E : Type*} [TopologicalSpace E] (S K : Set E) : Prop :=
  ∀ x : S, ∃ c : SideChart S K, c.map (0, 0) = x

end

section
open Set Topology

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.productSpaceEquiv, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Domain.lean:8-9, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_compression_surgery_open_region | open Set Topology
noncomputable def productSpaceEquiv : (ℂ × ℝ) ≃L[ℝ] Space :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [Space, Complex.finrank_real_complex])

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.isOpenMap_product_injection, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Domain.lean:11-23, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_compression_surgery_open_region | open Set Topology
theorem isOpenMap_product_injection (f : ℂ × ℝ → Space) (hf : Continuous f)
    (hinj : Function.Injective f) : IsOpenMap f := by
  let h := productSpaceEquiv.toHomeomorph
  intro U hU
  have ho := Submission.Obl.Piccirillo__productTubeOfEdgeCircle.TubeModel.open_image
    (h.isOpenMap _ hU) (hf.comp h.symm.continuous).continuousOn
    (hinj.comp h.symm.injective).injOn
  have heq : (f ∘ h.symm) '' (h '' U) = f '' U := by
    rw [image_image]
    congr 1
    funext x
    simp
  rwa [heq] at ho

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.openEmbedding_collared_product, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Domain.lean:29-50, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_compression_surgery_open_region | open Set Topology
theorem openEmbedding_collared_product {S K : Set Space} (hloc : LocallyCollared S K)
    (f : C(S × ℝ, Space)) (hf : Function.Injective f) : IsOpenEmbedding f := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap f.continuous hf
  intro U hU
  apply isOpen_iff_forall_mem_open.2
  rintro _ ⟨⟨s, t⟩, hp, rfl⟩
  obtain ⟨c, hc⟩ := hloc s
  let j : C(ℂ × ℝ, S × ℝ) := ⟨fun q => (c.core q.1, q.2), by fun_prop⟩
  have hj : Function.Injective j := by
    intro q r h
    have ht := congrArg Prod.snd h
    change q.2 = r.2 at ht
    exact Prod.ext (c.core_injective (congrArg Prod.fst h)) ht
  have hj0 : j (0, t) = (s, t) := Prod.ext (Subtype.ext hc) rfl
  have ho : IsOpen ((f.comp j) '' (j ⁻¹' U)) :=
    isOpenMap_product_injection (f.comp j) (f.comp j).continuous (hf.comp hj)
      _ (hU.preimage j.continuous)
  refine ⟨(f.comp j) '' (j ⁻¹' U), ?_, ho, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact ⟨j q, hq, rfl⟩
  · exact ⟨(0, t), by simpa only [mem_preimage, hj0] using hp,
      by change f (j (0, t)) = _; rw [hj0]⟩

end

section
open Set Topology Metric
variable {E : Type*} [TopologicalSpace E]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.attachedSet, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Attached.lean:9-11, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_compression_surgery_open_region | open Set Topology Metric | variable {E : Type*} [TopologicalSpace E]
/-- The closed region with an artificial exterior collar, realized in a product. -/
def attachedSet (S K : Set E) : Set (E × ℝ) :=
  (K ×ˢ ({0} : Set ℝ)) ∪ (S ×ˢ Ici 0)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.Attached, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Attached.lean:13-13, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_compression_surgery_open_region | open Set Topology Metric | variable {E : Type*} [TopologicalSpace E]
abbrev Attached (S K : Set E) := ↥(attachedSet S K)

end

section
open Set Topology Metric
variable {E : Type*} [TopologicalSpace E]
namespace SideChart
variable {S K : Set E}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.SideChart.attachFun, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Attached.lean:19-20, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_compression_surgery_open_region | open Set Topology Metric | variable {E : Type*} [TopologicalSpace E] | namespace SideChart | variable {S K : Set E}
noncomputable def attachFun (c : SideChart S K) (q : ℂ × ℝ) : E × ℝ :=
  if 0 ≤ q.2 then (c.map q, 0) else (c.map (q.1, 0), -q.2)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.SideChart.attachFun_nonneg, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Attached.lean:22-23, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_compression_surgery_open_region | open Set Topology Metric | variable {E : Type*} [TopologicalSpace E] | namespace SideChart | variable {S K : Set E}
theorem attachFun_nonneg (c : SideChart S K) (q : ℂ × ℝ) (hq : 0 ≤ q.2) :
    c.attachFun q = (c.map q, 0) := ite_eq_left hq

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.SideChart.attachFun_nonpos, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Attached.lean:25-32, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_compression_surgery_open_region | open Set Topology Metric | variable {E : Type*} [TopologicalSpace E] | namespace SideChart | variable {S K : Set E}
theorem attachFun_nonpos (c : SideChart S K) (q : ℂ × ℝ) (hq : q.2 ≤ 0) :
    c.attachFun q = (c.map (q.1, 0), -q.2) := by
  rcases q with ⟨z, t⟩
  rcases hq.lt_or_eq with h | h
  · exact ite_eq_right (not_le.mpr h)
  · change t = 0 at h
    subst t
    simp [attachFun]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.SideChart.attachFun_mem, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Attached.lean:34-40, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_compression_surgery_open_region | open Set Topology Metric | variable {E : Type*} [TopologicalSpace E] | namespace SideChart | variable {S K : Set E}
theorem attachFun_mem (c : SideChart S K) (q : ℂ × ℝ) :
    c.attachFun q ∈ attachedSet S K := by
  by_cases hq : 0 ≤ q.2
  · rw [c.attachFun_nonneg q hq]
    exact Or.inl ⟨(c.side_iff q).2 hq, rfl⟩
  · rw [c.attachFun_nonpos q (le_of_not_ge hq)]
    exact Or.inr ⟨(c.surface_iff _).2 rfl, neg_nonneg.mpr (le_of_not_ge hq)⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.SideChart.continuous_attachFun, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Attached.lean:42-51, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_compression_surgery_open_region | open Set Topology Metric | variable {E : Type*} [TopologicalSpace E] | namespace SideChart | variable {S K : Set E}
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
--   where it stands there: namespace Submission.Obl.hs_compression_surgery_open_region | open Set Topology Metric | variable {E : Type*} [TopologicalSpace E] | namespace SideChart | variable {S K : Set E}
noncomputable def attachedChart (c : SideChart S K) : C(ℂ × ℝ, Attached S K) :=
  ⟨fun q => ⟨c.attachFun q, c.attachFun_mem q⟩, c.continuous_attachFun.subtype_mk _⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.SideChart.attachedChart_injective, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Attached.lean:56-72, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_compression_surgery_open_region | open Set Topology Metric | variable {E : Type*} [TopologicalSpace E] | namespace SideChart | variable {S K : Set E}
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
--   where it stands there: namespace Submission.Obl.hs_compression_surgery_open_region | open Set Topology Metric | variable {E : Type*} [TopologicalSpace E] | namespace SideChart | variable {S K : Set E}
/-- The interior of a compact coordinate block is interior also in the attached space. -/
theorem attachedChart_mem_interior (c : SideChart S K) {R : ℝ} (_hR : 0 < R)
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
end

section
open Set Topology Metric
variable {E : Type*} [TopologicalSpace E] {S K : Set E}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.widthSet, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Width.lean:9-10, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_compression_surgery_open_region | open Set Topology Metric | variable {E : Type*} [TopologicalSpace E] {S K : Set E}
def widthSet (α : C(S, ℝ)) : Set (Attached S K) :=
  {p | p.val.2 = 0 ∨ ∃ s : S, p.val.1 = s.val ∧ p.val.2 ≤ α s}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.external, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Width.lean:12-13, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_compression_surgery_open_region | open Set Topology Metric | variable {E : Type*} [TopologicalSpace E] {S K : Set E}
def external (s : S) (t : ℝ) (ht : 0 ≤ t) : Attached S K :=
  ⟨(s.val, t), Or.inr ⟨s.property, ht⟩⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.attached_height_nonneg, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Width.lean:19-22, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_compression_surgery_open_region | open Set Topology Metric | variable {E : Type*} [TopologicalSpace E] {S K : Set E}
omit [TopologicalSpace E] in
theorem attached_height_nonneg (p : Attached S K) : 0 ≤ p.val.2 := by
  rcases p.property with ⟨-, h⟩ | ⟨-, h⟩
  · rw [mem_singleton_iff.mp h]
  · exact h

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.widthSet_zero, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Width.lean:24-31, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_compression_surgery_open_region | open Set Topology Metric | variable {E : Type*} [TopologicalSpace E] {S K : Set E}
theorem widthSet_zero (hSK : S ⊆ K) (p : Attached S K)
    (hp : p ∈ widthSet (ContinuousMap.const S (0 : ℝ))) : p.val.1 ∈ K ∧ p.val.2 = 0 := by
  have ht : p.val.2 = 0 := by
    rcases hp with h | ⟨s, -, h⟩
    · exact h
    · exact le_antisymm h (attached_height_nonneg p)
  refine ⟨?_, ht⟩
  exact p.property.elim (fun h => h.1) (fun h => hSK h.1)

end

section
open Set Topology Metric
variable {E : Type*} [TopologicalSpace E] {S K : Set E}
namespace SideChart

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.SideChart.attachedChart_nonpos, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Width.lean:35-38, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_compression_surgery_open_region | open Set Topology Metric | variable {E : Type*} [TopologicalSpace E] {S K : Set E} | namespace SideChart
theorem attachedChart_nonpos (c : SideChart S K) (z : ℂ) (u : ℝ) (hu : u ≤ 0) :
    c.attachedChart (z, u) = external (c.core z) (-u) (neg_nonneg.mpr hu) := by
  apply Subtype.ext
  exact c.attachFun_nonpos _ hu

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.SideChart.attachedChart_external_iff, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Width.lean:40-64, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_compression_surgery_open_region | open Set Topology Metric | variable {E : Type*} [TopologicalSpace E] {S K : Set E} | namespace SideChart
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
--   where it stands there: namespace Submission.Obl.hs_compression_surgery_open_region | open Set Topology Metric | variable {E : Type*} [TopologicalSpace E] {S K : Set E} | namespace SideChart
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
end

section
open Set Topology Metric

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.slide3, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Slide.lean:9-9, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_compression_surgery_open_region | open Set Topology Metric | open hs_grid_relative_finite_position (scalarSlide scalarSlide_strictMono scalarSlide_surjOn)
noncomputable def slide3 (b u : ℝ) : ℝ := 3 * scalarSlide b (u / 3)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.slide3_eq, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Slide.lean:11-15, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_compression_surgery_open_region | open Set Topology Metric | open hs_grid_relative_finite_position (scalarSlide scalarSlide_strictMono scalarSlide_surjOn)
theorem slide3_eq (b u : ℝ) : slide3 b u = u + b * (3 - |u|) := by
  unfold slide3 scalarSlide
  rw [abs_div]
  norm_num
  ring

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.strictMono_slide3, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Slide.lean:17-20, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_compression_surgery_open_region | open Set Topology Metric | open hs_grid_relative_finite_position (scalarSlide scalarSlide_strictMono scalarSlide_surjOn)
theorem strictMono_slide3 {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) : StrictMono (slide3 b) := by
  intro u v huv
  exact mul_lt_mul_of_pos_left
    (scalarSlide_strictMono hb0 hb1 (div_lt_div_of_pos_right huv (by norm_num))) (by norm_num)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.slide3_lower, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Slide.lean:22-22, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_compression_surgery_open_region | open Set Topology Metric | open hs_grid_relative_finite_position (scalarSlide scalarSlide_strictMono scalarSlide_surjOn)
theorem slide3_lower (b : ℝ) : slide3 b (-3) = -3 := by simp [slide3_eq]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.slide3_upper, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Slide.lean:23-23, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_compression_surgery_open_region | open Set Topology Metric | open hs_grid_relative_finite_position (scalarSlide scalarSlide_strictMono scalarSlide_surjOn)
theorem slide3_upper (b : ℝ) : slide3 b 3 = 3 := by simp [slide3_eq]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.slide3_zero, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Slide.lean:24-24, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_compression_surgery_open_region | open Set Topology Metric | open hs_grid_relative_finite_position (scalarSlide scalarSlide_strictMono scalarSlide_surjOn)
theorem slide3_zero (u : ℝ) : slide3 0 u = u := by simp [slide3_eq]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.slide3_mem, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Slide.lean:26-30, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_compression_surgery_open_region | open Set Topology Metric | open hs_grid_relative_finite_position (scalarSlide scalarSlide_strictMono scalarSlide_surjOn)
theorem slide3_mem {b u : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) (hu : u ∈ Icc (-3 : ℝ) 3) :
    slide3 b u ∈ Icc (-3 : ℝ) 3 := by
  have h := (strictMono_slide3 hb0 hb1).monotone
  exact ⟨by simpa only [slide3_lower] using h hu.1,
    by simpa only [slide3_upper] using h hu.2⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.surjOn_slide3, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Slide.lean:32-40, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_compression_surgery_open_region | open Set Topology Metric | open hs_grid_relative_finite_position (scalarSlide scalarSlide_strictMono scalarSlide_surjOn)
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
--   where it stands there: namespace Submission.Obl.hs_compression_surgery_open_region | open Set Topology Metric | open hs_grid_relative_finite_position (scalarSlide scalarSlide_strictMono scalarSlide_surjOn)
noncomputable def peelCoefficient (a b : ℝ) : ℝ := a * b / (3 - a)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.peelCoefficient_bounds, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Slide.lean:44-49, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_compression_surgery_open_region | open Set Topology Metric | open hs_grid_relative_finite_position (scalarSlide scalarSlide_strictMono scalarSlide_surjOn)
theorem peelCoefficient_bounds {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) : 0 ≤ peelCoefficient a b ∧ peelCoefficient a b < 1 := by
  have hpos : 0 < 3 - a := by linarith [ha.2]
  refine ⟨div_nonneg (mul_nonneg ha.1 hb.1) hpos.le, (div_lt_one hpos).2 ?_⟩
  have hmul : a * b ≤ a := by nlinarith [mul_nonneg ha.1 (sub_nonneg.mpr hb.2)]
  linarith [ha.2]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.slide3_peel_boundary, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Slide.lean:51-56, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_compression_surgery_open_region | open Set Topology Metric | open hs_grid_relative_finite_position (scalarSlide scalarSlide_strictMono scalarSlide_surjOn)
theorem slide3_peel_boundary {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    slide3 (peelCoefficient a b) (-a) = -((1 - b) * a) := by
  rw [slide3_eq, abs_neg, abs_of_nonneg ha.1]
  unfold peelCoefficient
  rw [div_mul_cancel₀ _ (show 3 - a ≠ 0 by linarith [ha.2])]
  ring

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.block, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Slide.lean:58-58, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_compression_surgery_open_region | open Set Topology Metric | open hs_grid_relative_finite_position (scalarSlide scalarSlide_strictMono scalarSlide_surjOn)
def block : Set (ℂ × ℝ) := closedBall (0 : ℂ) 2 ×ˢ Icc (-3 : ℝ) 3

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.isCompact_block, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Slide.lean:60-60, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_compression_surgery_open_region | open Set Topology Metric | open hs_grid_relative_finite_position (scalarSlide scalarSlide_strictMono scalarSlide_surjOn)
theorem isCompact_block : IsCompact block := (isCompact_closedBall _ _).prod isCompact_Icc

end

section
open Set Topology Metric
variable {E : Type*} [TopologicalSpace E] {S K : Set E}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_compression_surgery_open_region.exists_block_slide, obligation o191, Submission/Obl/hs_compression_surgery_open_region/Slide.lean:64-94, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_compression_surgery_open_region | open Set Topology Metric | open hs_grid_relative_finite_position (scalarSlide scalarSlide_strictMono scalarSlide_surjOn) | variable {E : Type*} [TopologicalSpace E] {S K : Set E}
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

end

end Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.Filling.CollarPatching
