import Mathlib
import Submission.Obl.hs304_lie_of_nss.IdentityInterface

/-!
# Extending a smooth identity chart to a Lie-group atlas

Restrict the identity chart to an inversion-stable neighborhood, use its left
translates as an atlas, and prove smooth transitions and smooth group operations.
Adapted from o014 branch x0042, commit 501a9bc, by session x0042.
The input interface was developed by x0058. This version imports the identical
local interface from IdentityInterface; no exponential or Gleason data are assumed.
-/

set_option autoImplicit false
set_option maxHeartbeats 100000

open Set Filter
open scoped Topology Manifold ContDiff

namespace Submission.Obl.hs304_lie_of_nss

abbrev Coord (k : ℕ) := EuclideanSpace ℝ (Fin k)

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {k : ℕ} (c : SmoothIdentityChart G k)

/-- Smooth local multiplication can be used at every point of its natural domain. -/
theorem contDiffAt_mul_coord {u v : Coord k} (hu : u ∈ c.chart.target)
    (hv : v ∈ c.chart.target) (hm : c.chart.symm u * c.chart.symm v ∈ c.chart.source) :
    ContDiffAt ℝ ∞
      (fun p : Coord k × Coord k => c.chart (c.chart.symm p.1 * c.chart.symm p.2)) (u, v) := by
  apply c.mul_smooth.contDiffAt
  have huf : ContinuousAt (fun p : Coord k × Coord k => c.chart.symm p.1) (u, v) :=
    (c.chart.symm.continuousAt hu).comp continuousAt_fst
  have hvf : ContinuousAt (fun p : Coord k × Coord k => c.chart.symm p.2) (u, v) :=
    (c.chart.symm.continuousAt hv).comp continuousAt_snd
  filter_upwards [continuousAt_fst.preimage_mem_nhds (c.chart.open_target.mem_nhds hu),
    continuousAt_snd.preimage_mem_nhds (c.chart.open_target.mem_nhds hv),
    (huf.mul hvf).preimage_mem_nhds (c.chart.open_source.mem_nhds hm)] with p hp1 hp2 hp3
  exact ⟨hp1, hp2, hp3⟩

/-- Smooth local inversion can be used at every point of its natural domain. -/
theorem contDiffAt_inv_coord {u : Coord k} (hu : u ∈ c.chart.target)
    (hi : (c.chart.symm u)⁻¹ ∈ c.chart.source) :
    ContDiffAt ℝ ∞ (fun v : Coord k => c.chart ((c.chart.symm v)⁻¹)) u := by
  apply c.inv_smooth.contDiffAt
  filter_upwards [c.chart.open_target.mem_nhds hu,
    (c.chart.symm.continuousAt hu).inv.preimage_mem_nhds
      (c.chart.open_source.mem_nhds hi)] with v hv1 hv2
  exact ⟨hv1, hv2⟩

omit [IsTopologicalGroup G] in
/-- Only the germ of conjugation at the identity is needed. -/
theorem contDiffAt_conj_coord (a : G) :
    ContDiffAt ℝ ∞ (fun v : Coord k => c.chart (a * c.chart.symm v * a⁻¹)) 0 :=
  c.conj_smooth a

/-- Coordinate changes between left-translated identity charts are smooth wherever
both charts apply, provided the original point and its inverse lie in the chart. -/
theorem contDiffAt_translate_coord (a : G) {u : Coord k}
    (hu : u ∈ c.chart.target) (hi : (c.chart.symm u)⁻¹ ∈ c.chart.source)
    (ha : a * c.chart.symm u ∈ c.chart.source) :
    ContDiffAt ℝ ∞ (fun v : Coord k => c.chart (a * c.chart.symm v)) u := by
  let w := c.chart.symm u
  have hw : w ∈ c.chart.source := c.chart.symm.map_source hu
  have hwi : c.chart (w⁻¹) ∈ c.chart.target := c.chart.map_source hi
  have hwa : c.chart (a * w) ∈ c.chart.target := c.chart.map_source ha
  have hwi_inv : c.chart.symm (c.chart (w⁻¹)) = w⁻¹ := c.chart.left_inv hi
  have hwa_inv : c.chart.symm (c.chart (a * w)) = a * w := c.chart.left_inv ha
  have hF : ContDiffAt ℝ ∞
      (fun v : Coord k => c.chart (w⁻¹ * c.chart.symm v)) u := by
    have hM := contDiffAt_mul_coord c hwi hu (by
      rw [hwi_inv]
      simpa [w] using c.one_mem_source)
    have hc : ContDiffAt ℝ ∞ (fun v : Coord k => (c.chart (w⁻¹), v)) u :=
      contDiffAt_const.prodMk contDiffAt_id
    have hcomp := hM.comp u hc
    simpa only [Function.comp_def, hwi_inv] using hcomp
  have hFu : c.chart (w⁻¹ * c.chart.symm u) = c.chart 1 := by simp [w]
  have hM := contDiffAt_mul_coord c hwa (c.chart.map_source c.one_mem_source)
    (by
      rw [hwa_inv, c.chart.left_inv c.one_mem_source, mul_one]
      exact ha)
  have hc : ContDiffAt ℝ ∞
      (fun v : Coord k => (c.chart (a * w), c.chart (w⁻¹ * c.chart.symm v))) u :=
    contDiffAt_const.prodMk hF
  rw [← hFu] at hM
  have hcomp := hM.comp u hc
  apply hcomp.congr_of_eventuallyEq
  have hcont : ContinuousAt (fun v : Coord k => w⁻¹ * c.chart.symm v) u :=
    continuousAt_const.mul (c.chart.symm.continuousAt hu)
  have hmem : w⁻¹ * c.chart.symm u ∈ c.chart.source := by
    simpa [w] using c.one_mem_source
  filter_upwards [hcont.preimage_mem_nhds (c.chart.open_source.mem_nhds hmem)] with v hv
  simp only [Function.comp_def, hwa_inv, c.chart.left_inv hv]
  simp only [mul_assoc, mul_inv_cancel_left]

/-- An identity chart restricted to the points whose inverse is also in the chart. -/
def symmetricIdentityChart : OpenPartialHomeomorph G (Coord k) :=
  c.chart.restrOpen (Inv.inv ⁻¹' c.chart.source)
    (c.chart.open_source.preimage continuous_inv)

theorem symmetricIdentityChart_source :
    (symmetricIdentityChart c).source = {x | x ∈ c.chart.source ∧ x⁻¹ ∈ c.chart.source} := rfl

theorem symmetricIdentityChart_target :
    (symmetricIdentityChart c).target =
      {v | v ∈ c.chart.target ∧ (c.chart.symm v)⁻¹ ∈ c.chart.source} := rfl

/-- Left translates of the restricted identity chart. -/
def translatedChart (g : G) : OpenPartialHomeomorph G (Coord k) :=
  (Homeomorph.mulLeft g⁻¹).toOpenPartialHomeomorph.trans (symmetricIdentityChart c)

theorem translatedChart_apply (g x : G) :
    translatedChart c g x = c.chart (g⁻¹ * x) := rfl

theorem translatedChart_symm_apply (g : G) (v : Coord k) :
    (translatedChart c g).symm v = g * c.chart.symm v := by
  change g⁻¹⁻¹ * c.chart.symm v = g * c.chart.symm v
  rw [inv_inv]

theorem translatedChart_source (g : G) :
    (translatedChart c g).source =
      {x | g⁻¹ * x ∈ c.chart.source ∧ (g⁻¹ * x)⁻¹ ∈ c.chart.source} := by
  ext x
  simp only [translatedChart, OpenPartialHomeomorph.trans_source,
    Homeomorph.toOpenPartialHomeomorph_source, mem_inter_iff, mem_univ, true_and,
    mem_preimage, Homeomorph.toOpenPartialHomeomorph_apply, Homeomorph.coe_mulLeft,
    symmetricIdentityChart_source, mem_ofPred_eq]

theorem translatedChart_target (g : G) :
    (translatedChart c g).target = (symmetricIdentityChart c).target := by
  simp only [translatedChart, OpenPartialHomeomorph.trans_target,
    Homeomorph.toOpenPartialHomeomorph_target, preimage_univ, inter_univ]

theorem mem_translatedChart_source (g : G) : g ∈ (translatedChart c g).source := by
  rw [translatedChart_source]
  simpa only [mem_ofPred_eq, inv_mul_cancel, inv_one, and_self] using c.one_mem_source

/-- The atlas consisting of left translates of the identity chart. -/
abbrev translatedChartedSpace : ChartedSpace (Coord k) G where
  atlas := range (translatedChart c)
  chartAt := translatedChart c
  mem_chart_source := mem_translatedChart_source c
  chart_mem_atlas := fun g => mem_range_self g

/-- The local group operations give smooth transitions for the translated atlas. -/
theorem translated_isManifold :
    letI := translatedChartedSpace c
    IsManifold (modelWithCornersSelf ℝ (Coord k)) ∞ G := by
  let _ := translatedChartedSpace c
  apply isManifold_of_contDiffOn (modelWithCornersSelf ℝ (Coord k)) ∞ G
  intro e e' he he'
  obtain ⟨g, rfl⟩ := he
  obtain ⟨h, rfl⟩ := he'
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id,
    preimage_id, inter_univ, Function.comp_id, Function.id_comp]
  have hfun : ⇑((translatedChart c g).symm.trans (translatedChart c h)) =
      fun v : Coord k => c.chart ((h⁻¹ * g) * c.chart.symm v) := by
    funext v
    simp only [OpenPartialHomeomorph.trans_apply, translatedChart_apply,
      translatedChart_symm_apply, mul_assoc]
  rw [hfun]
  intro u hu
  change u ∈ (translatedChart c g).target ∧
    (translatedChart c g).symm u ∈ (translatedChart c h).source at hu
  have hut : u ∈ c.chart.target ∧ (c.chart.symm u)⁻¹ ∈ c.chart.source := by
    simpa only [translatedChart_target, symmetricIdentityChart_target, mem_ofPred_eq] using hu.1
  have hau : h⁻¹ * (g * c.chart.symm u) ∈ c.chart.source ∧
      (h⁻¹ * (g * c.chart.symm u))⁻¹ ∈ c.chart.source := by
    simpa only [translatedChart_source, translatedChart_symm_apply, mem_ofPred_eq] using hu.2
  exact (contDiffAt_translate_coord c (h⁻¹ * g) hut.1 hut.2
    (by simpa only [mul_assoc] using hau.1)).contDiffWithinAt

omit [IsTopologicalGroup G] in
theorem zero_mem_chart_target : (0 : Coord k) ∈ c.chart.target := by
  simpa only [c.chart_one] using c.chart.map_source c.one_mem_source

omit [IsTopologicalGroup G] in
theorem chart_symm_zero : c.chart.symm (0 : Coord k) = 1 := by
  rw [← c.chart_one]
  exact c.chart.left_inv c.one_mem_source

/-- The formula for multiplication in charts centered at arbitrary group points. -/
theorem contDiffAt_product_coord (h : G) :
    ContDiffAt ℝ ∞
      (fun p : Coord k × Coord k =>
        c.chart (h⁻¹ * c.chart.symm p.1 * h * c.chart.symm p.2)) (0, 0) := by
  have hz := zero_mem_chart_target c
  have hs := chart_symm_zero c
  have hF : ContDiffAt ℝ ∞
      (fun u : Coord k => c.chart (h⁻¹ * c.chart.symm u * h)) 0 := by
    simpa only [inv_inv] using contDiffAt_conj_coord c h⁻¹
  have hF0 : c.chart (h⁻¹ * c.chart.symm 0 * h) = 0 := by
    simp only [hs, mul_one, inv_mul_cancel, c.chart_one]
  have hM := contDiffAt_mul_coord c hz hz
    (by simpa only [hs, one_mul] using c.one_mem_source)
  have hM' : ContDiffAt ℝ ∞
      (fun p : Coord k × Coord k => c.chart (c.chart.symm p.1 * c.chart.symm p.2))
      (c.chart (h⁻¹ * c.chart.symm 0 * h), 0) := by
    simpa only [hF0] using hM
  have hP : ContDiffAt ℝ ∞
      (fun p : Coord k × Coord k => (c.chart (h⁻¹ * c.chart.symm p.1 * h), p.2)) (0, 0) :=
    (hF.comp (0, 0) contDiffAt_fst).prodMk contDiffAt_snd
  have hcomp := hM'.comp (0, 0) hP
  apply hcomp.congr_of_eventuallyEq
  have hsf : ContinuousAt (fun p : Coord k × Coord k => c.chart.symm p.1) (0, 0) :=
    (c.chart.symm.continuousAt hz).comp_of_eq continuousAt_fst rfl
  have hc : ContinuousAt (fun p : Coord k × Coord k => h⁻¹ * c.chart.symm p.1 * h) (0, 0) :=
    (continuousAt_const.mul hsf).mul continuousAt_const
  have hm : h⁻¹ * c.chart.symm 0 * h ∈ c.chart.source := by
    simpa only [hs, mul_one, inv_mul_cancel] using c.one_mem_source
  filter_upwards [hc.preimage_mem_nhds (c.chart.open_source.mem_nhds hm)] with p hp
  have hp' : h⁻¹ * c.chart.symm p.1 * h ∈ c.chart.source := hp
  have hleft : c.chart.symm (c.chart (h⁻¹ * c.chart.symm p.1 * h)) =
      h⁻¹ * c.chart.symm p.1 * h := c.chart.left_inv hp'
  simp only [Function.comp_def, hleft]

/-- The formula for inversion in charts centered at a point and its inverse. -/
theorem contDiffAt_inverse_coord (g : G) :
    ContDiffAt ℝ ∞ (fun u : Coord k => c.chart (g * (c.chart.symm u)⁻¹ * g⁻¹)) 0 := by
  have hz := zero_mem_chart_target c
  have hs := chart_symm_zero c
  have hI := contDiffAt_inv_coord c hz
    (by simpa only [hs, inv_one] using c.one_mem_source)
  have hI0 : c.chart ((c.chart.symm 0)⁻¹) = 0 := by
    simp only [hs, inv_one, c.chart_one]
  have hC := contDiffAt_conj_coord c g
  have hC' : ContDiffAt ℝ ∞
      (fun v : Coord k => c.chart (g * c.chart.symm v * g⁻¹))
      (c.chart ((c.chart.symm 0)⁻¹)) := by
    simpa only [hI0] using hC
  have hcomp := hC'.comp 0 hI
  apply hcomp.congr_of_eventuallyEq
  have hc := (c.chart.symm.continuousAt hz).inv
  have hi : (c.chart.symm 0)⁻¹ ∈ c.chart.source := by
    simpa only [hs, inv_one] using c.one_mem_source
  filter_upwards [hc.preimage_mem_nhds (c.chart.open_source.mem_nhds hi)] with u hu
  have hu' : (c.chart.symm u)⁻¹ ∈ c.chart.source := hu
  have hleft : c.chart.symm (c.chart ((c.chart.symm u)⁻¹)) = (c.chart.symm u)⁻¹ :=
    c.chart.left_inv hu'
  simp only [Function.comp_def, hleft]

theorem extChartAt_translated_apply (g x : G) :
    letI := translatedChartedSpace c
    extChartAt (modelWithCornersSelf ℝ (Coord k)) g x = c.chart (g⁻¹ * x) := rfl

theorem extChartAt_translated_symm_apply (g : G) (u : Coord k) :
    letI := translatedChartedSpace c
    (extChartAt (modelWithCornersSelf ℝ (Coord k)) g).symm u = g * c.chart.symm u := by
  exact translatedChart_symm_apply c g u

/-- The translated smooth identity chart makes all group operations smooth. -/
theorem translated_lieGroup :
    letI := translatedChartedSpace c
    LieGroup (modelWithCornersSelf ℝ (Coord k)) ∞ G := by
  let _ := translatedChartedSpace c
  refine
    { toIsManifold := translated_isManifold c
      contMDiff_mul := ?_
      contMDiff_inv := ?_ }
  · intro p
    rw [contMDiffAt_iff]
    refine ⟨continuous_mul.continuousAt, ?_⟩
    have H : ContDiffWithinAt ℝ ∞
        (fun q : Coord k × Coord k =>
          c.chart (p.2⁻¹ * c.chart.symm q.1 * p.2 * c.chart.symm q.2)) univ (0, 0) :=
      (contDiffAt_product_coord c p.2).contDiffWithinAt
    simpa only [extChartAt_prod, PartialEquiv.prod_symm, PartialEquiv.prod_coe,
      Function.comp_def, extChartAt_translated_apply, extChartAt_translated_symm_apply,
      ModelWithCorners.range_prod, modelWithCornersSelf_coe, range_id, univ_prod_univ,
      inv_mul_cancel, c.chart_one, mul_inv_rev, mul_assoc, inv_mul_cancel_left] using H
  · intro g
    rw [contMDiffAt_iff]
    refine ⟨continuous_inv.continuousAt, ?_⟩
    have H : ContDiffWithinAt ℝ ∞
        (fun u : Coord k => c.chart (g * (c.chart.symm u)⁻¹ * g⁻¹)) univ 0 :=
      (contDiffAt_inverse_coord c g).contDiffWithinAt
    simpa only [Function.comp_def, extChartAt_translated_apply, extChartAt_translated_symm_apply,
      modelWithCornersSelf_coe, range_id, inv_mul_cancel, c.chart_one, mul_inv_rev,
      inv_inv, mul_assoc] using H

include c in
/-- A smooth identity chart extends to a compatible global Lie-group atlas. -/
theorem lieGroup_of_smoothIdentityChart :
    ∃ (_ : ChartedSpace (Coord k) G), LieGroup (modelWithCornersSelf ℝ (Coord k)) ∞ G :=
  ⟨translatedChartedSpace c, translated_lieGroup c⟩

end Submission.Obl.hs304_lie_of_nss
