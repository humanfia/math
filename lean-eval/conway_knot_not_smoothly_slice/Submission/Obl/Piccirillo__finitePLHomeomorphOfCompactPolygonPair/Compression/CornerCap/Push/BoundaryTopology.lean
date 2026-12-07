-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerCap/Push/BoundaryTopology.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Auxiliary.PuncturedSurfacePeripheralPresentation
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Auxiliary.SurfaceFillingGraphExtension
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Auxiliary.SurfaceHomotopicCirclesCutRegion
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.Region

noncomputable section

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push
section

open Set Metric Topology
open PuncturedSurfacePeripheralPresentation

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.diskEdge, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/BoundaryTopology.lean:13-15, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Metric Topology | open hs_punctured_surface_peripheral_presentation
/-- The image of the parameter circle, retaining the given parametrization. -/
def diskEdge {Y : Type*} [TopologicalSpace Y] (g : C(Disk, Y)) : Set Y :=
  g '' diskBoundarySet

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.isCompact_diskEdge, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/BoundaryTopology.lean:17-19, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Metric Topology | open hs_punctured_surface_peripheral_presentation
theorem isCompact_diskEdge {Y : Type*} [TopologicalSpace Y] (g : C(Disk, Y)) :
    IsCompact (diskEdge g) :=
  isCompact_diskBoundarySet.image g.continuous

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.diskEdge_eq_circle_range, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/BoundaryTopology.lean:21-28, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Metric Topology | open hs_punctured_surface_peripheral_presentation
theorem diskEdge_eq_circle_range {Y : Type*} [TopologicalSpace Y] (g : C(Disk, Y)) :
    diskEdge g = range (g.comp diskBoundaryInclusion) := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨z, mem_sphere_zero_iff_norm.mpr hz⟩, rfl⟩
  · rintro ⟨z, rfl⟩
    exact ⟨diskBoundaryInclusion z, Circle.norm_coe z, rfl⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.exists_edge_isolating_neighborhood, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/BoundaryTopology.lean:30-64, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Metric Topology | open hs_punctured_surface_peripheral_presentation
/-- An embedded parameter circle in a one-manifold is isolated from the rest
of that one-manifold by an ambient open neighborhood. -/
theorem exists_edge_isolating_neighborhood
    {Y : Type*} [TopologicalSpace Y] {C : Set Y} [ChartedSpace ℝ C]
    (g : C(Disk, Y)) (hg : Function.Injective g) (hC : diskEdge g ⊆ C) :
    ∃ U : Set Y, IsOpen U ∧ diskEdge g ⊆ U ∧
      ∀ y ∈ U, y ∈ C ↔ y ∈ diskEdge g := by
  letI := SurfaceHomotopicCirclesCutRegion.realChartedCircle
  let c : C(Circle, C) :=
    ⟨fun z => ⟨g (diskBoundaryInclusion z),
      hC ⟨diskBoundaryInclusion z, Circle.norm_coe z, rfl⟩⟩,
      (g.continuous.comp diskBoundaryInclusion.continuous).subtype_mk _⟩
  have hi : Function.Injective c := by
    intro z w h
    exact Subtype.ext (congrArg (fun u : Disk => (u : ℂ))
      (hg (congrArg Subtype.val h)))
  have ho : IsOpen (range c) :=
    (SurfaceHomotopicCirclesCutRegion.isOpenMap_of_real_charted_injective
      c c.continuous hi).isOpen_range
  obtain ⟨U, hU, heq⟩ := isOpen_induced_iff.mp ho
  have hUc (y : C) : (y : Y) ∈ U ↔ y ∈ range c := by
    change y ∈ (Subtype.val : C → Y) ⁻¹' U ↔ _
    rw [heq]
  refine ⟨U, hU, ?_, ?_⟩
  · intro y hy
    rw [diskEdge_eq_circle_range] at hy
    obtain ⟨z, rfl⟩ := hy
    exact (hUc (c z)).mpr (mem_range_self z)
  · intro y hy
    constructor
    · intro hc
      obtain ⟨z, hz⟩ := (hUc ⟨y, hc⟩).mp hy
      rw [diskEdge_eq_circle_range]
      exact ⟨z, congrArg Subtype.val hz⟩
    · exact fun hy => hC hy

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.exists_edge_collar_radius, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/BoundaryTopology.lean:66-87, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Metric Topology | open hs_punctured_surface_peripheral_presentation
/-- An open neighborhood of the disk edge contains a whole parameter collar. -/
theorem exists_edge_collar_radius
    {Y : Type*} [TopologicalSpace Y] (g : C(Disk, Y))
    {U : Set Y} (hU : IsOpen U) (hKU : diskEdge g ⊆ U) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ z : Disk, r < ‖(z : ℂ)‖ → g z ∈ U := by
  let A : Set Disk := (g ⁻¹' U)ᶜ
  have hA : IsCompact A := (hU.preimage g.continuous).isClosed_compl.isCompact
  have hp (z : Disk) (hz : z ∈ A) : 0 < 1 - ‖(z : ℂ)‖ := by
    have hn := mem_closedBall_zero_iff.mp z.property
    have hne : ‖(z : ℂ)‖ ≠ 1 := fun he => hz (hKU ⟨z, he, rfl⟩)
    exact sub_pos.mpr (lt_of_le_of_ne hn hne)
  obtain ⟨δ, hδ, hbound⟩ := hA.exists_forall_le'
    (continuous_const.sub (continuous_norm.comp continuous_subtype_val)).continuousOn hp
  let r : ℝ := max (1 / 2) (1 - δ / 2)
  refine ⟨r, lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    max_lt (by norm_num) (by linarith), ?_⟩
  intro z hz
  by_contra hn
  have hb := hbound z hn
  change δ ≤ 1 - ‖(z : ℂ)‖ at hb
  have hr : 1 - δ / 2 ≤ r := le_max_right _ _
  linarith

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.isConnected_complex_open_annulus, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/BoundaryTopology.lean:89-111, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Metric Topology | open hs_punctured_surface_peripheral_presentation
/-- Transfer the accepted connected-annulus lemma to the complex disk. -/
theorem isConnected_complex_open_annulus {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    IsConnected {z : Disk | r < ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ < 1} := by
  let j := Complex.orthonormalBasisOneI.repr
  let f : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → Disk :=
    fun z => ⟨j.symm z, mem_closedBall_zero_iff.mpr
      (by rw [j.symm.norm_map]; exact mem_closedBall_zero_iff.mp z.property)⟩
  have hf : Continuous f := (j.symm.continuous.comp continuous_subtype_val).subtype_mk _
  have heq : f '' {z | r < ‖(z : EuclideanSpace ℝ (Fin 2))‖ ∧
      ‖(z : EuclideanSpace ℝ (Fin 2))‖ < 1} =
      {z : Disk | r < ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ < 1} := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      simpa only [Set.mem_setOf_eq, f, j.symm.norm_map] using hw
    · intro hz
      refine ⟨⟨j z, mem_closedBall_zero_iff.mpr ?_⟩, ?_, ?_⟩
      · rw [j.norm_map]; exact mem_closedBall_zero_iff.mp z.property
      · simpa only [Set.mem_setOf_eq, j.norm_map] using hz
      · exact Subtype.ext (j.symm_apply_apply z)
  rw [← heq]
  exact (SurfaceFillingGraphExtension.isConnected_open_annulus hr hr1 le_rfl).image
    f hf.continuousOn

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.exists_one_sided_edge_neighborhood, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/BoundaryTopology.lean:113-181, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Metric Topology | open hs_punctured_surface_peripheral_presentation
/-- The disk chooses one face near its edge. No smoothness of the disk
parametrization is used. -/
theorem exists_one_sided_edge_neighborhood
    {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {a b : Y → ℝ} (ha : Continuous a) (hb : Continuous b)
    [ChartedSpace ℝ {y : Y | a y = 0 ∧ b y = 0}]
    (g : C(Disk, Y)) (hg : Function.Injective g)
    (hB : ∀ z, max (a (g z)) (b (g z)) = 0)
    (hK : ∀ z : Disk, ‖(z : ℂ)‖ = 1 → a (g z) = 0 ∧ b (g z) = 0) :
    ∃ (s : ℝ) (U : Set Y), (s = 1 ∨ s = -1) ∧ IsOpen U ∧ diskEdge g ⊆ U ∧
      (∀ y ∈ U, (a y = 0 ∧ b y = 0) ↔ y ∈ diskEdge g) ∧
      ∀ z : Disk, g z ∈ U → ‖(z : ℂ)‖ < 1 → 0 < s * (a (g z) - b (g z)) := by
  obtain ⟨V, hV, hKV, hVC⟩ := exists_edge_isolating_neighborhood
    (C := {y : Y | a y = 0 ∧ b y = 0}) g hg (by
      rintro y ⟨z, hz, rfl⟩
      exact hK z hz)
  obtain ⟨r, hr, hr1, hnear⟩ := exists_edge_collar_radius g hV hKV
  let A : Set Disk := {z | r < ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ < 1}
  have hAc : IsConnected A := isConnected_complex_open_annulus hr.le hr1
  let f : Disk → ℝ := fun z => a (g z) - b (g z)
  have hfc : Continuous f := (ha.comp g.continuous).sub (hb.comp g.continuous)
  have hnz (z : Disk) (hz : z ∈ A) : f z ≠ 0 := by
    intro he
    have hab : a (g z) = b (g z) := sub_eq_zero.mp he
    have hb0 : b (g z) = 0 := by simpa only [hab, max_self] using hB z
    obtain ⟨w, hw, hwz⟩ := (hVC (g z) (hnear z hz.1)).mp ⟨hab.trans hb0, hb0⟩
    have : w = z := hg hwz
    subst w
    exact hz.2.ne hw
  obtain ⟨z₀, hz₀⟩ := hAc.nonempty
  have hsign : ∀ z ∈ A, 0 < f z₀ * f z := by
    intro z hz
    by_contra h
    have hle : f z₀ * f z ≤ 0 := le_of_not_gt h
    have hc : ContinuousOn (fun w => f z₀ * f w) A :=
      (continuous_const.mul hfc).continuousOn
    obtain ⟨w, hw, he⟩ := hAc.isPreconnected.intermediate_value hz hz₀ hc
      ⟨hle, mul_self_nonneg _⟩
    exact (mul_ne_zero (hnz z₀ hz₀) (hnz w hw)) he
  obtain ⟨s, hs, hsa⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ z ∈ A, 0 < s * f z := by
    rcases lt_or_gt_of_ne (hnz z₀ hz₀) with hn | hp
    · refine ⟨-1, Or.inr rfl, fun z hz => ?_⟩
      have hzneg : f z < 0 := (mul_pos_iff.mp (hsign z hz)).resolve_left (by
        rintro ⟨h, -⟩; linarith)
        |>.2
      simpa only [neg_one_mul] using neg_pos.mpr hzneg
    · refine ⟨1, Or.inl rfl, fun z hz => ?_⟩
      simpa only [one_mul] using (pos_of_mul_pos_right (hsign z hz) hp.le)
  let L : Set Y := g '' {z : Disk | ‖(z : ℂ)‖ ≤ r}
  have hL : IsCompact L :=
    (isClosed_le (continuous_norm.comp continuous_subtype_val) continuous_const).isCompact.image
      g.continuous
  refine ⟨s, V \ L, hs, hV.sdiff hL.isClosed, ?_,
    fun y hy => hVC y hy.1, ?_⟩
  · intro y hy
    refine ⟨hKV hy, ?_⟩
    rintro ⟨z, hz, hzy⟩
    obtain ⟨w, hw, hwy⟩ := hy
    have hzw := hg (hzy.trans hwy.symm)
    subst z
    change ‖(w : ℂ)‖ ≤ r at hz
    rw [hw] at hz
    exact hr1.not_ge hz
  · intro z hz hz1
    apply hsa z
    refine ⟨?_, hz1⟩
    by_contra hn
    exact hz.2 ⟨z, le_of_not_gt hn, rfl⟩

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push
