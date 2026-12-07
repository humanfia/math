-- Adapted from this LOT tree, o154/9d7b3c7 at 9d7b3c7, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/BoundedShell.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.CompactMeshBand
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.MeasuredShell

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

open Set Filter Geometry Metric LeanEval.KnotTheory
open scoped Topology Classical

namespace ShellPointChart

/-- The plane and half-plane charts both exclude ambient interior. -/
theorem not_interior {S : Set R3} {y : R3} {b : Bool} (chart : ShellPointChart S y b) :
    y ∉ interior S := by
  obtain ⟨e,e0,near⟩ := chart
  intro iny
  have t : Tendsto e (𝓝 0) (𝓝 y) := e0 ▸ e.continuous.tendsto 0
  have flat : ∀ᶠ z : SurfaceFrame in 𝓝 0, z.2 = 0 :=
    (near.and (t.eventually (mem_interior_iff_mem_nhds.mp iny))).mono fun z hz => (hz.1.mp hz.2).1
  have c : Continuous (fun s : ℝ => ((0 : ℝ × ℝ),s)) := continuous_const.prodMk continuous_id
  have eq : ∀ᶠ s : ℝ in 𝓝 0, s = (0:ℝ) := (c.tendsto 0).eventually flat
  obtain ⟨s,hs,es⟩ := eq.exists_gt
  exact hs.ne' es

/-- Membership in the physical surface may be replaced by any equal set
germ at the surface point. -/
theorem congr {S S' : Set R3} {y : R3} {b : Bool} (chart : ShellPointChart S y b)
    (eq : ∀ᶠ x in 𝓝 y, x ∈ S ↔ x ∈ S') : ShellPointChart S' y b := by
  obtain ⟨e,e0,near⟩ := chart
  have t : Tendsto e (𝓝 0) (𝓝 y) := e0 ▸ e.continuous.tendsto 0
  refine ⟨e,e0,?_⟩
  filter_upwards [near,t.eventually eq] with z hz he using he.symm.trans hz

end ShellPointChart

/-- Restrict the coarse complex to a compact polyhedral band before counting
its faces. The resulting complex is at most two-dimensional everywhere. Its
entire inner shell still has the same plane and marked half-plane germs. -/
theorem MeasurableShell.restrict_band_in_surface {h : R3 ≃ₜ R3} (S : MeasurableShell h)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ T : MeasurableShell h, T.width ≤ δ ∧ (∀ s ∈ T.mesh.faces, s.card ≤ 3) ∧
      T.mesh.space ⊆ S.mesh.space ∧ (∀ y ∈ T.mesh.space, h.symm y ∈ radialShell S.width) ∧
      ∀ y ∈ T.boundary.space, h.symm y ∈ range axialPoint ∧ 0 < ‖h.symm y‖ := by
  obtain ⟨B⟩ := restrict_radial_mesh h S.mesh S.boundary S.finite S.subcomplex S.bounds.1
  let d := min δ (S.width/2)
  have dp : 0 < d := lt_min hδ (half_pos S.bounds.1)
  have dhalf : d ≤ S.width/2 := min_le_right .. 
  have ds : d < S.width := dhalf.trans_lt (half_lt_self S.bounds.1)
  have cov {x : R3} (hx : x ∈ radialShell d) : h x ∈ interior B.P :=
    B.covers (mem_image_of_mem h (radialShell_mono dhalf hx))
  have outer {y : R3} (hy : y ∈ B.P) : h.symm y ∈ radialShell S.width := by
    obtain ⟨x,hx,rfl⟩ := B.inside hy
    rw [h.symm_apply_apply]
    exact ⟨hx.1.le,hx.2.le⟩
  have j {x : R3} (hx : x ∈ radialShell d) : h x ∈ B.polar.space ↔ h x ∈ S.boundary.space := by
    rw [B.polar_space,mem_inter_iff,and_iff_left (interior_subset (cov hx))]
  let T : MeasurableShell h := {
    width := d
    bounds := ⟨dp,ds.trans S.bounds.2⟩
    mesh := B.surface
    boundary := B.polar
    finite := B.finite
    subcomplex := B.polar_le
    identifies := fun x hx => (j hx).trans (S.identifies x (radialShell_mono ds.le hx))
    regular := by
      intro y hy hs
      obtain ⟨x,rfl⟩ := h.surjective y
      rw [h.symm_apply_apply] at hs
      have p := cov hs
      have orig := S.regular (h x) ((B.space ▸ hy).1) (by rw [h.symm_apply_apply]; exact radialShell_mono ds.le hs)
      have changeMark : decide (h x ∈ B.polar.space) = decide (h x ∈ S.boundary.space) :=
        decide_eq_decide.mpr (j hs)
      rw [changeMark]
      apply orig.congr
      filter_upwards [mem_interior_iff_mem_nhds.mp p] with y yp
      rw [B.space,mem_inter_iff,and_iff_left yp]
    radius := S.radius
    continuous := S.continuous
    formulas := S.formulas
    agrees := S.agrees.mono (image_mono (inter_subset_inter_left _ (radialShell_mono ds.le))) }
  have polar {y : R3} (hy : y ∈ B.polar.space) : h.symm y ∈ range axialPoint ∧ 0 < ‖h.symm y‖ := by
    rw [B.polar_space] at hy
    have hys := outer hy.2
    refine ⟨(S.identifies _ hys).mp (by simpa only [h.apply_symm_apply] using hy.1),?_⟩
    exact (sub_pos.mpr S.bounds.2).trans_le hys.1
  refine ⟨T,min_le_left ..,?_,fun y hy => (B.space ▸ hy).1,fun y hy => outer ((B.space ▸ hy).2),fun _ hy => polar hy⟩
  intro s hs
  by_contra! big
  have ai := B.surface.indep hs
  have card : s.card = 4 := by
    have dim := Submodule.finrank_le (vectorSpan ℝ (range ((↑) : s → R3)))
    have upper := ai.card_le_finrank_succ
    simp only [Fintype.card_coe] at upper
    rw [show Module.finrank ℝ R3 = 3 by simp [R3]] at dim
    omega
  have setEq : range ((↑) : s → R3) = (s : Set R3) := by ext z; simp
  have span := ai.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [card,R3])
  rw [setEq] at span
  obtain ⟨y,inside⟩ := interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr span
  have old : B.surface.space ⊆ S.mesh.space := by rw [B.space]; exact inter_subset_left
  have member := B.surface.convexHull_subset_space hs (interior_subset inside)
  have chart := S.regular y (old member) (outer ((B.space ▸ member).2))
  exact chart.not_interior (interior_mono ((B.surface.convexHull_subset_space hs).trans old) inside)

theorem MeasurableShell.restrict_band {h : R3 ≃ₜ R3} (S : MeasurableShell h)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ T : MeasurableShell h, T.width ≤ δ ∧ (∀ s ∈ T.mesh.faces, s.card ≤ 3) ∧
      ∀ y ∈ T.mesh.space, h.symm y ∈ radialShell S.width := by
  obtain ⟨T,ht,dim,_,outer,_⟩ := S.restrict_band_in_surface hδ
  exact ⟨T,ht,dim,outer⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
