import Submission.Lib.SurfaceDiskChart.FiniteChart
import Submission.Lib.SurfaceDiskChart.DiskMotion

/-! # One smooth disk containing a finite set in a connected surface region -/

noncomputable section
namespace Submission.Lib.SurfaceDiskChart
namespace FiniteChart

open Set Metric Filter
open scoped Topology Manifold ContDiff

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SurfaceModel M]
  [IsManifold 𝓘(ℝ,SurfaceModel) ∞ M] [T2Space M]

private def shift (c : ℂ) : ℂ ≃ₘ⟮𝓘(ℝ,ℂ),𝓘(ℝ,ℂ)⟯ ℂ where
  toFun := fun z => z-c
  invFun := fun z => z+c
  left_inv := fun _ => sub_add_cancel _ _
  right_inv := fun _ => add_sub_cancel_right _ _
  contMDiff_toFun := (contDiff_id.sub contDiff_const).contMDiff
  contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff

omit [T2Space M] in
theorem chart_disk {U : Set M} (hU : IsOpen U) {p : M} (hp : p ∈ U) :
    ∃ (e : PartialDiffeomorph 𝓘(ℝ,SurfaceModel) 𝓘(ℝ,ℂ) M ℂ ∞) (S : ℝ),
      p ∈ e.source ∧ e p = 0 ∧ 0 < S ∧ closedBall 0 S ⊆ e.target ∧
      MapsTo e.symm (closedBall 0 S) U := by
  let c := complexChart p
  let e := c.trans (shift (c p)).toPartialDiffeomorph
  have he : p ∈ e.source := ⟨mem_complexChart p,mem_univ _⟩
  have he0 : e p = 0 := sub_self _
  let q := e.toOpenPartialHomeomorph
  have hsrc : (0 : ℂ) ∈ q '' (q.source ∩ U) := ⟨p,⟨he,hp⟩,he0⟩
  obtain ⟨S,hS,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ((q.isOpen_image_source_inter hU).mem_nhds hsrc)
  refine ⟨e,S,he,he0,hS,?_,?_⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := hsub hz
    exact q.map_source hx.1
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := hsub hz
    change q.symm (q x) ∈ U
    simpa only [q.left_inv hx.1] using hx.2

theorem local_move (U : Set M) (hU : IsOpen U) (p : M) (hp : p ∈ U) :
    ∀ᶠ y in 𝓝 p, CanMove (E := SurfaceModel) U p y := by
  obtain ⟨e,S,he,he0,hS,hK,hKU⟩ := chart_disk hU hp
  let q := e.toOpenPartialHomeomorph
  have hq : ContinuousAt q p := q.continuousAt he
  have hb : ball (e p) (S/2) ∈ 𝓝 (e p) := ball_mem_nhds _ (half_pos hS)
  filter_upwards [q.open_source.mem_nhds he, hq.preimage_mem_nhds hb] with y hy hy'
  obtain ⟨d,hd,hfix⟩ := local_twist (e p) hS hy'
  have hf (z : ℂ) (hz : z ∉ closedBall (0 : ℂ) S) : d z = z := hfix z (by simpa only [he0] using hz)
  obtain ⟨g,hg,hgid⟩ := transplant e (isCompact_closedBall 0 S) hK d hf
  refine ⟨g,?_,fun z hz => hgid z (fun ⟨u,hu,hu'⟩ => hz (hu' ▸ hKU hu))⟩
  rw [hg p he,hd]
  exact q.left_inv hy

/-- A finite set in a nonempty connected open surface region lies well inside
one smooth coordinate disk whose closure stays in the region. -/
theorem finite_in_disk {U : Set M} (hU : IsOpen U) (hc : IsPreconnected U)
    (hne : U.Nonempty) (P : Finset M) (hP : (P : Set M) ⊆ U) :
    ∃ (e : PartialDiffeomorph 𝓘(ℝ,SurfaceModel) 𝓘(ℝ,ℂ) M ℂ ∞) (R S : ℝ),
      0 < R ∧ R < S ∧ closedBall 0 S ⊆ e.target ∧ MapsTo e.symm (closedBall 0 S) U ∧
      ∀ p ∈ P, p ∈ e.source ∧ ‖e p‖ < R := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨e,S,_,_,hS,hK,hKU⟩ := chart_disk hU hx
  let q := e.toOpenPartialHomeomorph
  let R := S/2
  have hR : 0 < R := half_pos hS
  have hRS : R < S := half_lt_self hS
  let G := q.symm '' ball (0 : ℂ) R
  have hb : ball (0 : ℂ) R ⊆ closedBall 0 S := (ball_subset_ball hRS.le).trans ball_subset_closedBall
  have hG : G ⊆ U := (Set.image_subset_iff.mpr fun _ hz => hKU (hb hz))
  have hgi : G.Infinite := (infinite_of_mem_nhds (0 : ℂ) (ball_mem_nhds _ hR)).image
    (q.symm.injOn.mono (hb.trans hK))
  have hd : 1 < Module.rank ℝ SurfaceModel := by norm_num [SurfaceModel,rank_fin_fun]
  obtain ⟨d,hg,hdf⟩ := gather_finite hd hU hc hG hgi P hP local_move
  let k := d.toPartialDiffeomorph.trans e
  refine ⟨k,R,S,hR,hRS,fun z hz => ⟨hK hz,mem_univ _⟩,?_,?_⟩
  · intro z hz
    change d.symm (q.symm z) ∈ U
    by_contra h
    have hf := hdf (d.symm (q.symm z)) h
    rw [d.apply_symm_apply] at hf
    exact h (hf ▸ hKU hz)
  · intro p hp
    obtain ⟨z,hz,hzp⟩ := hg p hp
    have ht := hK (hb hz)
    refine ⟨⟨mem_univ _,show d p ∈ q.source from hzp ▸ q.map_target ht⟩,?_⟩
    change ‖q (d p)‖ < R
    rw [← hzp,q.right_inv ht]
    exact mem_ball_zero_iff.mp hz

end FiniteChart
end Submission.Lib.SurfaceDiskChart
