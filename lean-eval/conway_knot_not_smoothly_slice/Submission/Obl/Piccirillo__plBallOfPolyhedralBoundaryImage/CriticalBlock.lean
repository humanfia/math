-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/CriticalBlock.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.GaugeChart
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.PolytopeGauge
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.EnclosingTetrahedron

open Set Filter Geometry LeanEval.KnotTheory
open Submission.Lib.PolyhedralPairs
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open scoped Topology
namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Radial

open ConvexPolytope

private theorem upper_half_ball (b : AffineBasis (Fin 4) ℝ R3) (hb : (0:R3) ∈ interior (solid b)) :
    ∃ e : solid b ≃ₜ (solid b ∩ {x : R3 | 0 ≤ x 2} : Set R3), ChartFormulas e ∧ ChartFormulas e.symm := by
  classical
  let l : R3 →ₗ[ℝ] ℝ := (EuclideanSpace.proj (2:Fin 3)).toLinearMap
  let F := insert l.toAffineMap (Finset.univ.image b.coord)
  have he : halfspaces F = solid b ∩ {x : R3 | 0 ≤ x 2} := by
    ext x
    rw [solid,b.convexHull_eq_nonneg_coord]
    simp only [halfspaces,F,mem_ofPred_eq,Finset.mem_insert,Finset.mem_image,Finset.mem_univ,true_and,
      forall_eq_or_imp,forall_exists_index,forall_apply_eq_imp_iff,mem_inter_iff]
    tauto
  let u : R3 := WithLp.toLp 2 ![0,0,1]
  have hnear : ∀ᶠ (t : ℝ) in 𝓝 0, t • u ∈ interior (solid b) := by
    have cont : Continuous (fun t : ℝ => t • u) := continuous_id.smul continuous_const
    exact cont.continuousAt (isOpen_interior.mem_nhds (show (0:ℝ) • u ∈ interior (solid b) from by simpa only [zero_smul] using hb))
  obtain ⟨t,ht,hinside⟩ := hnear.exists_gt
  have hstrict (φ) (hφ : φ ∈ F) : 0 < φ (t • u) := by
    rcases Finset.mem_insert.mp hφ with rfl | hm
    · change 0 < t*1
      rwa [mul_one]
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hm
    exact (b.interior_convexHull ▸ hinside : t • u ∈ {x | ∀ j, 0 < b.coord j x}) i
  have hc : IsCompact (halfspaces F) := he ▸ ((finite_range b).isCompact_convexHull ℝ).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj 2).continuous)
  obtain ⟨e,ef,ei⟩ := ball_chart b F (t • u) hstrict hc
  let E := Homeomorph.setCongr he
  have hE : ChartFormulas E := .of_ambient Formulas.id (fun _ => rfl)
  have hI : ChartFormulas E.symm := .of_ambient Formulas.id (fun _ => rfl)
  exact ⟨e.trans E,ef.trans hE,hI.trans ei⟩

/-- One ambient PL change of coordinates simultaneously identifies the whole
convex block and both sides of its central polyhedral surface. -/
theorem ambient_conical_block (p : R3) (W : Finset ConvexPolytope.Wall) (hW : IsCompact (body W))
    (g : R3 ≃ₜ R3) (hg : AffineCharts g) (g0 : g 0 = 0)
    (hom : ∀ t : ℝ, 0 ≤ t → ∀ x, g (t • x) = t • g x) :
    ∃ (b : AffineBasis (Fin 4) ℝ R3) (E : R3 ≃ₜ R3), (0:R3) ∈ interior (solid b) ∧ AffineCharts E ∧
      ∀ x, (E x-p ∈ body W ↔ x ∈ solid b) ∧ (0 ≤ g (E x-p) 2 ↔ 0 ≤ x 2) ∧
        (g (E x-p) 2 ≤ 0 ↔ x 2 ≤ 0) := by
  obtain ⟨b,hb'⟩ := compact_inside_tetrahedron (isCompact_singleton (x := (0:R3)))
  have hb := hb' (mem_singleton (0:R3))
  let f (x : R3) := gauge (body W) (g.symm x)
  have cf : Continuous f := (continuous_gauge (body_convex W) (body_nhds W)).comp g.symm.continuous
  have ff : Formulas f := (body_gauge_formulas W hW).comp hg.backward
  have fhom (t : ℝ) (ht : 0 ≤ t) (x : R3) : f (t • x) = t * f x := by
    have he : g.symm (t • x) = t • g.symm x := g.injective (by rw [g.apply_symm_apply,hom t ht,g.apply_symm_apply])
    change gauge (body W) (g.symm (t • x)) = _
    rw [he,gauge_smul_of_nonneg ht,smul_eq_mul]
  have hp (x : R3) (hx : x ≠ 0) : 0 < f x := gauge_positive hW (body_nhds W)
    (fun hn => hx ((g.apply_symm_apply x).symm.trans ((congrArg g hn).trans g0)))
  let l : R3 →ₗ[ℝ] ℝ := (EuclideanSpace.proj (2:Fin 3)).toLinearMap
  obtain ⟨h,hh,he,hphase,hneg⟩ := match_gauge b hb l cf ff fhom hp
  let a := AffineEquiv.constVAdd ℝ R3 p
  let j := a.toContinuousAffineEquiv.toHomeomorph
  let E := (h.trans g.symm).trans j
  have hj : AffineCharts j := ⟨Formulas.affine a.toAffineMap,Formulas.affine a.symm.toAffineMap⟩
  have hE := (hh.trans hg.symm).trans hj
  have htest (x : R3) : g.symm (h x) ∈ body W ↔ x ∈ solid b := by
    have hd : IsCompact (solid b) := (finite_range b).isCompact_convexHull ℝ
    have hv : Convex ℝ (solid b) := convex_convexHull ℝ _
    rw [← hW.isClosed.closure_eq,← gauge_le_one_iff_mem_closure (body_convex W) (body_nhds W),
      ← hd.isClosed.closure_eq,← gauge_le_one_iff_mem_closure hv (mem_interior_iff_mem_nhds.mp hb)]
    exact (he x) ▸ Iff.rfl
  have sub (x : R3) : E x - p = g.symm (h x) := by
    change p + g.symm (h x) - p = _
    abel
  refine ⟨b,E,hb,hE,fun x => ?_⟩
  rw [sub,g.apply_symm_apply]
  exact ⟨htest x,hphase x,hneg x⟩

/-- Intersect a halfspace in homogeneous PL coordinates with an arbitrary
compact convex polytope containing the center strictly. The intersection is
a PL ball, even when its intersection with the coordinate plane folds across
several facets of the polytope. -/
theorem chart_conical_block (p : R3) (W : Finset ConvexPolytope.Wall) (hW : IsCompact (body W))
    (g : R3 ≃ₜ R3) (hg : AffineCharts g) (g0 : g 0 = 0)
    (hom : ∀ t : ℝ, 0 ≤ t → ∀ x, g (t • x) = t • g x) {P : Set R3}
    (hP : ∀ x ∈ body W, x+p ∈ P ↔ 0 ≤ g x 2) :
    ∃ (b : AffineBasis (Fin 4) ℝ R3) (e : solid b ≃ₜ (P ∩ {x | x-p ∈ body W} : Set R3)),
      ChartFormulas e ∧ ChartFormulas e.symm := by
  obtain ⟨b,E,hb,hE,hpair⟩ := ambient_conical_block p W hW g hg g0 hom
  let H := solid b ∩ {x : R3 | 0 ≤ x 2}
  let V := P ∩ {x : R3 | x-p ∈ body W}
  have him : E '' H = V := by
    ext y
    obtain ⟨x,rfl⟩ := E.surjective y
    rw [E.injective.mem_set_image]
    change x ∈ solid b ∧ 0 ≤ x 2 ↔ E x ∈ P ∧ E x-p ∈ body W
    constructor
    · rintro ⟨hx,hs⟩
      have hwb := (hpair x).1.mpr hx
      exact ⟨by simpa only [sub_add_cancel] using (hP _ hwb).mpr ((hpair x).2.1.mpr hs),hwb⟩
    · rintro ⟨hp',hwb⟩
      exact ⟨(hpair x).1.mp hwb,(hpair x).2.1.mp ((hP _ hwb).mp (by simpa only [sub_add_cancel] using hp'))⟩
  let res := (E.image H).trans (Homeomorph.setCongr him)
  have hf : ChartFormulas res := .of_ambient hE.forward (fun _ => rfl)
  have hi : ChartFormulas res.symm := .of_ambient hE.backward (fun _ => rfl)
  obtain ⟨q,qf,qi⟩ := upper_half_ball b hb
  exact ⟨b,q.trans res,qf.trans hf,hi.trans qi⟩

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Radial
