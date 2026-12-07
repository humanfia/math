import Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion.SaddleBox
import Submission.Lib.BranchedCoverSheets.SheetCharts

namespace Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion

open Submission.Lib.RibbonSurface Submission.Lib.RibbonImmersion Submission.Lib.BandedUnlink
open LeanEval.KnotTheory Set Metric Function Filter
open scoped ContDiff Topology

def upperRegion (D : Set Plane) (F : Plane → R3 × ℝ) (c : ℝ) :=
  {x ∈ D | c ≤ (F x).2}

def levelMark (D : Set Plane) (F : Plane → R3 × ℝ) (c : ℝ) :=
  {x ∈ D | (F x).2 = c}

theorem upper_compact {D : Set Plane} (cD : IsCompact D) {F : Plane → R3 × ℝ}
    (sF : ContDiff ℝ ∞ F) (c : ℝ) : IsCompact (upperRegion D F c) :=
  cD.inter_right (isClosed_le continuous_const sF.snd.continuous)

theorem mark_compact {D : Set Plane} (cD : IsCompact D) {F : Plane → R3 × ℝ}
    (sF : ContDiff ℝ ∞ F) (c : ℝ) : IsCompact (levelMark D F c) :=
  cD.inter_right (isClosed_eq sF.snd.continuous continuous_const)

theorem mark_mem_frontier {D : Set Plane} {F : Plane → R3 × ℝ} {c : ℝ} {x : Plane}
    (hm : x ∈ levelMark D F c) (regular : fderiv ℝ (Prod.snd ∘ F) x ≠ 0) :
    x ∈ frontier (upperRegion D F c) := by
  refine ⟨subset_closure ⟨hm.1,hm.2.ge⟩,?_⟩
  intro hi
  apply regular
  apply IsLocalMin.fderiv_eq_zero
  filter_upwards [mem_interior_iff_mem_nhds.mp hi] with y hy
  change (F x).2 ≤ (F y).2
  exact hm.2.trans_le hy.2

theorem frontier_subset_mark {d : ℕ} {F : Plane → R3 × ℝ} (sF : ContDiff ℝ ∞ F)
    (floor : ∀ x ∈ domain d, (F x).2 = 0 ↔ x ∈ rim d) {c : ℝ} (pos : 0 < c) :
    frontier (upperRegion (domain d) F c) ⊆ levelMark (domain d) F c := by
  intro x hx
  have hK := ((upper_compact (Submission.Lib.BranchedCoverSheets.domain_compact d) sF c).isClosed.frontier_subset hx)
  refine ⟨hK.1,hK.2.eq_or_lt.resolve_right ?_ |>.symm⟩
  intro h
  have nearD := Submission.Lib.BranchedCoverSheets.interior_nhds hK.1
    (fun e => (pos.trans h).ne' ((floor x hK.1).mpr e))
  apply hx.2
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [nearD,sF.snd.continuous.continuousAt (Ioi_mem_nhds h)] with y hy hg
  exact ⟨hy,hg.le⟩

/-- A ribbon immersion has only finitely many boundary parameters with a
non-singleton fiber, namely ends of the proper double arcs. -/
theorem finite_bad_feet {K : Set Plane} {g : Plane → R3} (rib : IsRibbon K g) :
    ∃ E : Set Plane, E.Finite ∧ ∀ x ∈ frontier K, x ∈ K → x ∉ E →
      ∀ y ∈ K, g x = g y → x = y := by
  obtain ⟨_,_,n,q,_,_,_,loc,coll⟩ := rib
  let E := range (fun i : Fin n => q true i (1/2,0)) ∪ range (fun i : Fin n => q true i (1/2,1))
  refine ⟨E,(finite_range _).union (finite_range _),?_⟩
  intro x xf xk xe y yk eq
  by_contra ne
  obtain ⟨b,i,t,ht,rfl,_⟩ := (coll x xk y yk ne).mp eq
  have hs : ((1/2,t):Plane) ∈ strip := ⟨⟨by norm_num,by norm_num⟩,ht⟩
  obtain ⟨rfl,ht'⟩ := (loc b i _ hs).2.mp xf
  rcases ht' with ht' | ht'
  · exact xe (Or.inl ⟨i,by rw [show t=0 from ht']⟩)
  · exact xe (Or.inr ⟨i,by rw [show t=1 from ht']⟩)

namespace SaddleBox

variable {D : Set Plane} {F : Plane → R3 × ℝ} {p : Plane} (B : SaddleBox D F p)

/-- The first band parameter runs along the core, the second across it. -/
def bandPoint : Plane → Plane := B.point ∘ Prod.swap

def bandCoord : Plane → Plane := Prod.swap ∘ B.coord

theorem smooth_bandPoint : ContDiff ℝ ∞ B.bandPoint := B.sPoint.comp (contDiff_snd.prodMk contDiff_fst)

theorem smooth_bandCoord : ContDiff ℝ ∞ B.bandCoord := (contDiff_snd.prodMk contDiff_fst).comp B.sCoord

theorem swap_mem {z : Plane} {a : ℝ} (hz : z ∈ closedBall (0:Plane) a) :
    z.swap ∈ closedBall (0:Plane) a := by
  rw [mem_closedBall_zero_iff,Prod.norm_def] at hz ⊢
  change max ‖z.2‖ ‖z.1‖ ≤ a
  rwa [max_comm]

theorem band_inside {z : Plane} (hz : z ∈ closedBall 0 B.size) : B.bandPoint z ∈ B.U :=
  B.maps (swap_mem hz)

theorem band_left {x : Plane} (hx : x ∈ B.U) : B.bandPoint (B.bandCoord x) = x := B.left hx

theorem band_right {z : Plane} (hz : z ∈ closedBall 0 B.size) : B.bandCoord (B.bandPoint z) = z :=
  congrArg Prod.swap (B.right (swap_mem hz))

theorem band_inj : InjOn B.bandPoint (closedBall 0 B.size) :=
  fun _ hx _ hy e => (B.band_right hx).symm.trans ((congrArg B.bandCoord e).trans (B.band_right hy))

theorem band_regular {z : Plane} (hz : z ∈ ball 0 B.size) :
    Injective (fderiv ℝ B.bandPoint z) := by
  apply (Submission.Obl.Piccirillo__sliceOfTraceEmbedding.regularAt_of_leftInverse
    B.smooth_bandPoint.contDiffAt (B.smooth_bandCoord.differentiable (by decide) _) ?_).inj
  filter_upwards [isOpen_ball.mem_nhds hz] with y hy using B.band_right (ball_subset_closedBall hy)

theorem band_height {z : Plane} (hz : z ∈ closedBall 0 B.size) :
    (F (B.bandPoint z)).2 = (F p).2 + (z.1^2-z.2^2) := by
  rw [B.equation _ (B.band_inside hz)]
  have eq := B.right (swap_mem hz)
  change (F p).2 + saddleHeight (B.coord (B.point z.swap)) = _
  rw [eq]
  rfl

theorem band_projection {z : Plane} (hz : z ∈ ball 0 B.size) (sF : ContDiff ℝ ∞ F) :
    Injective (fderiv ℝ ((Prod.fst ∘ F) ∘ B.bandPoint) z) := by
  rw [fderiv_comp (g := Prod.fst ∘ F) z (sF.fst.differentiable (by decide) _) (B.smooth_bandPoint.differentiable (by decide) _)]
  exact (B.patch.immersion _ (B.inPatch (B.band_inside (ball_subset_closedBall hz)))).comp (B.band_regular hz)

theorem band_space_inj : InjOn ((Prod.fst ∘ F) ∘ B.bandPoint) (closedBall 0 B.size) :=
  B.patch.embedded.comp B.band_inj (fun _ hz => B.inPatch (B.band_inside hz))

end SaddleBox
end Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion
