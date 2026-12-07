import Submission.Obl.Configuration__poweredAngularComparison.AngularRank
import Submission.Obl.Configuration__poweredAngularComparison.FiniteFace
import Submission.Obl.Configuration__poweredAngularComparison.InfiniteFace

namespace Submission.Obl.Configuration__poweredAngularComparison.GapSector

open Set Filter Topology NormedSpace
open Submission.Lib TetrahedronIntegral AngularPairBoundary DiskGraphCalculus CubicalGraphStokes
open Submission.Obl.Configuration__existsClutchingPropagator
open scoped ContDiff

noncomputable section

variable {p : SmoothLoop} {A : ThreeForm (ℝ × PolarChart)} {K : ThreeForm (ℝ × E)} {O : Order}
    (F : EdgeExtensions O A)

private theorem edge_ne (e : Fin 6) : edgeLeft e ≠ edgeRight e := fun h ↦
  source_ne_target (Sum.inl e) (congrArg Fin.succ h)

private theorem pinned_base_mem {k : Fin 16} {z : Z} (hz : z ∈ closedBox 3) (hs : Simple k (scales z)) :
    pinnedBase k z ∈ square := by
  change base (pin k z) ∈ square
  rw [pin_fixed hs.1]
  exact base_mem hz

theorem finite_single_cluster (H : Traces p A K) {k : Fin 16} {z : Z} (hz : z ∈ closedBox 3)
    (hs : Simple k (scales z)) (hk : k.val < (O.rank none).val)
    (hall : ∀ i j : Fin 4, small O k i.succ j.succ) :
    numberedEdgeWedge finProdFinEquiv (fun e ↦ pull (pin k) (F.edge e) z) = 0 := by
  let M (y : Z) := p.frame (pinnedBase k y,upperVertex O k 0 y)
  let V (i : Fin 4) (y : Z) := M y (lowerVertex O k i y)
  have hM : ContDiffAt ℝ ∞ M z := p.smooth_frame.contDiffAt.comp z
    ((smooth_base.comp (smooth_pin k)).contDiffAt.prodMk (smooth_upperVertex O hs 0))
  have hV (i : Fin 4) : ContDiffAt ℝ ∞ (V i) z := hM.clm_apply (smooth_lowerVertex O hs i)
  have hI : Function.Injective (M z) := frame_injective p (pinned_base_mem hz hs) _
  have h (e : Fin 6) : pull (pin k) (F.edge e) z =
      angular K (pinnedTime k) (vertexChord V (edgeLeft e) (edgeRight e)) z := by
    rw [finite_inner_edge F H hz hs hk e (hall _ _)]
    have he : framedLower p O k (edgeLeft e) (edgeRight e) = vertexChord V (edgeLeft e) (edgeRight e) := by
      funext y
      unfold framedLower vertexChord
      rw [upperVertex_eq O (hall 0 (edgeLeft e)),map_sub]
    rw [he]
  rw [funext h]
  exact angular_chords_zero K (smooth_clock.comp (smooth_pin k)).contDiffAt hV
    (fun e ↦ hI.ne (lowerVertex_ne O (edge_ne e) (hall _ _) hs))

private theorem outer_pair_symm (H : Traces p A K) {k : Fin 16} {z : Z} (hz : z ∈ closedBox 3)
    (hs : Simple k (scales z)) (a b : Fin 4) (hb : ¬small O k a.succ b.succ) :
    pull (upperPair O k b a) (ClutchingCylinder.pairForm A) z =
      pull (upperPair O k a b) (ClutchingCylinder.pairForm A) z := by
  have hab : a ≠ b := by rintro rfl; exact hb (small_refl O k a.succ)
  have ht : pinnedTime k z ∈ Icc 0 1 := by
    change clock (pin k z) ∈ Icc 0 1
    rw [pin_fixed hs.1]
    exact (closedBox_mem hz).1 0
  have hflip : pull pairFlip (ClutchingCylinder.pairForm A) (upperPair O k a b z) =
      ClutchingCylinder.pairForm A (upperPair O k a b z) :=
    H.symmetric _ ht (pinned_base_mem hz hs) (upperVertex_ne O hab hb hs).symm
  change pull (pairFlip ∘ upperPair O k a b) _ z = _
  rw [← pull_compose _ ((smooth_upperPair O hs a b).differentiableAt (by simp)) (smooth_pairFlip.differentiable (by simp) _)]
  exact pull_eq_of_value _ hflip

theorem finite_proper_cluster (H : Traces p A K) {k : Fin 16} {z : Z} (hz : z ∈ closedBox 3)
    (hs : Simple k (scales z)) (hk : k.val < (O.rank none).val) {i j l : Fin 4}
    (hij : i ≠ j) (hc : small O k i.succ j.succ) (ho : ¬small O k i.succ l.succ) :
    numberedEdgeWedge finProdFinEquiv (fun e ↦ pull (pin k) (F.edge e) z) = 0 := by
  apply repeated_outer_zero O k _ (fun a b ↦ pull (upperPair O k a b) (ClutchingCylinder.pairForm A) z) hij hc ho
    (finite_outer_edge F H.toSmoothExterior hz hs hk) (outer_pair_symm H hz hs)
  have he : upperPair O k j l = upperPair O k i l := by unfold upperPair; rw [upperVertex_eq O hc]
  rw [he]

theorem infinite_face_zero (H : Traces p A K) {k : Fin 16} {z : Z} (hz : z ∈ closedBox 3)
    (hs : Simple k (scales z)) (hk : (O.rank none).val ≤ k.val) :
    numberedEdgeWedge finProdFinEquiv (fun e ↦ pull (pin k) (F.edge e) z) = 0 := by
  have ht := (smooth_clock.comp (smooth_pin k)).contDiffAt (x := z)
  rcases cluster_cases O k with hall | hsep | ⟨i,j,l,hij,hc,ho⟩
  · have hp := all_poles_of_cluster O hs hk hall
    have h (e : Fin 6) := infinite_inner_edge F H.toSmoothExterior hz hs e (hall _ _) (hp _) (hp _)
    rw [funext h]
    exact angular_chords_zero K ht (smooth_lowerVertex O hs) (fun e ↦ lowerVertex_ne O (edge_ne e) (hall _ _) hs)
  · have h (e : Fin 6) := infinite_outer_edge F H.toSmoothExterior hz hs hk e (hsep _ _ (edge_ne e))
    rw [funext h]
    exact angular_chords_zero K ht (smooth_upperVertex O hs) (fun e ↦ upperVertex_ne O (edge_ne e) (hsep _ _ (edge_ne e)) hs)
  · apply repeated_outer_zero O k _
      (fun a b ↦ angular K (pinnedTime k) (vertexChord (upperVertex O k) a b) z) hij hc ho
      (infinite_outer_edge F H.toSmoothExterior hz hs hk)
    · intro a b _
      have he : vertexChord (upperVertex O k) b a = fun y ↦ -vertexChord (upperVertex O k) a b y := by
        funext y
        simp only [vertexChord,neg_sub]
      rw [he,movingAngle_neg]
    · have he : vertexChord (upperVertex O k) i l = vertexChord (upperVertex O k) j l := by
        funext y
        change upperVertex O k l y - upperVertex O k i y = upperVertex O k l y - upperVertex O k j y
        rw [upperVertex_eq O hc]
      rw [he]

theorem simple_face_zero {O : OrderedGapStokes.Order} (F : EdgeExtensions (chartOrder O) A) (H : Traces p A K)
    {k : Fin 16} {z : Z} (hz : z ∈ closedBox 3) (hs : Simple k (scales z)) (hk : OrderedGapStokes.singularFace O k) :
    numberedEdgeWedge finProdFinEquiv (fun e ↦ pull (pin k) (F.edge e) z) = 0 := by
  by_cases hinf : ((chartOrder O).rank none).val ≤ k.val
  · exact infinite_face_zero F H hz hs hinf
  have hf := lt_of_not_ge hinf
  rcases hk with h | ⟨i,j,hij,hcross⟩
  · exact (hinf h).elim
  have h := small_of_crosses (chartOrder O) (i := i.succ) (j := j.succ) hcross
  rcases cluster_cases (chartOrder O) k with hall | hsep | ⟨a,b,l,hab,hc,ho⟩
  · exact finite_single_cluster F H hz hs hf hall
  · exact (hsep i j hij h).elim
  · exact finite_proper_cluster F H hz hs hf hab hc ho

end
end Submission.Obl.Configuration__poweredAngularComparison.GapSector
