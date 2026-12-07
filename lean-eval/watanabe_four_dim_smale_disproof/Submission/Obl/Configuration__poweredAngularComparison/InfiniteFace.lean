import Submission.Obl.Configuration__poweredAngularComparison.FacePin

namespace Submission.Obl.Configuration__poweredAngularComparison.GapSector

open Set Filter Topology NormedSpace
open Submission.Lib TetrahedronIntegral AngularPairBoundary DiskGraphCalculus CubicalGraphStokes
open Submission.Obl.Configuration__existsClutchingPropagator
open scoped ContDiff

noncomputable section

variable {p : SmoothLoop} {A : ThreeForm (ℝ × PolarChart)} {K : ThreeForm (ℝ × E)} {O : Order}
    (F : EdgeExtensions O A)

private theorem far_pinned (H : SmoothExterior p A K) {k : Fin 16} {z : Z} (hz : z ∈ closedBox 3)
    (hs : Simple k (scales z)) (e : Fin 6) (hp : pole O (edgeLeft e).succ z ∨ pole O (edgeRight e).succ z) :
    pull (pin k) (F.edge e) z =
      angular K (pinnedTime k) (farVector p O z (edgeLeft e).succ (edgeRight e).succ ∘ pin k) z := by
  have hv := smooth_farVector p O z (edgeLeft e).succ (edgeRight e).succ
  have hn := farVector_ne p O hz (source_ne_target (.inl e)) hp
  have he : F.edge e (pin k z) =
      angular K clock (farVector p O z (edgeLeft e).succ (edgeRight e).succ) (pin k z) := by
    rw [pin_fixed hs.1]
    exact F.far H hz e hp
  rw [pull_eq_of_value (pin k) he]
  apply pull_movingAngle K ((smooth_pin k).differentiable (by simp) _) smooth_clock.contDiffAt
  · rwa [pin_fixed hs.1]
  · rwa [pin_fixed hs.1]

def vertexChord (V : Fin 4 → Z → E) (i j : Fin 4) (z : Z) := V j z - V i z

theorem infinite_outer_edge (H : SmoothExterior p A K) {k : Fin 16} {z : Z} (hz : z ∈ closedBox 3)
    (hs : Simple k (scales z)) (hk : (O.rank none).val ≤ k.val) (e : Fin 6)
    (he : ¬small O k (edgeLeft e).succ (edgeRight e).succ) :
    pull (pin k) (F.edge e) z =
      angular K (pinnedTime k) (vertexChord (upperVertex O k) (edgeLeft e) (edgeRight e)) z := by
  have hden := (denominator_face O hs _ _).mpr ⟨hk,he⟩
  have hp : pole O (edgeLeft e).succ z ∨ pole O (edgeRight e).succ z := by
    by_contra! h
    exact den_finite_anchored O h.1 h.2 hden
  rw [far_pinned F H hz hs e hp]
  apply movingAngle_eq
  filter_upwards [simple_near hs] with y hy
  change normalize (farVector p O z _ _ (pin k y)) = normalize (highPos O k _ _ - highPos O k _ _)
  rw [farVector,(denominator_face O hy _ _).mpr ⟨hk,he⟩,zero_smul,add_zero,
    highPos_sub O hy he,normalize_smul_of_pos (cutScale_pos O hy _ _)]

theorem infinite_inner_edge (H : SmoothExterior p A K) {k : Fin 16} {z : Z} (hz : z ∈ closedBox 3)
    (hs : Simple k (scales z)) (e : Fin 6) (he : small O k (edgeLeft e).succ (edgeRight e).succ)
    (hi : pole O (edgeLeft e).succ z) (hj : pole O (edgeRight e).succ z) :
    pull (pin k) (F.edge e) z =
      angular K (pinnedTime k) (vertexChord (lowerVertex O k) (edgeLeft e) (edgeRight e)) z := by
  rw [far_pinned F H hz hs e (Or.inl hi)]
  apply movingAngle_eq
  filter_upwards [simple_near hs] with y hy
  change normalize (farVector p O z _ _ (pin k y)) = normalize (lowPos O k _ _ - lowPos O k _ _)
  simp only [farVector,localShift,show denominator O 0 _ (scales z) = 0 from hi,
    show denominator O 0 _ (scales z) = 0 from hj,ite_true,sub_self,smul_zero,add_zero,
    lowPos_sub O hy he,normalize_smul_of_pos (cutScale_pos O hy _ _)]

end
end Submission.Obl.Configuration__poweredAngularComparison.GapSector
