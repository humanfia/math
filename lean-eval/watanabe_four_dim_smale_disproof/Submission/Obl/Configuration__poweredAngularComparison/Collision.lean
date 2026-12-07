import Submission.Obl.Configuration__poweredAngularComparison.Boundary

namespace Submission.Obl.Configuration__poweredAngularComparison

open Submission.Lib TetrahedronIntegral TetrahedronDegree DiskAngular
open Submission.Obl.Configuration__existsClutchingPropagator
open Set Filter Topology NormedSpace
open scoped ContDiff

noncomputable section

abbrev Collision := Base × E

def zeroShape (s : Collision) : Shape := (s.1,0,s.2)
def collisionPair (m : Collision × E) : PairChart := (m.1.1,m.2,m.1.2)
def framedVector (p : SmoothLoop) (m : Collision × E) : E := p.frame (m.1.1,m.2) m.1.2
private def insertZero (v : PairChart) : PolarChart := (v.1,v.2.1,0,normalize v.2.2)
private def frameAt (p : SmoothLoop) (v : PairChart) : E := p.frame (v.1,v.2.1) v.2.2

theorem smooth_zeroShape : ContDiff ℝ ∞ zeroShape := by unfold zeroShape; fun_prop
theorem smooth_collisionPair : ContDiff ℝ ∞ collisionPair := by unfold collisionPair; fun_prop

private theorem smooth_frameAt (p : SmoothLoop) : ContDiff ℝ ∞ (frameAt p) :=
  (p.smooth_frame.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).clm_apply
    (contDiff_snd.comp contDiff_snd)
private theorem smooth_insertZero {z : PairChart} (hn : z.2.2 ≠ 0) : ContDiffAt ℝ ∞ insertZero z := by
  exact contDiffAt_fst.prodMk ((contDiff_fst.comp contDiff_snd).contDiffAt.prodMk
    (contDiffAt_const.prodMk ((smooth_normalize hn).comp (f := fun y : PairChart ↦ y.2.2) z
      (contDiff_snd.comp contDiff_snd).contDiffAt)))

private theorem collision_trace (p : SmoothLoop) (η : ThreeForm PolarChart) (β : ThreeForm E)
    {m : Collision × E} (hn : m.1.2 ≠ 0)
    (h : pull insertZero η (collisionPair m) = pull (frameAt p) β (collisionPair m)) :
    pull (liftShape zeroShape) (pull modelPolar η) m = pull (framedVector p) β m := by
  have hf := smooth_collisionPair.differentiable (by simp) m
  rw [pull_compose _ ((smooth_liftShape smooth_zeroShape).differentiable (by simp) _)
    ((smooth_modelPolar (z := liftShape zeroShape m) hn).differentiableAt (by simp)),
    show modelPolar ∘ liftShape zeroShape = insertZero ∘ collisionPair from rfl,
    ← pull_compose _ hf ((smooth_insertZero (z := collisionPair m) hn).differentiableAt (by simp))]
  change (pull insertZero η (collisionPair m)).compContinuousLinearMap _ = _
  rw [h]
  exact pull_compose _ hf ((smooth_frameAt p).differentiable (by simp) _)

def collisionFace {p : SmoothLoop} (G : DirectionMap p) (w : Propagator p) : AngularFace Collision G w where
  domain := square ×ˢ {u : E | u ≠ 0}
  unique := ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)).prod isOpen_ne.uniqueDiffOn
  shape := zeroShape
  smooth := smooth_zeroShape
  admissible := fun _ h ↦ ⟨h.1,le_rfl,h.2⟩
  dir := framedVector p
  regular m h := ⟨((smooth_frameAt p).comp smooth_collisionPair).contDiffAt,
    fun he ↦ h.2 (frame_injective p h.1 _ (he.trans (map_zero _).symm))⟩
  angular m h := collision_trace p _ _ h.2 (collision_angularPullback G (z := collisionPair m) h.1 h.2)
  propagator m h := collision_trace p _ _ h.2 (w.collision _ h.1 h.2)
  local_values m h := by
    change NormedSpace.normalize (framedSecant p m.1.1 (m.2 + (0/2 : ℝ) • _) (0/2) _) = _
    rw [zero_div,zero_smul,add_zero,framedSecant_collision p h.1]
    change NormedSpace.normalize (p.frame (m.1.1,m.2) (‖m.1.2‖⁻¹ • m.1.2)) = _
    rw [map_smul,normalize_smul_of_pos (inv_pos.mpr (norm_pos_iff.mpr h.2))]
    rfl
  exterior_values := Or.inl fun _ _ ↦ by change (0:ℝ)<5; norm_num

end
end Submission.Obl.Configuration__poweredAngularComparison
