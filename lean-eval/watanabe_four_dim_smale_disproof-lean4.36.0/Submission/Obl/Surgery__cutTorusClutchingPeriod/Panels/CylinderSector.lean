import Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.FaceScales
import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CollisionPullback
import Submission.Lib.ClutchingCylinder
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.CylinderSector

/- Adapted from this LOT tree, o003, x0008 at d9c9e16, CylinderSector.lean. -/

/-!
# Explicit sector pullbacks on the clutching cylinder

The regularized polar map retains the homotopy coordinate and records one
smooth nonzero vector for each oriented chord. Its value, ambient derivative
and tangential pullbacks are available on collision faces.
-/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels

open Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors
open Submission.Lib.TetrahedronIntegral Submission.Lib.ClutchingCylinder
open NormedSpace Set Filter Topology
open scoped ContDiff

noncomputable section

variable {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]

abbrev CylinderSector := Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.CylinderSector

def PolarFormSmooth (A : ThreeForm (ℝ × PolarChart)) : Prop :=
  ∀ a ∈ Icc (0 : ℝ) 1, ∀ z : PolarChart, z.1 ∈ square → 0 ≤ z.2.2.1 →
    ‖z.2.2.2‖ = 1 → ContDiffAt ℝ ∞ A (a,z)

def PairFormSymmetric (A : ThreeForm (ℝ × PolarChart)) : Prop :=
  ∀ z : ℝ × PairChart, z.1 ∈ Icc 0 1 → z.2.1 ∈ square → z.2.2.1 ≠ z.2.2.2 →
    pull (fun y : ℝ × PairChart ↦ (y.1,y.2.1,y.2.2.swap)) (pairForm A) z = pairForm A z

namespace CylinderSector

open Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.CylinderSector (polar)

variable (s : CylinderSector P)

theorem points_separated {i j : Fin 4} (h : i ≠ j) {x : P}
    (hx : s.valid x) (hr : ∀ l, 0 < s.ratios x l) : s.point i x ≠ s.point j x := by
  intro he
  have hch := s.chord h x
  rw [he,sub_self] at hch
  exact (smul_ne_zero (sectorScale_pos _ hr _).ne' (s.vector_ne h hx)) hch.symm

theorem smoothAt_edge_of_regular {A : ThreeForm (ℝ × PolarChart)} (hA : PolarFormSmooth A) {i j : Fin 4} (h : i ≠ j) {x : P} (hx : s.valid x) :
    ContDiffAt ℝ ∞ (s.edge A h) x :=
  smoothAt_pull (s.smoothAt_polar h hx) (hA _ hx.1 _ hx.2.1
    (mul_nonneg (s.scale_nonneg h hx) (norm_nonneg _)) (norm_normalize_eq_one_iff.mpr (s.vector_ne h hx)))

def collisionData {i j : Fin 4} (h : i ≠ j) (y : P) : ℝ × PairChart :=
  (s.time y,s.base y,s.point i y,s.vector h y)

def collisionInsert (z : ℝ × PairChart) : ℝ × PolarChart :=
  (z.1,z.2.1,z.2.2.1,0,normalize z.2.2.2)

theorem smooth_collisionData {i j : Fin 4} (h : i ≠ j) : ContDiff ℝ ∞ (s.collisionData h) :=
  s.smooth_time.prodMk (s.smooth_base.prodMk ((s.smooth_point i).prodMk (s.smooth_vector h)))

theorem smoothAt_collisionInsert {z : ℝ × PairChart} (hn : z.2.2.2 ≠ 0) :
    ContDiffAt ℝ ∞ collisionInsert z := by
  have hv : ContDiffAt ℝ ∞ (fun z : ℝ × PairChart ↦ z.2.2.2) z := by fun_prop
  have hnorm := (contDiffAt_norm ℝ hn).comp z hv
  have hdir : ContDiffAt ℝ ∞ (fun z : ℝ × PairChart ↦ normalize z.2.2.2) z :=
    (hnorm.inv (norm_ne_zero_iff.mpr hn)).smul hv
  exact contDiffAt_fst.prodMk ((contDiffAt_fst.comp _ contDiffAt_snd).prodMk
    ((contDiffAt_fst.comp _ (contDiffAt_snd.comp _ contDiffAt_snd)).prodMk (contDiffAt_const.prodMk hdir)))

/-- On a face where the chord scale vanishes identically, the tangential
edge is the pullback along the universal collision inclusion. -/
theorem edge_trace_collision_pull (A : ThreeForm (ℝ × PolarChart)) {i j : Fin 4} (h : i ≠ j)
    {g : Q → P} {x : Q} (hg : DifferentiableAt ℝ g x) (hx : s.valid (g x))
    (hface : ∀ y, s.scale h (g y) = 0) :
    pull g (s.edge A h) x = pull (s.collisionData h ∘ g) (pull collisionInsert A) x := by
  let F := s.collisionData h ∘ g
  have hins := smoothAt_collisionInsert (z := F x) (s.vector_ne h hx)
  have he : s.polar h ∘ g = collisionInsert ∘ F := by
    funext y
    simp [polar,factoredPolar,collisionInsert,collisionData,F,hface]
  have hF : DifferentiableAt ℝ F x := ((s.smooth_collisionData h).differentiable (by simp) _).comp x hg
  calc
    pull g (s.edge A h) x = pull (s.polar h ∘ g) A x :=
      pull_comp_at A hg ((s.smoothAt_polar h hx).differentiableAt (by simp))
    _ = pull (collisionInsert ∘ F) A x := congrArg (fun f ↦ pull f A x) he
    _ = pull F (pull collisionInsert A) x := (pull_comp_at A hF (hins.differentiableAt (by simp))).symm

end CylinderSector

end

end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels
