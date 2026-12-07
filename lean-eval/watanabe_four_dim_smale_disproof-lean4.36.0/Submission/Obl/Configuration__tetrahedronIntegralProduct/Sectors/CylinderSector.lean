-- Adapted from o003/x0008, a23e34a, Submission/Obl/Disk__nontrivialFundamentalGroup/CylinderSector.lean.
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.FaceScales
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.CollisionPullback
import Submission.Lib.ClutchingCylinder

/-!
# Explicit sector pullbacks on the clutching cylinder

The regularized polar map retains the homotopy coordinate and records one
smooth nonzero vector for each oriented chord. Its value, ambient derivative
and tangential pullbacks are available on collision faces.
-/

namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors

open Submission.Lib.TetrahedronIntegral Submission.Lib.ClutchingCylinder
open NormedSpace Set Filter Topology
open scoped ContDiff

noncomputable section

variable {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]

structure CylinderSector (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] where
  projection : ℝ
  order : Equiv.Perm (Fin 4)
  ranks : Equiv.Perm (Fin 3)
  time : P → ℝ
  base : P → Base
  center : P → E
  ratios : P → Fin 3 → ℝ
  coords : P → Fin 3 → Fin 3 → ℝ
  smooth_time : ContDiff ℝ ∞ time
  smooth_base : ContDiff ℝ ∞ base
  smooth_center : ContDiff ℝ ∞ center
  smooth_ratios : ∀ l, ContDiff ℝ ∞ (fun x ↦ ratios x l)
  smooth_coords : ∀ l j, ContDiff ℝ ∞ (fun x ↦ coords x l j)

namespace CylinderSector

variable (s : CylinderSector P)

def valid (x : P) : Prop := s.time x ∈ Icc 0 1 ∧ s.base x ∈ square ∧ ∀ l, 0 ≤ s.ratios x l

def point (i : Fin 4) (x : P) : E :=
  sectorPosition s.projection s.ranks (s.center x) (s.ratios x) (s.coords x) (s.order.symm i)

def scale {i j : Fin 4} (h : i ≠ j) (x : P) : ℝ :=
  sectorScale s.ranks (s.ratios x) (chordGap s.ranks (s.order.symm.injective.ne h))

def vector {i j : Fin 4} (h : i ≠ j) (x : P) : E :=
  chordVector s.projection s.ranks (s.ratios x) (s.coords x) (s.order.symm.injective.ne h)

theorem smooth_point (i : Fin 4) : ContDiff ℝ ∞ (s.point i) :=
  contDiff_sectorPosition _ _ s.smooth_center s.smooth_ratios s.smooth_coords _

theorem smooth_scale {i j : Fin 4} (h : i ≠ j) : ContDiff ℝ ∞ (s.scale h) :=
  contDiff_sectorScale _ s.smooth_ratios _

theorem smooth_vector {i j : Fin 4} (h : i ≠ j) : ContDiff ℝ ∞ (s.vector h) :=
  contDiff_chordVector _ _ s.smooth_ratios s.smooth_coords _

theorem chord {i j : Fin 4} (h : i ≠ j) (x : P) :
    s.point j x - s.point i x = s.scale h x • s.vector h x := chordVector_factor _ _ _ _ _ _

theorem vector_ne {i j : Fin 4} (h : i ≠ j) {x : P} (hx : s.valid x) : s.vector h x ≠ 0 :=
  chordVector_ne_zero _ _ hx.2.2 _ _

theorem scale_nonneg {i j : Fin 4} (h : i ≠ j) {x : P} (hx : s.valid x) : 0 ≤ s.scale h x :=
  sectorScale_nonneg _ hx.2.2 _

theorem scale_pos {i j : Fin 4} (h : i ≠ j) {x : P} (hx : s.valid x) (hsep : s.point i x ≠ s.point j x) :
    0 < s.scale h x := by
  refine (s.scale_nonneg h hx).lt_of_ne fun hz ↦ hsep ?_
  have he := s.chord h x
  rw [← hz,zero_smul,sub_eq_zero] at he
  exact he.symm

/-- Ordinary pair and polar chart with the homotopy coordinate retained. -/
def pair (i j : Fin 4) (x : P) : ℝ × PairChart := (s.time x,s.base x,s.point i x,s.point j x)

def polar {i j : Fin 4} (h : i ≠ j) (x : P) : ℝ × PolarChart :=
  (s.time x, factoredPolar s.base (s.point i) (s.scale h) (s.vector h) x)

def edge (A : ThreeForm (ℝ × PolarChart)) {i j : Fin 4} (h : i ≠ j) : ThreeForm P := pull (s.polar h) A

theorem smooth_pair (i j : Fin 4) : ContDiff ℝ ∞ (s.pair i j) :=
  s.smooth_time.prodMk (s.smooth_base.prodMk ((s.smooth_point i).prodMk (s.smooth_point j)))

theorem smoothAt_polar {i j : Fin 4} (h : i ≠ j) {x : P} (hx : s.valid x) : ContDiffAt ℝ ∞ (s.polar h) x :=
  s.smooth_time.contDiffAt.prodMk (smooth_factoredPolar s.smooth_base.contDiffAt (s.smooth_point i).contDiffAt
    (s.smooth_scale h).contDiffAt (s.smooth_vector h).contDiffAt (s.vector_ne h hx))

variable {p q : SmoothLoop} {u : Propagator p} {v : Propagator q} {H : SmoothFamily p q}

theorem smoothAt_edge (w : Extension H u v) {i j : Fin 4} (h : i ≠ j) {x : P} (hx : s.valid x) :
    ContDiffAt ℝ ∞ (s.edge w.form h) x :=
  smoothAt_pull (s.smoothAt_polar h hx) (w.smooth _ hx.1 _ hx.2.1
    (mul_nonneg (s.scale_nonneg h hx) (norm_nonneg _)) (norm_normalize_eq_one_iff.mpr (s.vector_ne h hx)))

private def ordinaryPolar (y : ℝ × PairChart) : ℝ × PolarChart := (y.1,pairToPolar y.2)

theorem edge_eq_pair (A : ThreeForm (ℝ × PolarChart)) {i j : Fin 4} (h : i ≠ j) {x : P}
    (hx : s.valid x) (hsep : s.point i x ≠ s.point j x) :
    s.edge A h x = pull (s.pair i j) (pairForm A) x := by
  have hpos := s.scale_pos h hx hsep
  have hp : ContDiffAt ℝ ∞ ordinaryPolar (s.pair i j x) :=
    contDiffAt_fst.prodMk ((smooth_pairToPolar (sub_ne_zero.mpr hsep.symm)).comp _ contDiffAt_snd)
  change pull (s.polar h) A x = pull (s.pair i j) (pull ordinaryPolar A) x
  rw [pull_comp_at A ((s.smooth_pair i j).differentiable (by simp) _) (hp.differentiableAt (by simp))]
  apply pull_congr_nhds
  filter_upwards [(s.smooth_scale h).continuous.continuousAt.eventually_const_lt hpos] with y hy
  simp [Function.comp_apply,polar,ordinaryPolar,pairToPolar,factoredPolar,pair,s.chord h y,
    norm_smul,Real.norm_eq_abs,abs_of_pos hy,normalize_smul_of_pos hy]

/-- Pullback along a face parametrization at a noncolliding pair. The
other vertices on that face are allowed to coincide. -/
theorem edge_trace_separated (A : ThreeForm (ℝ × PolarChart)) {i j : Fin 4} (h : i ≠ j)
    {g : Q → P} {x : Q} (hg : DifferentiableAt ℝ g x) (hx : s.valid (g x))
    (hsep : s.point i (g x) ≠ s.point j (g x)) :
    pull g (s.edge A h) x = pull (s.pair i j ∘ g) (pairForm A) x := by
  have he := s.edge_eq_pair A h hx hsep
  change (s.edge A h (g x)).compContinuousLinearMap (fderiv ℝ g x) = _
  rw [he]
  exact pull_comp_at _ hg ((s.smooth_pair i j).differentiable (by simp) _)

/-- On a collision face the tangential edge form is exactly the normalized
angular pullback of the framed rescaled chord, including all parameters. -/
theorem edge_trace_collapsed (w : Extension H u v) {i j : Fin 4} (h : i ≠ j)
    {g : Q → P} {x : Q} (hg : DifferentiableAt ℝ g x) (hx : s.valid (g x))
    (hface : ∀ y, s.scale h (g y) = 0) :
    pull g (s.edge w.form h) x = pull (fun y ↦
      (H.slice (s.time (g y))).frame (s.base (g y), s.point i (g y)) (s.vector h (g y)))
      Submission.Lib.DiskAngular.normalizedAngular x := by
  let F (y : Q) : ℝ × PairChart := (s.time (g y),s.base (g y),s.point i (g y),s.vector h (g y))
  let ins (z : ℝ × PairChart) : ℝ × PolarChart := (z.1,z.2.1,z.2.2.1,0,normalize z.2.2.2)
  let frame (z : ℝ × PairChart) := (H.slice z.1).frame (z.2.1,z.2.2.1) z.2.2.2
  have hF : DifferentiableAt ℝ F x := ((s.smooth_time.prodMk (s.smooth_base.prodMk
    ((s.smooth_point i).prodMk (s.smooth_vector h)))).differentiable (by simp) _).comp x hg
  have hn : (F x).2.2.2 ≠ 0 := s.vector_ne h hx
  have hv : ContDiffAt ℝ ∞ (fun z : ℝ × PairChart ↦ z.2.2.2) (F x) := by fun_prop
  have hnorm := (contDiffAt_norm ℝ hn).comp (F x) hv
  have hdir : ContDiffAt ℝ ∞ (fun z : ℝ × PairChart ↦ normalize z.2.2.2) (F x) :=
    (hnorm.inv (norm_ne_zero_iff.mpr hn)).smul hv
  have hins : ContDiffAt ℝ ∞ ins (F x) :=
    contDiffAt_fst.prodMk ((contDiffAt_fst.comp _ contDiffAt_snd).prodMk
      ((contDiffAt_fst.comp _ (contDiffAt_snd.comp _ contDiffAt_snd)).prodMk (contDiffAt_const.prodMk hdir)))
  have hinput : ContDiff ℝ ∞ (fun z : ℝ × PairChart ↦ (z.1,z.2.1,z.2.2.1)) := by fun_prop
  have hv' : ContDiff ℝ ∞ (fun z : ℝ × PairChart ↦ z.2.2.2) := by fun_prop
  have hf : ContDiff ℝ ∞ frame := (H.smooth_frame.comp hinput).clm_apply hv'
  have he : s.polar h ∘ g = ins ∘ F := by
    funext y
    simp [polar,factoredPolar,ins,F,hface]
  have ht : pull ins w.form (F x) = pull frame Submission.Lib.DiskAngular.normalizedAngular (F x) :=
    w.collision _ hx.1 hx.2.1 hn
  change pull g (pull (s.polar h) w.form) x = _
  rw [pull_comp_at _ hg ((s.smoothAt_polar h hx).differentiableAt (by simp)),he,
    ← pull_comp_at _ hF (hins.differentiableAt (by simp))]
  change (pull ins w.form (F x)).compContinuousLinearMap (fderiv ℝ F x) = _
  rw [ht]
  exact pull_comp_at _ hF (hf.differentiable (by simp) _)

end CylinderSector

end

end Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors
