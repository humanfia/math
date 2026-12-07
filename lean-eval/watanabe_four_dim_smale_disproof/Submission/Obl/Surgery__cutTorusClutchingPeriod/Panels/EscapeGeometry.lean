import Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.FarChart
import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.ProperFace

/- Adapted from this LOT tree, o003, x0008 at d9c9e16, EscapeGeometry.lean. -/

/-!
# The cylinder at a single escaping vertex

Inverting the distinguished auxiliary chord gives an escaping position of
the form U / r. The strict inequalities used below hold on a neighborhood
of its infinity face, uniformly on compact sets of auxiliary data.
-/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CylinderSector

open Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors
open Submission.Lib.TetrahedronIntegral Submission.Lib.ClutchingCylinder
open Set Filter Topology
open scoped ContDiff

noncomputable section

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable (s : CylinderSector P) {a f : Fin 4} (af : a ≠ f)
variable {p q : SmoothLoop} (H : SmoothFamily p q)

def escapeDirection (x : P) : E := spatialInversion (s.vector af x)

def escapePoint (x : P) : E := (s.scale af x)⁻¹ • s.escapeDirection af x

def openedPoint (i : Fin 4) (x : P) : E := if i = f then s.escapePoint af x else s.point i x

def movedPoint (i : Fin 4) (x : P) : E :=
  s.point i x + (s.base x).1 • ((H.slice (s.time x)).motion ((s.base x).2,s.point i x) - s.point i x)

theorem smooth_movedPoint (i : Fin 4) : ContDiff ℝ ∞ (s.movedPoint H i) :=
  (s.smooth_point i).add (s.smooth_base.fst.smul
    ((H.smooth_motion.comp (s.smooth_time.prodMk (s.smooth_base.snd.prodMk (s.smooth_point i)))).sub (s.smooth_point i)))

theorem smoothAt_escapeDirection {x : P} (hx : s.valid x) : ContDiffAt ℝ ∞ (s.escapeDirection af) x :=
  smoothAt_spatialInversion (s.smooth_vector af).contDiffAt (s.vector_ne af hx)

theorem escapeDirection_ne {x : P} (hx : s.valid x) : s.escapeDirection af x ≠ 0 :=
  spatialInversion_ne_zero (s.vector_ne af hx)

theorem smoothAt_escapePoint {x : P} (hx : s.valid x) (hr : 0 < s.scale af x) : ContDiffAt ℝ ∞ (s.escapePoint af) x :=
  ((s.smooth_scale af).contDiffAt.inv hr.ne').smul (s.smoothAt_escapeDirection af hx)

theorem norm_escapePoint {x : P} (hr : 0 < s.scale af x) : ‖s.escapePoint af x‖ = ‖s.escapeDirection af x‖ / s.scale af x := by
  simp only [escapePoint,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),div_eq_inv_mul]

theorem escapePoint_eq_inversion {x : P} (hr : 0 < s.scale af x) :
    s.escapePoint af x = spatialInversion (s.point f x - s.point a x) := by
  rw [s.chord af,spatialInversion_smul hr]
  rfl

def escapeGood (R : ℝ) (x : P) : Prop :=
  s.scale af x * R < ‖s.escapeDirection af x‖ ∧
    (∀ i, s.scale af x * (‖s.point i x‖ + Real.exp 1) < ‖s.escapeDirection af x‖) ∧
    ∀ i, s.scale af x * ‖s.movedPoint H i x‖ < ‖s.escapeDirection af x‖

theorem escapeGood_zero (R : ℝ) {x : P} (hx : s.valid x) (hr : s.scale af x = 0) : s.escapeGood af H R x := by
  simpa only [escapeGood,hr,zero_mul,forall_const,and_self] using norm_pos_iff.mpr (s.escapeDirection_ne af hx)

theorem eventually_escapeGood {R : ℝ} {x : P} (hx : s.valid x) (hg : s.escapeGood af H R x) :
    ∀ᶠ y in 𝓝 x, s.escapeGood af H R y := by
  have hD := (s.smoothAt_escapeDirection af hx).continuousAt.norm
  have hS := (s.smooth_scale af).continuous.continuousAt (x := x)
  have h₁ := ((hS.mul (continuousAt_const (y := R))).eventually_lt hD hg.1)
  have h₂ (i : Fin 4) := (hS.mul ((s.smooth_point i).continuous.continuousAt.norm.add
    (continuousAt_const (y := Real.exp 1)))).eventually_lt hD (hg.2.1 i)
  have h₃ (i : Fin 4) := (hS.mul (s.smooth_movedPoint H i).continuous.continuousAt.norm).eventually_lt hD (hg.2.2 i)
  filter_upwards [h₁,eventually_all.mpr h₂,eventually_all.mpr h₃] with y h1 h2 h3
  exact ⟨h1,h2,h3⟩

theorem escapePoint_large {R : ℝ} {x : P} (hr : 0 < s.scale af x) (hg : s.escapeGood af H R x) : R < ‖s.escapePoint af x‖ := by
  rw [s.norm_escapePoint af hr,lt_div_iff₀ hr,mul_comm]
  exact hg.1

theorem escapePoint_far_from {R : ℝ} {x : P} (hr : 0 < s.scale af x) (hg : s.escapeGood af H R x) (i : Fin 4) :
    Real.exp 1 < ‖s.escapePoint af x - s.point i x‖ := by
  have hlt : ‖s.point i x‖ + Real.exp 1 < ‖s.escapePoint af x‖ := by
    rw [s.norm_escapePoint af hr,lt_div_iff₀ hr,mul_comm]
    exact hg.2.1 i
  linarith [norm_sub_norm_le (s.escapePoint af x) (s.point i x)]

theorem escape_residual_ne {R : ℝ} {x : P} (hx : s.valid x) (hg : s.escapeGood af H R x) (i : Fin 4) :
    s.escapeDirection af x - s.scale af x • s.movedPoint H i x ≠ 0 := by
  intro he
  have heq := congrArg norm (sub_eq_zero.mp he)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (s.scale_nonneg af hx)] at heq
  exact (hg.2.2 i).ne heq.symm

end

end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CylinderSector
