import Submission.Lib.AngularPairBoundary
import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.EscapeEdges

/- Adapted from this LOT tree, o003, x0008 at d9c9e16, ExteriorPositions.lean. -/

/-! # Moving exterior coordinates for a two-point cylinder -/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels

open Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors
open Submission.Lib.TetrahedronIntegral Submission.Lib.ClutchingCylinder Submission.Lib.AngularPairBoundary
open Set Filter Topology
open scoped ContDiff

noncomputable section

/-- A smooth family of exterior positions. The chart on the bounded vertices
need not be injective. Only the far point is required to be fixed. -/
structure ExteriorPosition where
  position : ℝ × Base × E → E
  smooth : ContDiff ℝ ∞ position
  outside : ∀ a : ℝ, ∀ b ∈ square, ∀ y : E, 1 < ‖y‖ → position (a,b,y) = y

namespace ExteriorPosition

def chord (V : ExteriorPosition) (z : ℝ × PairChart) : E :=
  V.position (z.1,z.2.1,z.2.2.2) - V.position (z.1,z.2.1,z.2.2.1)

theorem smooth_chord (V : ExteriorPosition) : ContDiff ℝ ∞ V.chord :=
  (V.smooth.comp (by fun_prop : ContDiff ℝ ∞ (fun z : ℝ × PairChart ↦ (z.1,z.2.1,z.2.2.2)))).sub
    (V.smooth.comp (by fun_prop : ContDiff ℝ ∞ (fun z : ℝ × PairChart ↦ (z.1,z.2.1,z.2.2.1))))

def ofFamily {p q : SmoothLoop} (H : SmoothFamily p q) : ExteriorPosition where
  position z := familyPosition H z.1 z.2.1 z.2.2
  smooth := smooth_familyPosition H contDiff_fst (contDiff_fst.comp contDiff_snd) (contDiff_snd.comp contDiff_snd)
  outside a b hb y hy := by
    obtain ⟨r,hr,he⟩ := (H.slice a).collar
    simp only [familyPosition,(he b hb y (hr.trans hy)).1,sub_self,smul_zero,add_zero]

/-- The bound needed on bounded vertices comes from the compact parameter cube. -/
def BoundedAt (V : ExteriorPosition) (R : ℝ) : Prop :=
  ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ square, ∀ y : E, ‖y‖ ≤ 1 → ‖V.position (a,b,y)‖ ≤ R

theorem exists_bound (V : ExteriorPosition) (r : ℝ) :
    ∃ R, r ≤ R ∧ V.BoundedAt R := by
  have hsq : IsCompact square := isCompact_Icc.prod isCompact_Icc
  let K := Icc (0 : ℝ) 1 ×ˢ (square ×ˢ Metric.closedBall (0:E) 1)
  have hK : IsCompact K := isCompact_Icc.prod (hsq.prod (isCompact_closedBall _ _))
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn V.smooth.continuous.continuousOn
  exact ⟨max r M,le_max_left _ _,fun a ha b hb y hy ↦ (hM (a,b,y)
    ⟨ha,hb,Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hy)⟩).trans (le_max_right _ _)⟩

def Exterior (V : ExteriorPosition) (A : ThreeForm (ℝ × PolarChart)) (K : ThreeForm (ℝ × E)) (R : ℝ) : Prop :=
  ∀ z : ℝ × PairChart, z.1 ∈ Icc 0 1 → z.2.1 ∈ square → z.2.2.1 ≠ z.2.2.2 →
    R < max ‖z.2.2.1‖ ‖z.2.2.2‖ → pairForm A z = angular K Prod.fst V.chord z

theorem Exterior.mono {V : ExteriorPosition} {A K} {r R : ℝ} (h : V.Exterior A K r) (hle : r ≤ R) :
    V.Exterior A K R := fun z ht hb hd hr ↦ h z ht hb hd (hle.trans_lt hr)

end ExteriorPosition

namespace CylinderSector

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable (s : CylinderSector P) {a f : Fin 4} (af : a ≠ f)
variable {p q : SmoothLoop} {H : SmoothFamily p q}

def positioned (V : ExteriorPosition) (i : Fin 4) (x : P) : E := V.position (s.time x,s.base x,s.point i x)

theorem smooth_positioned (V : ExteriorPosition) (i : Fin 4) : ContDiff ℝ ∞ (s.positioned V i) :=
  V.smooth.comp (s.smooth_time.prodMk (s.smooth_base.prodMk (s.smooth_point i)))

theorem positioned_residual_ne {V : ExteriorPosition} {R : ℝ} (hV : V.BoundedAt R)
    {x : P} (hx : s.valid x) (hg : s.escapeGood af H R x) (i : Fin 4) :
    s.escapeDirection af x - s.scale af x • s.positioned V i x ≠ 0 := by
  have hr := s.scale_nonneg af hx
  have hlt : s.scale af x * ‖s.positioned V i x‖ < ‖s.escapeDirection af x‖ := by
    by_cases hi : ‖s.point i x‖ ≤ 1
    · exact (mul_le_mul_of_nonneg_left (hV _ hx.1 _ hx.2.1 _ hi) hr).trans_lt hg.1
    · rw [positioned,V.outside _ _ hx.2.1 _ (lt_of_not_ge hi)]
      exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.exp_nonneg 1)) hr).trans_lt (hg.2.1 i)
  intro hz
  have he := congrArg norm (sub_eq_zero.mp hz)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr] at he
  exact hlt.ne he.symm

theorem positioned_chord_germ (V : ExteriorPosition) {R : ℝ} (hR : 1 < R)
    {x : P} (hx : s.valid x) (hg : s.escapeGood af H R x) (hr : 0 < s.scale af x)
    (hb : ∀ᶠ y in 𝓝 x, s.base y ∈ square) (i : Fin 4) :
    (fun y ↦ V.chord (s.time y,s.base y,s.point i y,s.escapePoint af y)) =ᶠ[𝓝 x]
      (fun y ↦ s.escapePoint af y - s.positioned V i y) := by
  have hY := (s.smoothAt_escapePoint af hx hr).continuousAt.norm
  filter_upwards [hb,hY.eventually_const_lt (hR.trans (s.escapePoint_large af H hr hg))] with y hy hY'
  change V.position (s.time y,s.base y,s.escapePoint af y) - s.positioned V i y = _
  rw [V.outside _ _ hy _ hY']

end CylinderSector

end

end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels
