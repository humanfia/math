-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/MovingSegment.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.StripParameters

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slab

open Set LeanEval.KnotTheory
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open scoped unitInterval

/-- A segment cut from one spatial triangle. Its endpoints move affinely
and its direction remains parallel to the initial direction. -/
structure MovingSegment where
  start : ModelPlane
  dir : ModelPlane
  velocity : ModelPlane
  growth : ℝ
  dir_ne : dir ≠ 0
  positive : 0 < 1 + growth

namespace MovingSegment

/-- Position with the usual fractional parametrization on a moving segment. -/
def point (e : MovingSegment) (z u : ℝ) : ModelPlane :=
  e.start + z • e.velocity + (u * (1 + z*e.growth)) • e.dir

theorem scale_pos (e : MovingSegment) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) : 0 < 1+r*e.growth := by
  rcases le_or_gt 0 e.growth with h | h
  · linarith only [mul_nonneg hr.1 h]
  · have ht := mul_le_mul_of_nonpos_right hr.2 h.le
    linarith only [e.positive,ht]

private def clock (e : MovingSegment) (r t u : ℝ) : ℝ := u + r*e.growth * min u t

private theorem clock_strict (e : MovingSegment) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (t : ℝ) :
    StrictMono (clock e r t) := by
  intro a b hab
  unfold clock
  by_cases hbt : b ≤ t
  · rw [min_eq_left (hab.le.trans hbt),min_eq_left hbt]
    linarith only [mul_pos (e.scale_pos hr) (sub_pos.mpr hab)]
  by_cases hat : t ≤ a
  · rw [min_eq_right hat,min_eq_right (hat.trans hab.le)]
    linarith
  rw [min_eq_left (le_of_not_ge hat),min_eq_right (le_of_not_ge hbt)]
  linarith only [mul_pos (e.scale_pos hr) (sub_pos.mpr (lt_of_not_ge hat)),lt_of_not_ge hbt]

private theorem clock_zero (e : MovingSegment) (r : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    clock e r t 0 = 0 := by simp [clock,min_eq_left ht]

private theorem clock_one (e : MovingSegment) (r : ℝ) {t : ℝ} (ht : t ≤ 1) :
    clock e r t 1 = 1 + (r*t)*e.growth := by rw [clock,min_eq_right ht]; ring

/-- The piecewise affine clock expressed as a fraction of the current edge.
It sends the entire unit interval to itself, fixing both ends. -/
noncomputable def fraction (e : MovingSegment) (r t u : ℝ) : ℝ :=
  clock e r t u / (1 + (r*t)*e.growth)

theorem fraction_strict (e : MovingSegment) (r t : unitInterval) :
    StrictMono (fraction e r t) := by
  intro a b h
  exact div_lt_div_of_pos_right (e.clock_strict r.2 t h) (e.scale_pos (r*t).2)

theorem fraction_zero (e : MovingSegment) (r t : unitInterval) : e.fraction r t 0 = 0 := by
  simp [fraction,clock_zero e _ t.2.1]

theorem fraction_one (e : MovingSegment) (r t : unitInterval) : e.fraction r t 1 = 1 := by
  rw [fraction,clock_one e _ t.2.2]
  exact div_self (show 0 < 1+r.val*t.val*e.growth from e.scale_pos (r*t).2).ne'

theorem fraction_interval (e : MovingSegment) (r t : unitInterval) :
    MapsTo (e.fraction r t) (Icc 0 1) (Icc 0 1) := by
  intro u hu
  constructor
  · calc 0 = e.fraction r t 0 := (e.fraction_zero r t).symm
         _ ≤ _ := (e.fraction_strict r t).monotone hu.1
  · calc _ ≤ e.fraction r t 1 := (e.fraction_strict r t).monotone hu.2
         _ = 1 := e.fraction_one r t

theorem fraction_onto (e : MovingSegment) (r t : unitInterval) :
    SurjOn (e.fraction r t) (Icc 0 1) (Icc 0 1) := by
  have hc : Continuous (e.fraction r t) := by unfold fraction clock; fun_prop
  have he := intermediate_value_Icc (zero_le_one : (0:ℝ) ≤ 1) hc.continuousOn
  rw [e.fraction_zero r t,e.fraction_one r t] at he
  exact he

/-- A triangular subdivision of the vertical rectangle deforms to the
trapezoid swept by the cross section. The final coordinate is independent
of the deformation parameter. -/
noncomputable def move (e : MovingSegment) (r : ℝ) (w : Parameters) : R3 :=
  Pyramid.pack (e.start + (r*w.2) • e.velocity + clock e r w.2 w.1 • e.dir,w.2)

theorem move_fraction (e : MovingSegment) (r t : unitInterval) (u : ℝ) :
    e.move r (u,t.val) = Pyramid.pack (e.point (r.val*t.val) (e.fraction r t u),t.val) := by
  change Pyramid.pack (_,_) = Pyramid.pack (_,_)
  congr 2
  unfold point fraction
  rw [div_mul_cancel₀ _ (show 0 < 1+r.val*t.val*e.growth from e.scale_pos (r*t).2).ne']

theorem move_zero (e : MovingSegment) (u t : ℝ) :
    e.move 0 (u,t) = Pyramid.pack (e.point 0 u,t) := by simp [move,clock,point]

theorem move_at_base (e : MovingSegment) (r : ℝ) (u : unitInterval) :
    e.move r (u.val,0) = Pyramid.pack (e.point 0 u,0) := by
  simp [move,clock,point,min_eq_right u.2.1]

theorem continuous_move (e : MovingSegment) : Continuous (fun w : ℝ × Parameters => e.move w.1 w.2) := by
  unfold move clock
  exact Pyramid.pack.toContinuousLinearEquiv.continuous.comp (by fun_prop)

/-- Either triangle of the moving strip has a single injective affine
parametrization, including off the triangle in its affine span. -/
theorem affine_patch (e : MovingSegment) (r : unitInterval) (upper : Bool) :
    ∃ A : Parameters →ᵃ[ℝ] R3, Function.Injective A ∧
      EqOn (e.move r) A (convexHull ℝ (corners upper : Set Parameters)) := by
  let x := (AffineMap.fst : Parameters →ᵃ[ℝ] ℝ)
  let t := (AffineMap.snd : Parameters →ᵃ[ℝ] ℝ)
  let s := if upper then x else t
  let v := ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight e.velocity).toAffineMap.comp (r.val • t)
  let d := ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight e.dir).toAffineMap.comp (x + (r.val*e.growth) • s)
  let A := Pyramid.pack.toAffineEquiv.toAffineMap.comp ((AffineMap.const ℝ Parameters e.start + v + d).prod t)
  have formula (p : Parameters) : A p = Pyramid.pack (e.start + (r.val*p.2) • e.velocity +
      (p.1 + r.val*e.growth*(if upper then p.1 else p.2)) • e.dir,p.2) := by cases upper <;> rfl
  refine ⟨A,fun u w h => ?_,fun w hw => ?_⟩
  · rw [formula,formula] at h
    have ht := congrArg Prod.snd (Pyramid.pack.injective h)
    change u.2 = w.2 at ht
    have hp := congrArg Prod.fst (Pyramid.pack.injective h)
    dsimp only at hp
    rw [ht] at hp
    have hc := smul_left_injective ℝ e.dir_ne (add_left_cancel hp)
    refine Prod.ext ?_ ht
    cases upper
    · simpa using hc
    · simp only [ite_true] at hc
      have he : u.1 * (1+r.val*e.growth) = w.1 * (1+r.val*e.growth) := by linarith only [hc]
      exact mul_right_cancel₀ (e.scale_pos r.2).ne' he
  · have ho := ((parameter_triangle upper w).mp hw).2.2
    rw [formula]
    cases upper
    · change w.2 ≤ w.1 at ho
      simp [move,clock,min_eq_right ho]
    · change w.1 ≤ w.2 at ho
      simp [move,clock,min_eq_left ho]

end MovingSegment
end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slab
