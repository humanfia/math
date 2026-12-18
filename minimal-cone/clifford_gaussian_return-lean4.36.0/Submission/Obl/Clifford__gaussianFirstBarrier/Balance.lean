import Submission.Obl.Clifford__gaussianFirstBarrier.Flow

/-! ## Comparison of the two differentiated equations -/
open Submission.Lib.CliffordAngular.Angular (Function2)
open Submission.Lib.CliffordStripTrials (domain)
open Set
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Cartesian
open Angle (Step)

namespace Data

variable (a : Data) {f : Function2} {t u v σ i j w : ℝ} {L : Grid}

theorem y_finish (hq : a.q ≠ 0) : a.result.Y.finish = Y a.r a.q a.after := by
  have h := (a.tracksY hq).last
  change Y (a.r+0) (a.q+0) (line a.after a.later 0) = _ at h
  rw [add_zero,add_zero,show line a.after a.later 0 = a.after by simp [line]] at h
  exact h.symm

theorem x_finish (hq : a.q ≠ 0) : a.result.X.finish = X a.r a.q a.after := by
  have h := (a.tracksX hq).last
  change X (a.r+0) (a.q+0) (line a.after a.later 0) = _ at h
  rw [add_zero,add_zero,show line a.after a.later 0 = a.after by simp [line]] at h
  exact h.symm

theorem b_finish (hq : a.q ≠ 0) : a.result.B.finish = B a.r a.q a.after := by
  have h := (a.tracksB hq).last
  change B (a.r+0) (a.q+0) (line a.after a.later 0) = _ at h
  rw [add_zero,add_zero,show line a.after a.later 0 = a.after by simp [line]] at h
  exact h.symm

theorem d_finish (hq : a.q ≠ 0) : a.result.D.finish = D a.r a.q a.after := by
  have h := (a.tracksD hq).last
  change D (a.r+0) (a.q+0) (line a.after a.later 0) = _ at h
  rw [add_zero,add_zero,show line a.after a.later 0 = a.after by simp [line]] at h
  exact h.symm

def rate :=
  a.result.S.slope + a.e*(a.secondCost+(a.k+a.g)*a.secondVal) +
    a.e*(a.driftCost+(a.k+a.g)*a.driftVal)

def forcing (f : Function2) (t u v : ℝ) :=
  v-u-(a.k+a.g)*(a.force₁ f t 0-a.force₀ f 0)

theorem differentiate (hq : a.q ≠ 0) (hv : HasDerivAt (a.force₁ f t) v 0) :
    HasDerivAt (flow f t a.r a.q a.after a.later) (a.rate+v) 0 := by
  simp_rw [show flow f t a.r a.q a.after a.later =
      fun s => (a.last s).S + a.second s + a.drift s + a.force₁ f t s from funext (a.after_eq f t)]
  exact ((((a.tracksS hq).dg.fun_add (a.second_data hq).2).fun_add
    (a.drift_data hq).2).fun_add hv)

theorem identity (hq : a.q ≠ 0) (h : Critical f 1 a.r a.q a.p a.z)
    (hu : HasDerivAt (a.force₀ f) u 0) (v t : ℝ) :
    a.rate + v - (a.k+a.g)*eqn f t a.r a.q a.after =
      a.e*a.error + a.forcing f t u v := by
  have he : ∀ p z : Grid, ∀ t, flow f t a.r a.q p z 0 = eqn f t a.r a.q p := by
    intro p z t
    simp [flow,line]
  have h₀ := a.before_eq f 0
  have h₁ := a.after_eq f t 0
  have hs := a.tracksS hq
  rw [he,h.value,hs.first] at h₀
  rw [he,hs.last,(a.second_data hq).1,(a.drift_data hq).1] at h₁
  have h₂ := h.stationary
  rw [show flow f 1 a.r a.q a.p a.z =
    fun s => (a.first s).S + a.force₀ f s from funext (a.before_eq f)] at h₂
  have h₃ : 0 = a.result.S.rate + u := h₂.unique (hs.df.fun_add hu)
  rw [h₁,rate,forcing,error,Step.finish,Step.slope]
  linear_combination (a.k+a.g)*h₀ - h₃

theorem balance (hq : a.q ≠ 0) (hp : (a.r,a.q) ∈ domain) (hr : a.r < 1)
    (hD : 0.0199 ≤ D a.r a.q a.after)
    (h : Critical f 1 a.r a.q a.p a.z)
    (h' : Critical f t a.r a.q (shift a.after i j w) (raise a.later i j w a.k L))
    (hx : x a.r a.q = 0 ∨ i = 0) (hy : y a.r a.q = 0 ∨ j = 0)
    (hi : σ*i ≤ 0) (hj : σ*j ≤ 0)
    (hu : HasDerivAt (a.force₀ f) u 0) (hv : HasDerivAt (a.force₁ f t) v 0) :
    0 ≤ σ*a.e*a.error + σ*a.forcing f t u v + σ*form a.r a.q a.after L.i L.j L.h := by
  have hc := remove h' hq hp hr hD hx hy hi hj (a.differentiate hq hv) (a.tracksY hq).dg
  rw [← a.y_finish hq] at hc
  change 0 ≤ σ*(a.rate + v - (a.k+a.g)*eqn f t a.r a.q a.after) + _ at hc
  rw [a.identity hq h hu v t] at hc
  linarith only [hc]

end Data
end Submission.Obl.Clifford__gaussianFirstBarrier.Cartesian
