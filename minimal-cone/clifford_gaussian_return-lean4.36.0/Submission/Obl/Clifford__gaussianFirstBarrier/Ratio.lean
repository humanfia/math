import Submission.Obl.Clifford__gaussianFirstBarrier.Balance

/-! ## The logarithmic derivative of the coefficient of the free Hessian entry -/
open Submission.Lib.CliffordDrivenTriangle (K)
open Submission.Lib.CliffordStripTrials (domain)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Cartesian
open Angle (Step)
open scoped Angle.Step

theorem ratio {Y Y' D D' H H' J J' x w : ℝ} (hx : 0 ≤ x)
    (hd : 0.0199 ≤ D) (hw : 0 < w) (hh : w ≤ H) (hb : x ≤ H)
    (he : Y = D*H+x*J^2) (hr : Y' = D'*H+D*H'+J^2+2*x*J*J') :
    |Y'/Y| ≤ |D'| / 0.0199 + |H'| / w + |J| * |J| / (0.0199*w) + |J'| / 0.14 := by
  have hd' : 0 < D := by linarith
  have hh' := hw.trans_le hh
  have hy : 0 < Y := by rw [he]; positivity
  have hj : 0.0199*x + x*J^2 ≤ Y :=
    (add_le_add_left (mul_le_mul hd hb hx hd'.le) _).trans_eq he.symm
  have hy₀ : D*H ≤ Y := by rw [he]; exact le_add_of_nonneg_right (by positivity)
  have h₀ : 0.0199*H ≤ Y := (mul_le_mul_of_nonneg_right hd hh'.le).trans hy₀
  have h₁ : w*D ≤ Y := (mul_comm _ _).le.trans ((mul_le_mul_of_nonneg_left hh hd'.le).trans hy₀)
  have h₂ : 0.0199*w ≤ Y :=
      ((mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 0.0199)).trans h₀)
  have h₃ : 0.14*(2*x*|J|) ≤ Y := by
    have ha := mul_nonneg hx (sq_nonneg (|J|-0.14))
    rw [sub_sq,sq_abs] at ha
    linarith only [hx,ha,hj]
  rw [abs_div,abs_of_pos hy,div_le_iff₀ hy,hr,add_mul,add_mul,add_mul]
  apply (abs_add_le ..).trans
  apply add_le_add
  · apply (abs_add_le ..).trans
    apply add_le_add
    · apply (abs_add_le ..).trans
      rw [abs_mul,abs_mul,abs_of_pos hd',abs_of_pos hh']
      apply add_le_add
      · calc
          _ = |D'|/0.0199 * (0.0199*H) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h₀ (by positivity)
      · calc
          _ = |H'|/w * (w*D) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left h₁ (by positivity)
    · rw [abs_pow]
      calc
        _ = |J| * |J|/(0.0199*w) * (0.0199*w) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (by positivity)
  · rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*x)]
    calc
      _ = |J'|/0.14 * (0.14*(2*x*|J|)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h₃ (by positivity)

namespace Data
variable (a : Data) {e k : ℝ}

def H := a.result.K*a.entries.w-a.result.O*a.entries.x
def root : Step a.e a.k := ⟨1-a.r,0,-1,0⟩
def J := a.result.K*a.root*a.high

theorem finish_mul (a b : Step e k) : (a*b).finish = a.finish*b.finish := by
  change a.start*b.start+e*(a.start*b.gap+a.gap*b.finish) = _
  unfold Step.finish; ring

theorem slope_mul (a b : Step e k) :
    (a*b).slope = a.slope*b.finish+a.finish*b.slope := by
  change a.start*b.rate+a.rate*b.start+e*((a.finish*b.cost+a.cost*b.finish+
    a.gap*b.rate+a.rate*b.gap+e*k*a.gap*b.gap)+k*(a.start*b.gap+a.gap*b.finish)) = _
  unfold Step.finish Step.slope; ring

theorem finish_add (a b : Step e k) : (a+b).finish = a.finish+b.finish := by
  change a.start+b.start+e*(a.gap+b.gap) = _
  unfold Step.finish; ring

theorem slope_add (a b : Step e k) : (a+b).slope = a.slope+b.slope := by
  change a.rate+b.rate+e*(a.cost+b.cost+k*(a.gap+b.gap)) = _
  unfold Step.slope; ring

theorem finish_sub (a b : Step e k) : (a-b).finish = a.finish-b.finish := by
  change a.start+ -b.start+e*(a.gap+ -b.gap) = _
  unfold Step.finish; ring

theorem split (d h z u w W X : Step e k) (hw : W.finish = w.finish^2)
    (hr : W.slope = 2*w.finish*w.slope) (hx : X.slope = 1) :
    (d*h+(z*z)*W*X*(u*u)).finish = d.finish*h.finish+X.finish*(z*w*u).finish^2 ∧
    (d*h+(z*z)*W*X*(u*u)).slope = d.slope*h.finish+d.finish*h.slope+
      (z*w*u).finish^2+2*X.finish*(z*w*u).finish*(z*w*u).slope := by
  simp only [finish_add,slope_add,finish_mul,slope_mul,hw,hr,hx]
  constructor <;> ring

theorem separate :
    a.result.Y.finish = a.result.D.finish*a.H.finish+x a.r a.q*a.J.finish^2 ∧
    a.result.Y.slope = a.result.D.slope*a.H.finish+a.result.D.finish*a.H.slope+
      a.J.finish^2+2*x a.r a.q*a.J.finish*a.J.slope := by
  have h := split a.result.D a.H a.result.K a.high a.root a.entries.w a.entries.x
    (by simp [entries,root,Step.finish]) (by simp [entries,root,Step.finish,Step.slope])
    (by simp [entries,Step.slope])
  rw [show a.entries.x.finish = x a.r a.q by simp [entries,Step.finish]] at h
  exact h

theorem first_factor (hq : a.q ≠ 0) :
    a.H.finish = 1+o a.r a.after*y a.r a.q := by
  have hk := (a.tracks (f := fun {_} => Terms.K) hq (by intros; rfl) (by intros; rfl)).last
  have ho := (a.tracks (f := fun {_} => Terms.O) hq (by intros; rfl) (by intros; rfl)).last
  change K (a.r+0) (line a.after a.later 0).a = _ at hk
  change o (a.r+0) (line a.after a.later 0) = _ at ho
  rw [add_zero,show line a.after a.later 0 = a.after by simp [line]] at hk ho
  rw [H,finish_sub,finish_mul,finish_mul,← hk,← ho,
    show a.entries.x.finish = x a.r a.q by simp [entries,Step.finish],
    show a.entries.w.finish = (1-a.r)^2 by simp [entries,Step.finish]]
  unfold K o x y
  ring

theorem lower_H (hq : a.q ≠ 0) (hp : (a.r,a.q) ∈ domain) :
    (1-a.r)^2 ≤ a.H.finish ∧ x a.r a.q ≤ a.H.finish := by
  obtain ⟨hx,hy,he⟩ := halves hp
  have hr : a.r ≤ 1 := hp.2
  have h := mul_le_mul_of_nonneg_right (offset_lower a.r a.after) hy
  rw [a.first_factor hq]
  have hb := mul_nonpos_of_nonpos_of_nonneg (by linarith : a.r-2 ≤ 0)
    (show 0 ≤ a.r-y a.r a.q by linarith)
  constructor
  · linarith only [h,hb]
  · linarith only [h,he,mul_nonneg (sub_nonneg.mpr hr)
      (show 0 ≤ 1-y a.r a.q by linarith)]

end Data
end Submission.Obl.Clifford__gaussianFirstBarrier.Cartesian
