import Submission.Lib.CliffordGaussianLower.Frame
import Submission.Lib.CliffordSliceSchur

/-! # Reducing the interior test to three leading principal minors

Use the dual estimate on both derivatives of the test function. In
particular the entries contain no division by z or by 1−z². -/

open Set
open Submission.Lib.CliffordAngular.Angular (Function2 dt dr)
open Submission.Lib.CliffordWindow
open Submission.Lib.CliffordEnergy
open Submission.Lib.CliffordTriangle
open Submission.Lib.CliffordSliceDual (e f h k boundary)
open Submission.Lib.CliffordSliceSchur
set_option autoImplicit false
noncomputable section

namespace Submission.Lib.CliffordGaussianLower.Road

structure Row where
  x : ℝ
  y : ℝ
  z : ℝ

structure Form where
  xx : ℝ
  yy : ℝ
  zz : ℝ
  xy : ℝ
  xz : ℝ
  yz : ℝ

def Row.eval (a : Row) (v w t : ℝ) := a.x*v + a.y*w + a.z*t

def Row.combine (p q : ℝ) (a b : Row) : Row :=
  ⟨p*a.x+q*b.x,p*a.y+q*b.y,p*a.z+q*b.z⟩

def Form.eval (H : Form) (v w t : ℝ) :=
  H.xx*v^2 + H.yy*w^2 + H.zz*t^2 + 2*(H.xy*v*w + H.xz*v*t + H.yz*w*t)

def Form.remove (H : Form) (m : ℝ) (a : Row) : Form :=
  ⟨H.xx-m*a.x^2,H.yy-m*a.y^2,H.zz-m*a.z^2,
   H.xy-m*a.x*a.y,H.xz-m*a.x*a.z,H.yz-m*a.y*a.z⟩

theorem eval_remove (H : Form) (m : ℝ) (a : Row) (v w t : ℝ) :
    (H.remove m a).eval v w t = H.eval v w t - m*(a.eval v w t)^2 := by
  dsimp only [Form.eval,Form.remove,Row.eval]
  ring

theorem eval_combine (p q : ℝ) (a b : Row) (v w t : ℝ) :
    (Row.combine p q a b).eval v w t = p*a.eval v w t + q*b.eval v w t := by
  dsimp only [Row.combine,Row.eval]
  ring

def Form.minor (H : Form) := H.yy*H.zz - H.yz^2
def Form.det (H : Form) :=
  H.xx*H.minor + 2*H.xy*H.xz*H.yz - H.yy*H.xz^2 - H.zz*H.xy^2

def Form.Pos (H : Form) : Prop := 0 < H.yy ∧ 0 < H.minor ∧ 0 < H.det

theorem Form.identity (H : Form) (v w t : ℝ) :
    H.yy*H.minor*H.eval v w t =
      H.minor*(H.yy*w+H.xy*v+H.yz*t)^2 +
        (H.minor*t + (H.yy*H.xz-H.xy*H.yz)*v)^2 + H.yy*H.det*v^2 := by
  unfold eval det minor
  ring

theorem Form.strict {H : Form} (hh : H.Pos) (v w t : ℝ) :
    0 ≤ H.eval v w t ∧ (H.eval v w t ≤ 0 → v = 0) := by
  obtain ⟨ha,hb,hc⟩ := hh
  constructor
  · apply nonneg_of_mul_nonneg_right _ (mul_pos ha hb)
    rw [identity]
    positivity
  · intro he
    by_contra hv
    have hx := mul_nonpos_of_nonneg_of_nonpos (mul_pos ha hb).le he
    rw [identity] at hx
    have hv2 : 0 < v^2 := sq_pos_of_ne_zero hv
    exact (add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg hb.le (sq_nonneg _))
      (sq_nonneg _)) (mul_pos (mul_pos ha hc) hv2)).not_ge hx

def Form.shear (H : Form) (A B : ℝ) : Form :=
  ⟨H.xx + (2*A)*H.xy + A^2*H.yy, H.yy, H.zz + (2*B)*H.yz + B^2*H.yy,
   H.xy+A*H.yy, H.xz+A*H.yz+B*H.xy+A*B*H.yy, H.yz+B*H.yy⟩

theorem eval_shear (H : Form) (A B v w t : ℝ) :
    (H.shear A B).eval v w t = H.eval v (w+A*v+B*t) t := by
  unfold Form.shear Form.eval
  ring

def localForm (H : Barrier.Field) (r z V0 Y0 : ℝ) (Q : Row) : Form :=
  ⟨V0 - 2*Y0*Q.x - (3*H.p z + z*deriv H.p z + 2*Barrier.h r z*H.q z),
    3*H.c z-z*deriv H.c z, -(3*H.j z+z*deriv H.j z),
    -Y0*Q.y-(z*deriv H.q z + Barrier.h r z*H.c z),
    -Y0*Q.z-(3*H.d z+z*deriv H.d z+Barrier.h r z*H.e z+Barrier.hdot r z),
    -(z*deriv H.e z)⟩

def Frame.arg (F : Frame) (X z : ℝ) : Row :=
  ⟨F.P.atZ X z*z/2,F.Q.atZ X z*z/2,F.D.atZ X z*z/2⟩

def Frame.reduced (F : Frame) (X r z b a c R A B : ℝ) : Form :=
  let Q := F.arg X z
  let H := localForm (F.field X) r z (4+R+(a^2-6*b^2)/R) (e z*Y z b a c R) Q
  let S : Row := ⟨Q.x+A*Q.y,Q.y,Q.z+B*Q.y⟩
  let P : Row := ⟨-(2*b*a/R),0,Barrier.h r z⟩
  let T : Row := ⟨Submission.Lib.CliffordSliceSchur.J z b a c R-e z*f z b c*S.x,-(e z*f z b c*S.y),
    -(z*a*Barrier.h r z)-e z*f z b c*S.z⟩
  (((H.shear A B).remove (R/h b) P).remove (R*e z) S).remove (R/k z b) T

theorem Frame.eval_local (F : Frame) (X r z V0 Y0 v n l w t : ℝ) :
    (localForm (F.field X) r z V0 (e z*Y0) (F.arg X z)).eval v w t =
      V0*v^2-2*e z*Y0*v*(F.arg X z).eval v w t +
      2*n*(Barrier.h r z*t) + 4*e z*l*(F.arg X z).eval v w t -
      Barrier.cost (F.field X) r z v n l w t := by
  dsimp only [localForm,Form.eval,Barrier.cost,arg,Row.eval,e,field]
  ring

theorem Frame.eval_reduced (F : Frame) (X r z b a c R A B v n l w t : ℝ) :
    (F.reduced X r z b a c R A B).eval v (w-A*v-B*t) t =
      dual z b a c R v (Barrier.h r z*t) ((F.arg X z).eval v w t) +
      2*n*(Barrier.h r z*t) + 4*e z*l*(F.arg X z).eval v w t -
      Barrier.cost (F.field X) r z v n l w t := by
  let Q := F.arg X z
  let S : Row := ⟨Q.x+A*Q.y,Q.y,Q.z+B*Q.y⟩
  let P : Row := ⟨-(2*b*a/R),0,Barrier.h r z⟩
  let T : Row := ⟨Submission.Lib.CliffordSliceSchur.J z b a c R-e z*f z b c*S.x,-(e z*f z b c*S.y),
    -(z*a*Barrier.h r z)-e z*f z b c*S.z⟩
  have hp : P.eval v (w-A*v-B*t) t = Barrier.h r z*t - 2*b*a/R*v := by
    dsimp only [P,Row.eval]; ring
  have hs : S.eval v (w-A*v-B*t) t = (F.arg X z).eval v w t := by
    dsimp only [Q,S,Row.eval]; ring
  have ht : T.eval v (w-A*v-B*t) t = Submission.Lib.CliffordSliceSchur.J z b a c R*v-z*a*(Barrier.h r z*t) -
      e z*f z b c*(F.arg X z).eval v w t := by
    rw [← hs]; dsimp only [T,Row.eval]; ring
  rw [reduced,eval_remove,eval_remove,eval_remove,eval_shear,
    show w-A*v-B*t+A*v+B*t=w by ring,eval_local _ _ _ _ _ _ _ n l,hp,hs,ht]
  delta dual
  simp only [div_eq_mul_inv]
  ring

def Interior (F : Frame) (c : Cell) : Prop :=
  ∀ r ∈ Ico c.a c.b, 0 < r → r < 1 → ∀ z ∈ Ioo (0:ℝ) 1, ∀ b a y : ℝ,
    |b - center (r,z)| ≤ 1/100000 →
    |a - 2*r*(1-r)*dr center (r,z)| ≤ 1/10000 →
    |y - dt center (r,z)| ≤ 1/10000 →
    ∃ A B : ℝ, (F.reduced (axis c r) r z b a y (ratio z b a y) A B).Pos

theorem interior_bound {A : Function2} (ha : Triangle.Data A) (hw : Window A)
    {F : Frame} {c : Cell} (hi : Interior F c) {r : ℝ} (hr : r ∈ Ico c.a c.b)
    (hr0 : 0 < r) (hr1 : r < 1) {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) :
    Barrier.Dominates (F.field (axis c r)) r z (base A (r,z)) := by
  let b := Triangle.shape A (r,z)
  let a := 2*r*(1-r)*dr (Triangle.shape A) (r,z)
  let y := dt (Triangle.shape A) (r,z)
  have hz' := show |z| ≤ 1 by rw [abs_of_pos hz.1]; exact hz.2.le
  have hp : (r,z) ∈ closedStrip := ⟨⟨hr0.le,hr1.le⟩,abs_le.mp hz'⟩
  obtain ⟨hb,hu,hy⟩ := hw r z hr0 hr1.le hz'
  rw [mul_sub] at hu
  obtain ⟨U,V,hh⟩ := hi r hr hr0 hr1 z hz b a y hb hu hy
  intro v n l w t
  let X := axis c r
  have hq := Form.strict hh v (w-U*v-V*t) t
  rw [Frame.eval_reduced _ _ _ _ _ _ _ _ _ _ _ n l] at hq
  have hg := Submission.Lib.CliffordSliceSchur.window ha hw hr0 hr1.le hz'
    v n l (Barrier.h r z*t) ((F.arg X z).eval v w t)
  change boundary z v l + z^2*(dual z b a y (ratio z b a y) v _ _ + _ + _) ≤ _ at hg
  rw [Normalize.hess_eq _ _ (mass_pos ha hp) (Normalize.lin_pos ha hw hp) (by rfl)] at hg
  change boundary z v l + z^2*_ ≤ boundary z v l +
    z^2*Normalize.matrix (base A (r,z)) (0,v,n,l) (0,v,n,l) at hg
  have hle := le_of_mul_le_mul_left (le_of_add_le_add_left hg) (pow_pos hz.1 2)
  exact ⟨(sub_nonneg.mp hq.1).trans hle,fun hu => hq.2 (sub_nonpos.mpr (hle.trans hu))⟩

end Submission.Lib.CliffordGaussianLower.Road
