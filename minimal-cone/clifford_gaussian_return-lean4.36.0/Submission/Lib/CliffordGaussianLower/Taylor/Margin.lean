import Submission.Lib.CliffordGaussianLower.Taylor.Forms
import Submission.Lib.CliffordGaussianLower.Taylor.Cover

/-! # Quantitative test of the interior form

Reserve a fixed multiple of the squared amplitude before taking the
three leading minors. The reserve survives both changes of variables. -/

open Submission.Lib.CliffordPacked
open Submission.Lib.CliffordSliceDual (h k e f)
open Submission.Lib.CliffordSliceSchur (ratio J Y)
open Submission.Lib.CliffordGaussianLower.Road (Row Form Frame)
open Submission.Lib.CliffordPackedWindow
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordGaussianLower.Taylor

local infixl:65 " +ₘ " => Model.add
local infixl:65 " -ₘ " => Model.sub
local infixl:70 " *ₘ " => Model.mul
attribute [local irreducible] Model.Has Model.add Model.sub Model.mul Model.neg Model.times Model.inv Model.frac Model.sqrt

def shifted (Q : Vec) (p q : M) : Vec := ⟨Q.x +ₘ p *ₘ Q.y,Q.y,Q.z +ₘ q *ₘ Q.y⟩
def lastRow (J W Z A H : M) (S : Vec) : Vec :=
  ⟨J -ₘ W *ₘ S.x,(W *ₘ S.y).neg,(Z *ₘ A *ₘ H).neg -ₘ W *ₘ S.z⟩

variable {P : Point} {Z A L W I U V : M} {z a l w i u v : ℝ}

theorem shifted_has {Q : Vec} {q : Row} (hq : Q.Has P q) (hu : U.Has P u) (hv : V.Has P v) :
    (shifted Q U V).Has P ⟨q.x+u*q.y,q.y,q.z+v*q.y⟩ :=
  vec_has (hq.x.add (hu.mul hq.y)) hq.y (hq.z.add (hv.mul hq.y))

theorem lastRow_has {S : Vec} {s : Row} (hi : I.Has P i) (hw : W.Has P w)
    (hz : Z.Has P z) (ha : A.Has P a) (hl : L.Has P l) (hs : S.Has P s) :
    (lastRow I W Z A L S).Has P ⟨i-w*s.x,-(w*s.y),-(z*a*l)-w*s.z⟩ :=
  vec_has (hi.sub (hw.mul hs.x)) (hw.mul hs.y).neg
    (((hz.mul ha).mul hl).neg.sub (hw.mul hs.z))

def mH (b : M) := nat 1 +ₘ sq b
def mE (z : M) := nat 1 -ₘ sq z
def mK (z b : M) := nat 1 -ₘ sq z *ₘ sq (sq b)
def mF (z b c : M) := b +ₘ z.times 2 *ₘ c
def mD (z b a c : M) :=
  (mK z b +ₘ mE z *ₘ sq (mF z b c)) *ₘ (mH b).inv 4 0 +ₘ sq (z *ₘ a)
def mR (z b a c : M) := (mD z b a c).sqrt 4

def safe (z b a c : M) :=
  let t := mR z b a c
  (mH b).positive && (mK z b).positive && (mD z b a c).positive && t.positive &&
    (t +ₘ nat 1).positive

def mY (z b a c t : M) :=
  ((mE z).times 4 *ₘ c *ₘ (b +ₘ z *ₘ c) *ₘ (mH b).inv 4 0 +ₘ z *ₘ (sq a -ₘ sq b)) *ₘ
    (t +ₘ nat 1).inv 4 0

def mJ (z b a c t : M) :=
  z *ₘ b *ₘ (nat 1 +ₘ ((sq b).times 2 +ₘ sq a) *ₘ t.inv 4 0) +ₘ b *ₘ mY z b a c t -ₘ
    (mE z).times 2 *ₘ c

def assemble (F : Frame) (X R Z B A C T U V : M) : Mat :=
  let H := kernel R Z
  let Q := argModels F X Z
  let S := shifted Q U V
  let p : Vec := ⟨(B.times 2 *ₘ A *ₘ T.inv 4 0).neg,nat 0,H⟩
  let q := lastRow (mJ Z B A C T) (mE Z *ₘ mF Z B C) Z A H S
  let d := nat 4 +ₘ T +ₘ (sq A -ₘ (sq B).times 6) *ₘ T.inv 4 0
  let h := localModels F X R Z d (mE Z *ₘ mY Z B A C T) Q
  (((h.shear U V).remove (T *ₘ (mH B).inv 4 0) p).remove (T *ₘ mE Z) S).remove
    (T *ₘ (mK Z B).inv 4 0) q

variable {X R B C T : M} {x r b c t : ℝ}

theorem div_has (hx : X.Has P x) (ht : T.Has P t⁻¹) :
    (X *ₘ T).Has P (x/t) := by rw [div_eq_mul_inv]; exact hx.mul ht

theorem e_has (hz : Z.Has P z) : (mE Z).Has P (e z) := (h1 P).sub (sq_has hz)
theorem k_has (hz : Z.Has P z) (hb : B.Has P b) : (mK Z B).Has P (k z b) := by
  rw [show k z b = 1-z^2*(b^2)^2 by delta k; ring]
  exact (h1 P).sub ((sq_has hz).mul (sq_has (sq_has hb)))
theorem f_has (hz : Z.Has P z) (hb : B.Has P b) (hc : C.Has P c) :
    (mF Z B C).Has P (f z b c) := hb.add ((t2 hz).mul hc)

theorem y_has (hz : Z.Has P z) (hb : B.Has P b) (ha : A.Has P a) (hc : C.Has P c)
    (hh : ((mH B).inv 4 0).Has P (h b)⁻¹) (hi : ((T +ₘ nat 1).inv 4 0).Has P (t+1)⁻¹) :
    (mY Z B A C T).Has P (Y z b a c t) :=
  div_has ((div_has (((t4 (e_has hz)).mul hc).mul (hb.add (hz.mul hc))) hh).add
    (hz.mul ((sq_has ha).sub (sq_has hb)))) hi

theorem j_has (hz : Z.Has P z) (hb : B.Has P b) (ha : A.Has P a) (hc : C.Has P c)
    (ht : (T.inv 4 0).Has P t⁻¹) (hy : (mY Z B A C T).Has P (Y z b a c t)) :
    (mJ Z B A C T).Has P (J z b a c t) :=
  (((hz.mul hb).mul ((h1 P).add (div_has ((t2 (sq_has hb)).add (sq_has ha)) ht))).add
    (hb.mul hy)).sub ((t2 (e_has hz)).mul hc)

theorem assembled (F : Frame) (hx : X.Has P x) (hr : R.Has P r) (hz : Z.Has P z)
    (hb : B.Has P b) (ha : A.Has P a) (hc : C.Has P c) (ht : T.Has P t)
    (hu : U.Has P u) (hv : V.Has P v)
    (hh : ((mH B).inv 4 0).Has P (h b)⁻¹) (hk : ((mK Z B).inv 4 0).Has P (k z b)⁻¹)
    (hi : (T.inv 4 0).Has P t⁻¹) (hl : ((T +ₘ nat 1).inv 4 0).Has P (t+1)⁻¹) :
    (assemble F X R Z B A C T U V).Has P (F.reduced x r z b a c t u v) := by
  have hq := argModels_has F hx hz
  have hs := shifted_has hq hu hv
  have hp := vec_has (div_has ((t2 hb).mul ha) hi).neg (h0 P) (kernel_has hr hz)
  have hy := y_has hz hb ha hc hh hl
  have hj := j_has hz hb ha hc hi hy
  have hw := lastRow_has hj ((e_has hz).mul (f_has hz hb hc)) hz ha (kernel_has hr hz) hs
  have hd := ((h4 P).add ht).add (div_has ((sq_has ha).sub (t6 (sq_has hb))) hi)
  have hm := localModels_has F hx hr hz hd ((e_has hz).mul hy) hq
  exact (((hm.shear hu hv).remove (div_has ht hh) hp).remove (ht.mul (e_has hz)) hs).remove
    (div_has ht hk) hw

theorem assemble_has (F : Frame) (hx : X.Has P x) (hr : R.Has P r) (hz : Z.Has P z)
    (hb : B.Has P b) (ha : A.Has P a) (hc : C.Has P c)
    (hu : U.Has P u) (hv : V.Has P v) (hs : safe Z B A C) :
    (assemble F X R Z B A C (mR Z B A C) U V).Has P
      (F.reduced x r z b a c (ratio z b a c) u v) := by
  simp only [safe,Bool.and_eq_true] at hs
  have hh : (mH B).Has P (h b) := (h1 P).add (sq_has hb)
  have hi := hh.inv_pos 4 hs.1.1.1.1
  have hk := k_has hz hb
  have hd : (mD Z B A C).Has P ((k z b + e z*f z b c^2)/h b+(z*a)^2) :=
    (div_has (hk.add ((e_has hz).mul (sq_has (f_has hz hb hc)))) hi).add (sq_has (hz.mul ha))
  have ht : (mR Z B A C).Has P (ratio z b a c) := hd.sqrt 4 (hd.pos hs.1.1.2).le
  exact assembled F hx hr hz hb ha hc ht hu hv hi (hk.inv_pos 4 hs.1.1.1.2)
    (ht.inv_pos 4 hs.1.2) ((ht.add (h1 P)).inv_pos 4 hs.2)


def reserve : ℝ := 1/100

def rangeError : ℝ := 1/100000000

def discount (d : ℝ) (H : Form) : Form := ⟨H.xx-reserve,H.yy,H.zz,H.xy,H.xz-d,H.yz⟩

def Mat.discount (H : Mat) : Mat := ⟨H.xx -ₘ rat 1 100,H.yy,H.zz,H.xy,H.xz.spread 11259000,H.yz⟩

theorem Mat.Has.discounted {H : Mat} {h : Form} (hh : H.Has P h)
    {d : ℝ} (hd : |d| ≤ rangeError) :
    H.discount.Has P (Taylor.discount d h) := by
  have hu : (rat 1 100).Has P reserve := by
    simpa only [Int.cast_one,Nat.cast_ofNat,reserve] using rat_has P 1 (show 0 < 100 by decide)
  have he : |h.xz-d-h.xz| * K ≤ (11259000:ℕ) := by
    rw [show h.xz-d-h.xz = -d by ring,abs_neg]
    delta rangeError at hd
    delta K
    norm_num
    linarith
  exact mat_has (hh.xx.sub hu) hh.yy hh.zz hh.xy (hh.xz.spread he) hh.yz

def shearModel (q : ℤ) := rat q 100000000

def verify : Test := fun F X R Z B A C q =>
  let A := A.spread 11259000
  safe Z B A C &&
  (assemble F X R Z B A C (mR Z B A C) (shearModel q.1) (shearModel q.2)).discount.test

theorem verify_spec {F : Frame} {q : ℤ × ℤ}
    (hx : X.Has P x) (hr : R.Has P r) (hz : Z.Has P z)
    (hb : B.Has P b) (ha : A.Has P a) (hc : C.Has P c)
    (h : verify F X R Z B A C q) (a' d : ℝ)
    (ha' : |a'-a| ≤ rangeError) (hd : |d| ≤ rangeError) :
    ∃ u v : ℝ, (discount d (F.reduced x r z b a' c (ratio z b a' c) u v)).Pos := by
  obtain ⟨hs,he⟩ := (Bool.and_eq_true _ _).mp h
  have hq (m : ℤ) := rat_has P m (show 0 < 100000000 by decide)
  have ha'' := ha.spread (y := a') (e := 11259000) (by
    delta rangeError at ha'
    delta K
    norm_num
    linarith)
  exact ⟨_,_,((assemble_has F hx hr hz hb ha'' hc (hq q.1) (hq q.2) hs).discounted hd).pos he⟩

open Set
open Submission.Lib.CliffordWindow (center)
open Submission.Lib.CliffordAngular.Angular (dr dt)
open Submission.Lib.CliffordGaussianLower.Road (Cell axis)

def Strong (F : Frame) (c : Cell) : Prop :=
  ∀ r ∈ Ico c.a c.b, 0 < r → r < 1 → ∀ z ∈ Ioo (0:ℝ) 1, ∀ b a y : ℝ,
    |b - center (r,z)| ≤ 1/100000 →
    |a - 2*r*(1-r)*dr center (r,z)| ≤ 1/10000 →
    |y - dt center (r,z)| ≤ 1/10000 →
    ∀ a' d : ℝ, |a'-a| ≤ rangeError → |d| ≤ rangeError →
    ∃ U V : ℝ, (discount d (F.reduced (axis c r) r z b a' y (ratio z b a' y) U V)).Pos

theorem strong_of_pass {F : Frame} {c : Cell} (m : Mesh) (h : pass verify F c m) :
    Strong F c := by
  intro r hr hr0 hr1 z hz b a y hb ha hy
  obtain ⟨he,hs⟩ := (Bool.and_eq_true _ _).mp h
  have ht := covers_spec he hr
  have hz' : z ∈ Ico (atCoord 0) (atCoord D) := by
    simpa only [atCoord,Nat.cast_zero,zero_div,div_self D_pos.ne',mem_Ico] using
      (show 0 ≤ z ∧ z < 1 from ⟨hz.1.le,hz.2⟩)
  obtain ⟨l,u,L,hl,ht'⟩ := strips_cover hs ht
  obtain ⟨i,j,q,hq,hz''⟩ := strips_cover hl hz'
  obtain ⟨P,hT,hZ⟩ := point_of_mem ht' hz''
  obtain ⟨hB,hA,hC⟩ := enclose_has hr0 hT hZ hb ha hy
  have hR := recover_has hT ⟨hr0.le,hr1.le⟩
  exact verify_spec (axis_has hR hr) hR hZ hB hA hC hq

theorem form_lower {d : ℝ} {H : Form} (hh : (discount d H).Pos) (x y z : ℝ) :
    reserve*x^2 + 2*d*x*z ≤ H.eval x y z := by
  have h := ((discount d H).strict hh x y z).1
  dsimp only [discount,Road.Form.eval] at h ⊢
  linarith

end Submission.Lib.CliffordGaussianLower.Taylor
