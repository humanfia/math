import Submission.Lib.CliffordGaussianLower.Taylor.Powers

/-! # Enclosures of sheared quadratic forms -/

open Submission.Lib.CliffordPacked
open Submission.Lib.CliffordSliceDual (h k e f)
open Submission.Lib.CliffordGaussianLower.Road (Row Form Frame localForm)
open Submission.Lib.CliffordPackedWindow
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordGaussianLower.Taylor

local infixl:65 " +ₘ " => Model.add
local infixl:65 " -ₘ " => Model.sub
local infixl:70 " *ₘ " => Model.mul

variable {u : Point} {X Y : M} {x y : ℝ}
attribute [local irreducible] Model.Has Model.add Model.sub Model.mul Model.neg Model.times Model.inv Model.frac Model.sqrt
set_option maxHeartbeats 90000

theorem t2 (h : X.Has u x) : (X.times 2).Has u (2*x) := by
  simpa only [Nat.cast_ofNat] using h.times_left 2
theorem t3 (h : X.Has u x) : (X.times 3).Has u (3*x) := by
  simpa only [Nat.cast_ofNat] using h.times_left 3
theorem t4 (h : X.Has u x) : (X.times 4).Has u (4*x) := by
  simpa only [Nat.cast_ofNat] using h.times_left 4
theorem t6 (h : X.Has u x) : (X.times 6).Has u (6*x) := by
  simpa only [Nat.cast_ofNat] using h.times_left 6
theorem t9 (h : X.Has u x) : (X.times 9).Has u (9*x) := by
  simpa only [Nat.cast_ofNat] using h.times_left 9
theorem h0 (u : Point) : (nat 0).Has u 0 := by simpa using nat_has u 0
theorem h1 (u : Point) : (nat 1).Has u 1 := by simpa using nat_has u 1
theorem h3 (u : Point) : (nat 3).Has u 3 := by simpa using nat_has u 3
theorem h4 (u : Point) : (nat 4).Has u 4 := by simpa using nat_has u 4
theorem half (h : X.Has u x) : (X *ₘ rat 1 2).Has u (x/2) := by
  simpa only [Int.cast_one,Nat.cast_ofNat,mul_one_div] using
    h.mul (rat_has u 1 (show 0 < 2 by decide))

structure Vec where
  x : M
  y : M
  z : M

structure Mat where
  xx : M
  yy : M
  zz : M
  xy : M
  xz : M
  yz : M

structure Vec.Has (V : Vec) (u : Point) (v : Row) : Prop where
  x : V.x.Has u v.x
  y : V.y.Has u v.y
  z : V.z.Has u v.z

structure Mat.Has (H : Mat) (u : Point) (a : Form) : Prop where
  xx : H.xx.Has u a.xx
  yy : H.yy.Has u a.yy
  zz : H.zz.Has u a.zz
  xy : H.xy.Has u a.xy
  xz : H.xz.Has u a.xz
  yz : H.yz.Has u a.yz

theorem mat_has {a b c d e f : M} {A B C D E F : ℝ}
    (ha : a.Has u A) (hb : b.Has u B) (hc : c.Has u C)
    (hd : d.Has u D) (he : e.Has u E) (hf : f.Has u F) :
    Mat.Has ⟨a,b,c,d,e,f⟩ u ⟨A,B,C,D,E,F⟩ := ⟨ha,hb,hc,hd,he,hf⟩

theorem vec_has {a b c : M} {A B C : ℝ} (ha : a.Has u A) (hb : b.Has u B) (hc : c.Has u C) :
    Vec.Has ⟨a,b,c⟩ u ⟨A,B,C⟩ := ⟨ha,hb,hc⟩

variable {H : Mat} {a : Form}

def Mat.shear (h : Mat) (p q : M) : Mat :=
  ⟨h.xx +ₘ p.times 2 *ₘ h.xy +ₘ sq p *ₘ h.yy, h.yy,
   h.zz +ₘ q.times 2 *ₘ h.yz +ₘ sq q *ₘ h.yy, h.xy +ₘ p *ₘ h.yy,
   h.xz +ₘ p *ₘ h.yz +ₘ q *ₘ h.xy +ₘ p *ₘ q *ₘ h.yy, h.yz +ₘ q *ₘ h.yy⟩

theorem Mat.Has.shear (ha : H.Has u a) (hp : X.Has u x) (hq : Y.Has u y) :
    (H.shear X Y).Has u (a.shear x y) :=
  mat_has ((ha.xx.add ((t2 hp).mul ha.xy)).add ((sq_has hp).mul ha.yy)) ha.yy
    ((ha.zz.add ((t2 hq).mul ha.yz)).add ((sq_has hq).mul ha.yy))
    (ha.xy.add (hp.mul ha.yy))
    (((ha.xz.add (hp.mul ha.yz)).add (hq.mul ha.xy)).add ((hp.mul hq).mul ha.yy))
    (ha.yz.add (hq.mul ha.yy))

def Mat.remove (h : Mat) (m : M) (v : Vec) : Mat :=
  ⟨h.xx -ₘ m *ₘ sq v.x,h.yy -ₘ m *ₘ sq v.y,h.zz -ₘ m *ₘ sq v.z,
    h.xy -ₘ m *ₘ v.x *ₘ v.y,h.xz -ₘ m *ₘ v.x *ₘ v.z,h.yz -ₘ m *ₘ v.y *ₘ v.z⟩

theorem Mat.Has.remove {V : Vec} {v : Row} (ha : H.Has u a) (hm : X.Has u x) (hv : V.Has u v) :
    (H.remove X V).Has u (a.remove x v) :=
  mat_has (ha.xx.sub (hm.mul (sq_has hv.x))) (ha.yy.sub (hm.mul (sq_has hv.y)))
    (ha.zz.sub (hm.mul (sq_has hv.z))) (ha.xy.sub ((hm.mul hv.x).mul hv.y))
    (ha.xz.sub ((hm.mul hv.x).mul hv.z)) (ha.yz.sub ((hm.mul hv.y).mul hv.z))

def Mat.minor (h : Mat) := h.yy *ₘ h.zz -ₘ sq h.yz
def Mat.det (h : Mat) :=
  h.xx *ₘ h.minor +ₘ h.xy.times 2 *ₘ h.xz *ₘ h.yz -ₘ h.yy *ₘ sq h.xz -ₘ h.zz *ₘ sq h.xy

def Mat.test (h : Mat) := h.yy.positive && h.minor.positive && h.det.positive

theorem Mat.Has.minor (ha : H.Has u a) : H.minor.Has u a.minor :=
  (ha.yy.mul ha.zz).sub (sq_has ha.yz)
theorem Mat.Has.det (ha : H.Has u a) : H.det.Has u a.det :=
  (((ha.xx.mul ha.minor).add (((t2 ha.xy).mul ha.xz).mul ha.yz)).sub
    (ha.yy.mul (sq_has ha.xz))).sub (ha.zz.mul (sq_has ha.xy))

theorem Mat.Has.pos (ha : H.Has u a) (h : H.test) : a.Pos := by
  simp only [Mat.test,Bool.and_eq_true] at h
  exact ⟨ha.yy.pos h.1.1,ha.minor.pos h.1.2,ha.det.pos h.2⟩

def kernel (r z : M) :=
  let k := rat 1 8 +ₘ r.times 2 *ₘ (nat 1 -ₘ r)
  (nat 1 -ₘ k).times 3 +ₘ k.times 9 *ₘ sq (sq z *ₘ z)
def rate (r z : M) :=
  r.times 4 *ₘ (nat 1 -ₘ r) *ₘ (nat 1 -ₘ r.times 2) *ₘ
    ((sq (sq z *ₘ z)).times 9 -ₘ nat 3)

variable {R Z : M} {r z : ℝ}

theorem sixth (hz : Z.Has u z) : (sq (sq Z *ₘ Z)).Has u (z^6) := by
  rw [show z^6=(z^2*z)^2 by ring]
  exact sq_has ((sq_has hz).mul hz)

theorem kernel_has (hr : R.Has u r) (hz : Z.Has u z) :
    (kernel R Z).Has u (Barrier.h r z) := by
  have he : (rat 1 8).Has u (1/8) := by
    simpa using rat_has u 1 (show 0 < 8 by decide)
  have hk := he.add ((t2 hr).mul ((h1 u).sub hr))
  exact (t3 ((h1 u).sub hk)).add ((t9 hk).mul (sixth hz))

theorem rate_has (hr : R.Has u r) (hz : Z.Has u z) : (rate R Z).Has u (Barrier.hdot r z) :=
  (((t4 hr).mul ((h1 u).sub hr)).mul ((h1 u).sub (t2 hr))).mul
    ((t9 (sixth hz)).sub (h3 u))


def argModels (F : Frame) (X Z : M) : Vec :=
  ⟨(column F.P X Z).v *ₘ Z *ₘ rat 1 2,(column F.Q X Z).v *ₘ Z *ₘ rat 1 2,
    (column F.D X Z).v *ₘ Z *ₘ rat 1 2⟩

theorem argModels_has (F : Frame) (hx : X.Has u x) (hz : Z.Has u z) :
    (argModels F X Z).Has u (F.arg x z) :=
  vec_has (half ((column_has F.P hx hz).1.mul hz))
    (half ((column_has F.Q hx hz).1.mul hz))
    (half ((column_has F.D hx hz).1.mul hz))

def weighted (g : Road.Grid) (X Z : M) :=
  (Pair.one.sub ((Pair.input Z).mul (Pair.input Z))).mul (column g X Z)

theorem weighted_has (g : Road.Grid) (hx : X.Has u x) (hz : Z.Has u z) :
    (weighted g X Z).Has u (fun y => (1-y^2)*g.atZ x y) z := by
  have ht := Pair.input_has hz
  simp only [pow_two]
  exact ((Pair.one_has u z).sub (ht.mul ht)).mul (column_has g hx hz)

def baseMatrix (Z H Hd V Y : M) (T : Vec) (p q c d e j : Pair) : Mat :=
  ⟨V -ₘ Y.times 2 *ₘ T.x -ₘ (p.v.times 3 +ₘ Z *ₘ p.d +ₘ H.times 2 *ₘ q.v),
    c.v.times 3 -ₘ Z *ₘ c.d,(j.v.times 3 +ₘ Z *ₘ j.d).neg,
    Y.neg *ₘ T.y -ₘ (Z *ₘ q.d +ₘ H *ₘ c.v),
    Y.neg *ₘ T.z -ₘ (d.v.times 3 +ₘ Z *ₘ d.d +ₘ H *ₘ e.v +ₘ Hd),
    (Z *ₘ e.d).neg⟩

theorem baseMatrix_has {K L V : M} {v : ℝ} {T : Vec} {t : Row}
    {p q c d w j : Pair} {G : Barrier.Field}
    (hz : Z.Has u z) (hk : K.Has u (Barrier.h r z)) (hl : L.Has u (Barrier.hdot r z))
    (hv : V.Has u v) (hy : Y.Has u y) (ht : T.Has u t)
    (hp : p.Has u G.p z) (hq : q.Has u G.q z) (hc : c.Has u G.c z)
    (hd : d.Has u G.d z) (hw : w.Has u G.e z) (hj : j.Has u G.j z) :
    (baseMatrix Z K L V Y T p q c d w j).Has u (localForm G r z v y t) :=
  mat_has ((hv.sub ((t2 hy).mul ht.x)).sub
    (((t3 hp.1).add (hz.mul hp.2.1)).add ((t2 hk).mul hq.1)))
    ((t3 hc.1).sub (hz.mul hc.2.1))
    (((t3 hj.1).add (hz.mul hj.2.1)).neg)
    ((hy.neg.mul ht.y).sub ((hz.mul hq.2.1).add (hk.mul hc.1)))
    ((hy.neg.mul ht.z).sub ((((t3 hd.1).add (hz.mul hd.2.1)).add (hk.mul hw.1)).add hl))
    ((hz.mul hw.2.1).neg)

def localModels (F : Frame) (X R Z V Y : M) (T : Vec) : Mat :=
  baseMatrix Z (kernel R Z) (rate R Z) V Y T
    (weighted F.P X Z) (weighted F.Q X Z) (column F.C X Z)
    (weighted F.D X Z) (column F.E X Z) (column F.J X Z)

theorem localModels_has (F : Frame) {V : M} {v : ℝ} {T : Vec} {t : Row}
    (hx : X.Has u x) (hr : R.Has u r) (hz : Z.Has u z) (hv : V.Has u v)
    (hy : Y.Has u y) (ht : T.Has u t) :
    (localModels F X R Z V Y T).Has u (localForm (F.field x) r z v y t) :=
  baseMatrix_has (G := F.field x) hz (kernel_has hr hz) (rate_has hr hz) hv hy ht
    (weighted_has F.P hx hz) (weighted_has F.Q hx hz) (column_has F.C hx hz)
    (weighted_has F.D hx hz) (column_has F.E hx hz) (column_has F.J hx hz)

end Submission.Lib.CliffordGaussianLower.Taylor
