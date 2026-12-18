import Submission.Obl.Clifford__triangleSliceInner.Taylor.Sign

/-! # Verified operations on the matrix in the Schur bound -/

open Submission.Lib.CliffordPacked
open Submission.Lib.CliffordSliceDual (e f h k)
open Submission.Lib.CliffordSliceSchur
open Submission.Obl.Clifford__triangleSliceInner.Road (Row Form Frame)
set_option autoImplicit false

namespace Submission.Obl.Clifford__triangleSliceInner.Taylor
attribute [local irreducible] Model.mul Model.add Model.times Model.neg Model.sub Model.inv Model.sqrt Model.Has

structure Vector where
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

inductive Vector.Has : Vector → Point → Row → Prop where
  | mk {X Y Z : M} {u : Point} {x y z : ℝ} :
    X.Has u x → Y.Has u y → Z.Has u z → Vector.Has ⟨X,Y,Z⟩ u ⟨x,y,z⟩

inductive Mat.Has : Mat → Point → Form → Prop where
  | mk {X Y Z A B D : M} {u : Point} {x y z a b d : ℝ} :
    X.Has u x → Y.Has u y → Z.Has u z → A.Has u a → B.Has u b → D.Has u d →
      Mat.Has ⟨X,Y,Z,A,B,D⟩ u ⟨x,y,z,a,b,d⟩

variable {u : Point} {A B T : M} {a b t : ℝ} {H : Mat} {L : Form}

theorem two (ha : A.Has u a) : (A.times 2).Has u (2*a) := by
  simpa using ha.times_left 2
theorem three (ha : A.Has u a) : (A.times 3).Has u (3*a) := by
  simpa using ha.times_left 3
theorem four (ha : A.Has u a) : (A.times 4).Has u (4*a) := by
  simpa using ha.times_left 4
theorem hasOne (p : Point) : (nat 1).Has p 1 := by simpa using nat_has p 1
theorem hasZero (p : Point) : (nat 0).Has p 0 := by simpa using nat_has p 0
theorem quotient (ha : A.Has u a) (hb : B.Has u b⁻¹) : (A.mul B).Has u (a/b) := by
  rw [div_eq_mul_inv]
  exact ha.mul hb

namespace Mat

def shear (H : Mat) (A B : M) : Mat :=
  ⟨(H.xx.add ((A.times 2).mul H.xy)).add ((sq A).mul H.yy),H.yy,
   (H.zz.add ((B.times 2).mul H.yz)).add ((sq B).mul H.yy), H.xy.add (A.mul H.yy),
   ((H.xz.add (A.mul H.yz)).add (B.mul H.xy)).add ((A.mul B).mul H.yy),
   H.yz.add (B.mul H.yy)⟩

theorem Has.shear (hh : H.Has u L) (ha : A.Has u a) (hb : B.Has u b) :
    (H.shear A B).Has u (L.shear a b) := by
  cases hh
  rename_i xx yy zz xy xz yz
  exact ⟨(xx.add ((two ha).mul xy)).add (ha.sq.mul yy),yy,
    (zz.add ((two hb).mul yz)).add (hb.sq.mul yy),xy.add (ha.mul yy),
    ((xz.add (ha.mul yz)).add (hb.mul xy)).add ((ha.mul hb).mul yy),
    yz.add (hb.mul yy)⟩

def remove (H : Mat) (T : M) (w : Vector) : Mat :=
  ⟨H.xx.sub (T.mul (sq w.x)),H.yy.sub (T.mul (sq w.y)),H.zz.sub (T.mul (sq w.z)),
    H.xy.sub ((T.mul w.x).mul w.y),H.xz.sub ((T.mul w.x).mul w.z),H.yz.sub ((T.mul w.y).mul w.z)⟩

theorem Has.remove (hh : H.Has u L) (ht : T.Has u t) {w : Vector} {r : Row} (hw : w.Has u r) :
    (H.remove T w).Has u (L.remove t r) := by
  cases hh
  rename_i xx yy zz xy xz yz
  cases hw
  rename_i x y z
  exact ⟨xx.sub (ht.mul x.sq),yy.sub (ht.mul y.sq),zz.sub (ht.mul z.sq),
    xy.sub ((ht.mul x).mul y),xz.sub ((ht.mul x).mul z),yz.sub ((ht.mul y).mul z)⟩

def minor (H : Mat) := (H.yy.mul H.zz).sub (sq H.yz)
def det (H : Mat) :=
  (((H.xx.mul H.minor).add (((H.xy.times 2).mul H.xz).mul H.yz)).sub
    (H.yy.mul (sq H.xz))).sub (H.zz.mul (sq H.xy))
def test (H : Mat) := Sign.test H.yy && Sign.test H.minor && Sign.test H.det

theorem Has.pos (hh : H.Has u L) (ht : H.test) : L.Pos := by
  cases hh
  rename_i xx yy zz xy xz yz
  have hm := (yy.mul zz).sub yz.sq
  have hd := (((xx.mul hm).add (((two xy).mul xz).mul yz)).sub
    (yy.mul xz.sq)).sub (zz.mul xy.sq)
  simp only [test,Bool.and_eq_true] at ht
  exact ⟨Sign.pos yy ht.1.1,Sign.pos hm ht.1.2,Sign.pos hd ht.2⟩

end Mat

def radius (Z B A C : M) : M :=
  let F := B.add ((Z.times 2).mul C)
  let E := (nat 1).sub (sq Z)
  let D := (nat 1).sub ((sq Z).mul (sq (sq B)))
  let H := (nat 1).add (sq B)
  (((D.add (E.mul (sq F))).mul (H.inv 4 K)).add (sq (Z.mul A))).sqrt 4

def denom (Z B : M) := (nat 1).sub ((sq Z).mul (sq (sq B)))
def ih (B : M) := ((nat 1).add (sq B)).inv 4 K

variable {Z C R : M} {z c r : ℝ}

theorem h_has (hb : B.Has u b) : (ih B).Has u (h b)⁻¹ :=
  ((hasOne u).add hb.sq).inv 4 (by decide : 0 < K)
    (le_mul_of_one_le_left Model.K_pos.le (le_add_of_nonneg_right (sq_nonneg _)))

theorem e_has (hz : Z.Has u z) : ((nat 1).sub (sq Z)).Has u (e z) :=
  (hasOne u).sub hz.sq

theorem k_has (hz : Z.Has u z) (hb : B.Has u b) :
    (denom Z B).Has u (k z b) := by
  delta k
  rw [show b^4 = (b^2)^2 by ring]
  exact (hasOne u).sub (hz.sq.mul hb.sq.sq)

theorem f_has (hz : Z.Has u z) (hb : B.Has u b) (hc : C.Has u c) :
    (B.add ((Z.times 2).mul C)).Has u (f z b c) :=
  hb.add ((two hz).mul hc)

theorem radius_has (hz : Z.Has u z) (hb : B.Has u b) (ha : A.Has u a)
    (hc : C.Has u c) (he : 0 ≤ e z) (hd : (denom Z B).positive) :
    (radius Z B A C).Has u (ratio z b a c) := by
  have hk := k_has hz hb
  have hh := (quotient (hk.add ((e_has hz).mul (f_has hz hb hc).sq)) (h_has hb)).add
    (hz.mul ha).sq
  have hp := hk.pos hd
  have h₀ : 0 < h b := by delta h; positivity
  exact hh.sqrt 4 (by positivity)

def weightY (Z B A C R : M) :=
  let E := (nat 1).sub (sq Z)
  let L := (((E.times 4).mul C).mul (B.add (Z.mul C))).mul (ih B)
  (L.add (Z.mul ((sq A).sub (sq B)))).mul ((R.add (nat 1)).inv 4 K)

theorem y_has (hz : Z.Has u z) (hb : B.Has u b) (ha : A.Has u a) (hc : C.Has u c)
    (hr : R.Has u r) (hp : 0 < r) :
    (weightY Z B A C R).Has u (Y z b a c r) := by
  have hi := (hr.add (hasOne u)).inv 4 (by decide : 0 < K)
    (le_mul_of_one_le_left Model.K_pos.le (le_add_of_nonneg_left hp.le))
  have hl := quotient (((four (e_has hz)).mul hc).mul (hb.add (hz.mul hc))) (h_has hb)
  exact quotient (hl.add (hz.mul (ha.sq.sub hb.sq))) hi

def weightJ (Z B A C R : M) :=
  let E := (nat 1).sub (sq Z)
  let L := (nat 1).add ((((sq B).times 2).add (sq A)).mul (R.inv 4 0))
  (((Z.mul B).mul L).add (B.mul (weightY Z B A C R))).sub ((E.times 2).mul C)

theorem j_has (hz : Z.Has u z) (hb : B.Has u b) (ha : A.Has u a) (hc : C.Has u c)
    (hr : R.Has u r) (hp : R.positive) :
    (weightJ Z B A C R).Has u (J z b a c r) := by
  have hl := (hasOne u).add (quotient ((two hb.sq).add ha.sq) (hr.inv_pos 4 hp))
  exact (((hz.mul hb).mul hl).add (hb.mul (y_has hz hb ha hc hr (hr.pos hp)))).sub
    ((two (e_has hz)).mul hc)

end Submission.Obl.Clifford__triangleSliceInner.Taylor
