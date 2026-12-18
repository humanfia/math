import Submission.Obl.Clifford__triangleSliceInner.Taylor.Cover
import Submission.Obl.Clifford__triangleSliceInner.Taylor.Local

/-! # A test on one rectangle

Apply the suggested change of variables before subtracting the squares.
The smaller coefficients in the rows of the transformed matrix keep
losses from truncation and from the window small. -/

open Submission.Lib.CliffordPacked
open Submission.Lib.CliffordSliceDual (e f h k)
open Submission.Lib.CliffordSliceSchur (ratio Y J)
open Submission.Obl.Clifford__triangleSliceInner.Road (Frame)
set_option autoImplicit false
namespace Submission.Obl.Clifford__triangleSliceInner.Taylor
attribute [local irreducible] Model.mul Model.add Model.times Model.neg Model.sub Model.inv
  Model.sqrt Model.Has column localMat weightY weightJ halfArg radius ih kernel

def reduced (F : Frame) (X R Z B A C T U V : M) : Mat :=
  let E := (nat 1).sub (sq Z)
  let L := E.mul (B.add ((Z.times 2).mul C))
  let H := kernel R Z
  let I := T.inv 4 0
  let v := ((nat 4).add T).add (((sq A).sub ((sq B).times 6)).mul I)
  let w := E.mul (weightY Z B A C T)
  let M₀ := (localMat F X R Z v w).shear U V
  let y := halfArg F.Q X Z
  let x := (halfArg F.P X Z).add (U.mul y)
  let t := (halfArg F.D X Z).add (V.mul y)
  let P : Vector := ⟨(((B.times 2).mul A).mul I).neg,nat 0,H⟩
  let S : Vector := ⟨x,y,t⟩
  let W : Vector := ⟨(weightJ Z B A C T).sub (L.mul x),(L.mul y).neg,
    ((Z.mul A).mul H).neg.sub (L.mul t)⟩
  ((M₀.remove (T.mul (ih B)) P).remove (T.mul E) S).remove (T.mul ((denom Z B).inv 4 0)) W

theorem reduced_has {F : Frame} {p : Point} {X R Z B A C T U V : M}
    {x r z b a c t u v : ℝ} (hx : X.Has p x) (hr : R.Has p r) (hz : Z.Has p z)
    (hb : B.Has p b) (ha : A.Has p a) (hc : C.Has p c) (ht : T.Has p t)
    (hu : U.Has p u) (hv : V.Has p v) (hk : (denom Z B).positive) (hp : T.positive) :
    (reduced F X R Z B A C T U V).Has p (F.reduced x r z b a c t u v) := by
  have hi := ht.inv_pos 4 hp
  have hsix : ((sq B).times 6).Has p (6*b^2) := by simpa [sq] using hb.sq.times_left 6
  have h4 : (nat 4).Has p 4 := by simpa using nat_has p 4
  have he := e_has hz
  have hm := local_has F hx hr hz ((h4.add ht).add (quotient (ha.sq.sub hsix) hi))
    (he.mul (y_has hz hb ha hc ht (ht.pos hp)))
  have hl := he.mul (f_has hz hb hc)
  have hh := kernel_has hr hz
  have hy := halfArg_has F.Q hx hz
  have h₁ := (halfArg_has F.P hx hz).add (hu.mul hy)
  have h₂ := (halfArg_has F.D hx hz).add (hv.mul hy)
  have hP := Vector.Has.mk (quotient ((two hb).mul ha) hi).neg (hasZero p) hh
  have hS := Vector.Has.mk h₁ hy h₂
  have hW := Vector.Has.mk ((j_has hz hb ha hc ht hp).sub (hl.mul h₁)) (hl.mul hy).neg
    (((hz.mul ha).mul hh).neg.sub (hl.mul h₂))
  have h₃ := (hm.shear hu hv).remove (quotient ht (h_has hb)) hP
  exact (h₃.remove (ht.mul he) hS).remove (quotient ht ((k_has hz hb).inv_pos 4 hk)) hW

def verify : Test := fun F X R Z B A C q =>
  let T := radius Z B A C
  (denom Z B).positive && T.positive &&
    (reduced F X R Z B A C T (rat q.1 1000000) (rat q.2 1000000)).test

theorem valid : Valid verify := by
  intro F p X R Z B A C x r z b a c q hx hr hz hb ha hc he hs
  simp only [verify,Bool.and_eq_true] at hs
  have ht := radius_has hz hb ha hc he hs.1.1
  have hu := rat_has p q.1 (by decide : 0 < 1000000)
  have hv := rat_has p q.2 (by decide : 0 < 1000000)
  exact ⟨_,_,(reduced_has (F := F) hx hr hz hb ha hc ht hu hv hs.1.1 hs.1.2).pos hs.2⟩

end Submission.Obl.Clifford__triangleSliceInner.Taylor
