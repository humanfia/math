import Submission.Obl.Clifford__triangleSliceInner.Taylor.Columns
import Submission.Obl.Clifford__triangleSliceInner.Taylor.Matrix

/-! # Polynomial coefficients for a rectangular angular test -/

open Submission.Lib.CliffordPacked
open Submission.Lib.CliffordSliceDual (e)
open Submission.Lib.CliffordSliceSchur (Y)
open Submission.Obl.Clifford__triangleSliceInner.Road (Frame)
set_option autoImplicit false
namespace Submission.Obl.Clifford__triangleSliceInner.Taylor
attribute [local irreducible] Model.mul Model.add Model.times Model.neg Model.sub Model.inv Model.sqrt Model.Has column

variable {u : Point} {R Z X : M} {r z x : ℝ}

def sixth (Z : M) := (sq (sq Z)).mul (sq Z)
def mix (R : M) := (rat 1 8).add ((R.times 2).mul ((nat 1).sub R))
def kernel (R Z : M) :=
  (((nat 1).sub (mix R)).times 3).add (((mix R).times 9).mul (sixth Z))
def rate (R Z : M) :=
  (((R.times 4).mul ((nat 1).sub R)).mul ((nat 1).sub (R.times 2))).mul
    (((sixth Z).times 9).sub (nat 3))

theorem sixth_has (hz : Z.Has u z) : (sixth Z).Has u (z^6) := by
  rw [show z^6 = (z^2)^2*z^2 by ring]
  exact hz.sq.sq.mul hz.sq

theorem nine {A : M} {a : ℝ} (ha : A.Has u a) : (A.times 9).Has u (9*a) := by
  simpa using ha.times_left 9

theorem kernel_has (hr : R.Has u r) (hz : Z.Has u z) :
    (kernel R Z).Has u (Barrier.h r z) := by
  have h : (rat 1 8).Has u (1/8) := by simpa using rat_has u 1 (by decide : 0 < 8)
  have hm := h.add ((two hr).mul ((hasOne u).sub hr))
  exact (three ((hasOne u).sub hm)).add ((nine hm).mul (sixth_has hz))

theorem rate_has (hr : R.Has u r) (hz : Z.Has u z) :
    (rate R Z).Has u (Barrier.hdot r z) := by
  have h : (nat 3).Has u 3 := by simpa using nat_has u 3
  exact (((four hr).mul ((hasOne u).sub hr)).mul ((hasOne u).sub (two hr))).mul
    ((nine (sixth_has hz)).sub h)

def halfArg (G : Road.Grid) (X Z : M) :=
  ((column G X Z).1.mul Z).mul (rat 1 2)

theorem halfArg_has (G : Road.Grid) (hx : X.Has u x) (hz : Z.Has u z) :
    (halfArg G X Z).Has u (G.atZ x z*z/2) := by
  have hi : (rat 1 2).Has u (2:ℝ)⁻¹ := by simpa using rat_has u 1 (by decide : 0 < 2)
  exact quotient ((column_has G hx hz).1.mul hz) hi

def scaled (G : Road.Grid) (X Z : M) :=
  ((nat 1).sub (sq Z)).mul (column G X Z).1

def scaledD (G : Road.Grid) (X Z : M) :=
  ((Z.times 2).neg.mul (column G X Z).1).add (((nat 1).sub (sq Z)).mul (column G X Z).2)

theorem scaled_has (G : Road.Grid) (hx : X.Has u x) (hz : Z.Has u z) :
    (scaled G X Z).Has u ((1-z^2)*G.atZ x z) ∧
    (scaledD G X Z).Has u (deriv (fun t => (1-t^2)*G.atZ x t) z) := by
  have he : HasDerivAt (fun t : ℝ => 1-t^2) (-(2*z)) z := by
    convert ((hasDerivAt_id' z).fun_pow 2).const_sub 1 using 1
    norm_num
  rw [(he.fun_mul (G.smooth x z).hasDerivAt).deriv]
  obtain ⟨hv,hd⟩ := column_has G hx hz
  exact ⟨(e_has hz).mul hv,((two hz).neg.mul hv).add ((e_has hz).mul hd)⟩

def localMat (F : Frame) (X R Z V W : M) : Mat :=
  let P := scaled F.P X Z
  let Q := scaled F.Q X Z
  let D := scaled F.D X Z
  let c := column F.C X Z
  let e := column F.E X Z
  let j := column F.J X Z
  let H := kernel R Z
  let t := fun G => Z.mul (scaledD G X Z)
  ⟨(V.sub ((W.times 2).mul (halfArg F.P X Z))).sub
      (((P.times 3).add (t F.P)).add ((H.times 2).mul Q)),
   (c.1.times 3).sub (Z.mul c.2), ((j.1.times 3).add (Z.mul j.2)).neg,
   (W.neg.mul (halfArg F.Q X Z)).sub ((t F.Q).add (H.mul c.1)),
   (W.neg.mul (halfArg F.D X Z)).sub
      ((((D.times 3).add (t F.D)).add (H.mul e.1)).add (rate R Z)),
   (Z.mul e.2).neg⟩

theorem local_has (F : Frame) (hx : X.Has u x) (hr : R.Has u r) (hz : Z.Has u z)
    {V W : M} {v w : ℝ} (hv : V.Has u v) (hw : W.Has u w) :
    (localMat F X R Z V W).Has u (Road.localForm (F.field x) r z v w (F.arg x z)) := by
  obtain ⟨p,p'⟩ := scaled_has F.P hx hz
  obtain ⟨q,q'⟩ := scaled_has F.Q hx hz
  obtain ⟨d,d'⟩ := scaled_has F.D hx hz
  obtain ⟨c,c'⟩ := column_has F.C hx hz
  obtain ⟨s,s'⟩ := column_has F.E hx hz
  obtain ⟨j,j'⟩ := column_has F.J hx hz
  have h := kernel_has hr hz
  have h₁ := (hv.sub ((two hw).mul (halfArg_has F.P hx hz))).sub
    (((three p).add (hz.mul p')).add ((two h).mul q))
  have h₂ := (three c).sub (hz.mul c')
  have h₃ := ((three j).add (hz.mul j')).neg
  have h₄ := (hw.neg.mul (halfArg_has F.Q hx hz)).sub ((hz.mul q').add (h.mul c))
  have h₅ := (hw.neg.mul (halfArg_has F.D hx hz)).sub
    ((((three d).add (hz.mul d')).add (h.mul s)).add (rate_has hr hz))
  exact Mat.Has.mk h₁ h₂ h₃ h₄ h₅ (hz.mul s').neg

end Submission.Obl.Clifford__triangleSliceInner.Taylor
