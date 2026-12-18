import Submission.Obl.Clifford__gaussianFirstBarrier.Enclose

/-! ## Numerical bounds for the diagonal maximum

The central patch has one row. In the remaining patches the close rows
have x ≤ 9e-6 and |b| ≤ .003, where one gains on the x drift. In the
other rows the quadratic part of the test gives the extra gain.
-/
set_option autoImplicit false
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Cartesian
open Angle (Step)
open N (dec)
open scoped Angle.Step N

structure Row where
  lo : N
  hi : N
  tip : Bool
  close : Bool
  amp : N

set_option maxRecDepth 4000
namespace Row
variable (a : Row)

def E := dec 5 7
def D₀ := dec 199 4
def cut := dec 9 6
def tiny := dec 3 3
def m : N := if a.tip then dec 18 9 else dec 21 9
def κ₀ : N := if a.tip then 3400000000 else 440000000000
def κ : N := if a.tip then 6600000000 else 1560000000000
def μ : N := if a.tip then 2000000000000000000000000000 else 200000000000000000000000000000000
def v : N := (if a.tip then dec 8 19 else dec 28 22) / a.m
def d : N := dec 32 4 / a.m
def tilt : N := dec 1 12 / a.m
def x : N := if a.close then cut else a.hi
def b : N := if a.close then tiny else dec 145 2
def mean : N := dec 5 1 * (1+a.b)
def far := !(a.tip || a.close)
def X₀ : N := if a.far then 0 else dec 198 4
def slack : N := if a.far then cut.floor (a.lo.diff cut) else 0
def grad : N := if (dec 18 3).val ≤ a.lo.val then dec 166 2 / a.lo else 625
def q₀ := a.lo.diff (dec 18 6)
def hess : N := if a.close then (1000+2*a.grad)/a.q₀ else 1000000
def w := N.diff 1 a.lo
def w₀ := N.diff 1 a.hi
def w₂ := a.w₀.floor a.w₀
def y₀ := D₀.floor a.w₂

def A : Step E a.κ := ⟨a.amp,a.v,a.grad,1+a.κ*a.v⟩
def U : Step E a.κ := ⟨a.grad,1,a.hess,a.d+a.tilt⟩
def V : Step E a.κ := ⟨a.grad,a.b,a.hess,a.d+a.tilt⟩
def T : Step E a.κ := ⟨a.hi,0,1,0⟩
def G : Step E a.κ :=
  let z : Step E a.κ := 1-(a.T*a.T)*(a.A*a.A*a.A*a.A)
  { z with start := 1 }
def trim (v : Step E a.κ) : Step E a.κ :=
  { v with rate := v.rate.smaller (2000+7*a.grad) }

def values : Factors (Step E a.κ) :=
  let h : Step E a.κ := ⟨a.hess,0,1000000000,0⟩
  ⟨a.T,a.T,⟨a.x,0,1,0⟩,.fixed a.hi,⟨a.w*a.w,0,2*a.w,0⟩,⟨N.diff 2 a.lo,0,1,0⟩,
   a.A,⟨a.grad,a.mean,a.hess,a.d⟩,⟨a.grad,a.mean,a.hess,a.tilt⟩,
   a.G,a.trim (a.A+2*a.T*a.U),a.trim (a.A-2*a.T*a.V),h,h,h,⟨1000000,0,2000000000,0⟩⟩

noncomputable section
def result : Terms (Step E a.κ) := terms a.values
def H := a.result.K*a.values.w-a.result.O*a.values.x
def J := a.result.K*(⟨a.w,0,1,0⟩ : Step E a.κ)*a.values.U
def g₁ := a.result.Y.slope/a.y₀
def g₂ := a.result.D.slope/D₀ + a.H.slope/a.w₂ +
  a.J.finish*a.J.finish/a.y₀ + a.J.slope/dec 14 2
def g := a.g₁.smaller a.g₂

def R := a.result.D.slope+a.g*a.result.D.finish
def L := a.result.S.cost+a.g*a.result.S.gap
def Z := 4*a.x*a.result.X.finish + 8*a.x*a.hi*a.result.B.finish + 4*a.hi*a.result.Y.finish
def S := ((N.floor 4 a.y₀).floor a.μ).floor a.m
def T₁ := 4*(a.result.X.slope+a.g*a.result.X.finish)*(a.κ+(a.d+a.tilt)) +
  8*a.hi*(a.result.B.slope+a.g*a.result.B.finish)*(a.κ*a.b+(a.d+a.tilt))
def T₂ := 8*a.result.B.finish*a.κ
def C₁ := a.T₁+20*(a.R*a.R/D₀)
def C₀ := a.L+20*a.R + (4*a.result.X.finish+8*a.hi*a.result.B.finish)*(a.d+a.tilt) +
  a.hi*(a.T₂*a.T₂) / (N.floor 2 a.S) + (dec 5 2+dec 64 1*a.Z)/a.m
def gain := ((N.floor 4 a.X₀).floor a.κ₀) + ((dec 25 2).floor a.S).floor a.slack

def provision : Prop :=
  ( (8:N).val ≤ a.amp.val ∨
    ((dec 18 3).val ≤ a.lo.val ∧ (6:N).val ≤ a.amp.val) ∨
    (dec 225 2).val ≤ ((a.amp.floor a.amp).floor a.lo).val ∨
    (a.close = true ∧ (1:N).val ≤ ((a.amp.floor a.amp).floor a.q₀).val) ) ∧
  0 < a.S.val ∧ 0 < a.y₀.val ∧ 0 < a.w₂.val ∧
  a.g.val ≤ (10000000000000000 : N).val ∧
  a.result.L.start.val ≤ (10000:N).val ∧ a.result.L.finish.val ≤ (10000:N).val ∧
  a.result.L.rate.val ≤ (10000000000000000:N).val ∧ a.result.L.slope.val ≤ (10000000000000000:N).val ∧
  a.C₁.val ≤ ((dec 75 2).floor a.S).val ∧ a.C₀.val < a.gain.val

scoped instance : Decidable a.provision := by unfold provision; infer_instance
end
end Row
end Submission.Obl.Clifford__gaussianFirstBarrier.Cartesian
