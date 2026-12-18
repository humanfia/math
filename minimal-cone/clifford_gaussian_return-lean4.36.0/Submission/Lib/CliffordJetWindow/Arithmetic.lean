import Submission.Lib.CliffordPacked
import Submission.Lib.CliffordJetTable
import Submission.Lib.CliffordWindowBounds

/-! # A certified comparison in the radial variable

Use Taylor models on short segments in s. Keep angular modes separate,
so the full angular interval uses only |Tⱼ| ≤ 1 and |T'ⱼ| ≤ j².
To avoid amplifying roundoff in the radial calculation, evaluate Chebyshev
polynomials and their derivatives by doubling indices.
-/

open Submission.Lib.CliffordPacked
open Submission.Lib.CliffordWindow (coeff)
open Submission.Lib.CliffordAngular.Spectral (cheb)
set_option autoImplicit false
namespace Submission.Lib.CliffordJetWindow

abbrev grid : Grid := ⟨12,0⟩
abbrev M := Model grid

def ratio (i : ℤ) (d : ℕ) : M := Model.frac grid i.toNat (-i).toNat d
def unit : M := Model.one grid
def nilM : M := Model.atom grid 0 0 0

structure Dual where
  v : M
  d : M

def Dual.plus (a b : Dual) := Dual.mk (a.v.add b.v) (a.d.add b.d)

def Dual.combine (a b c : Dual) :=
  Dual.mk (((a.v.mul b.v).times 2).sub c.v)
    ((((a.d.mul b.v).add (a.v.mul b.d)).times 2).sub c.d)

def Dual.byConst (a : Dual) (c : M) := Dual.mk (a.v.mul c) (a.d.mul c)

def init (s : M) := Dual.mk ((s.times 2).sub unit) (unit.times 2)

def atMostOne (s : M) (n : ℕ) : Dual :=
  if n = 0 then ⟨unit,nilM⟩ else init s

def basis (s : M) (h n : ℕ) : Dual :=
  Nat.rec (motive := fun _ => ℕ → Dual) (atMostOne s)
    (fun k f m => if m = k+2 then
      (f (k+2-(k+2)/2)).combine (f ((k+2)/2)) (atMostOne s ((k+2)%2))
      else f m) h n

def accumulate {α : Type} (add : α → α → α) (zero : α) (f : ℕ → α) (n : ℕ) : α :=
  Nat.rec (motive := fun _ => α) zero (fun k a => add a (f k)) n

def row {n : ℕ} [NeZero n] (c : Fin n → ℤ) (d : ℕ) (s : M) : Dual :=
  accumulate Dual.plus ⟨nilM,nilM⟩ (fun i =>
    (basis s 34 i).byConst (ratio (c (Fin.ofNat _ i)) d)) n

def outer (i : Fin 16) (j : Fin 20) : ℤ :=
  if h : i.val < 12 then coeff ⟨i.val,h⟩ j else 0

def trialRow (s : M) (i : ℕ) := row (CliffordJetTable.B (Fin.ofNat _ i)) (2^44) s
def centerRow (w : M) (i : ℕ) := row (outer (Fin.ofNat _ i)) 1000000000 w

def speed (s : M) :=
  let q := unit.add (s.mul (ratio 3 2))
  ((unit.sub s).mul q).mul ((q.add ((s.mul (unit.sub s)).times 3)).inv 4 1)

def factor (s : M) :=
  let q := unit.add (s.mul (ratio 3 2))
  let n := (ratio 5 4).mul (q.mul q)
  n.mul (((unit.sub s).add (s.mul n)).inv 4 1)

def error (s : M) (i : ℕ) :=
  let g := factor s
  let w := s.mul g
  let m := g.sqrt 4
  let b := trialRow s i
  let c := centerRow w i
  let v := b.v.sub (m.mul c.v)
  let t := (speed s).mul (b.v.add ((s.mul b.d).times 2))
  let u := (m.mul (unit.sub w)).mul (c.v.add ((w.mul c.d).times 2))
  Dual.mk v (t.sub u)

def total (f : ℕ → ℕ) := accumulate Nat.add 0 f 16

def vCap (s : M) := total fun i => (error s i).v.top
def dCap (s : M) := total fun i => (error s i).d.top
def zCap (s : M) := total fun i => (error s i).v.top * (4*i^2)
def edgeCap (s : M) :=
  let t := accumulate Model.add nilM (fun i => (trialRow s i).v) 16
  (s.mul (t.mul t)).top

def check (s : M) : Bool :=
  decide (vCap s * 10^6 ≤ 8*K ∧ dCap s * 10^6 ≤ 94*K ∧
    zCap s * 10^6 ≤ 94*K ∧ edgeCap s * 1000 ≤ 985*K)

def segment (n i : ℕ) : M :=
  (Model.frac grid (2*i+1) 0 (2*n)).add ((Model.X grid).mul (Model.frac grid 1 0 (2*n)))

end Submission.Lib.CliffordJetWindow
