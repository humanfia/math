import Submission.Lib.CliffordHeightOrder

/-! Exact rational arithmetic for the 32 chart intervals. The choice of the
polynomials and the interval bounds is due to x0200 on o074 (o109, 00:11Z).
We use unnormalized derivatives, with a binomial convolution at every product.
-/

namespace Submission.Obl.Clifford__trialChartBudget

abbrev Jet := ℕ → ℚ

def total (f : Jet) : ℕ → ℚ
  | 0 => 0
  | n+1 => total f n + f n

/-- Expose the small literal argument so the kernel shares recursive evaluations. -/
def memorise (a : Jet) : Jet
  | 0 => a 0
  | 1 => a 1
  | 2 => a 2
  | 3 => a 3
  | 4 => a 4
  | 5 => a 5
  | 6 => a 6
  | 7 => a 7
  | 8 => a 8
  | 9 => a 9
  | k+10 => a (k+10)

def conv (a b : Jet) : Jet := fun n =>
  total (fun i => (n.choose i : ℚ) * memorise a i * memorise b (n-i)) (n+1)

def move (a b : Jet) : Jet
  | 0 => a 0
  | j+1 => move (conv (fun i => a (i+1)) b) b j

/-- Each iteration determines one more derivative of the reciprocal,
using the equation (1/f) f = 1. -/
def recip (d : ℚ) (a : Jet) : ℕ → Jet
  | 0 => fun _ => 1 / d
  | k+1 => fun n => if n = 0 then 1 / d else
      total (fun i => (n.choose i : ℚ) * memorise (recip d a k) i * a (n-i)) n / d

/-- Use r² = f and 2r ≥ 8 to bound the square root. -/
def root (a : Jet) : ℕ → Jet
  | 0 => fun _ => 5/2 + a 0 / 10
  | k+1 => fun n => if n = 0 then 5/2 + a 0 / 10 else
      (a n + total (fun i => (n.choose (i+1) : ℚ) *
        memorise (root a k) (i+1) * memorise (root a k) (n-(i+1))) (n-1)) / 8

def cubic (b c d e : ℚ) : Jet
  | 0 => b
  | 1 => c
  | 2 => d
  | 3 => e
  | _+4 => 0

def vq (s : ℚ) := 1 + 3*s/2
def wq (s : ℚ) := 1 + 9*s/2 - 3*s^2
def lower (l u : ℚ) := 32 - 27*u + 15*(max l 0)^2 + 45*l^3/4
def upper (l u : ℚ) := 32 - 27*l + 15*u^2 + 45*u^3/4
def zq (u : ℚ) := u + 13/100000
def wmin (l u : ℚ) := min (wq l) (wq u)
def nv (l u : ℚ) := cubic (upper l u) 38 98 68
def hv (l : ℚ) := cubic (128 - 48*l - 5*(vq l)^3) 190 170 102
def uv (l : ℚ) := recip (vq l) (cubic 0 (3/2) 0 0) 9
def wv (l u : ℚ) := recip (wmin l u) (cubic 0 (451/100) 6 0) 9
def kv (l u : ℚ) : Jet := fun j => conv (nv l u) (conv (uv l) (uv l)) j / 5
def av (l u : ℚ) : Jet := fun j =>
  conv (conv (nv l u) (nv l u)) (conv (uv l) (wv l u)) j / 160
def cv (l u : ℚ) : Jet := fun j =>
  conv (hv l) (conv (kv l u) (wv l u)) j / 32
def bv (l u : ℚ) := conv (cubic (zq u) 1 0 0) (cv l u)
def yv (l u : ℚ) : Jet := fun j => max (av l u j) (bv l u j + kv l u j)
def rv (l u : ℚ) : Jet := fun j => conv (root (nv l u) 9) (uv l) j / (11/5)
def qv (l u : ℚ) := 5 * zq u * vq u ^ 2 / lower l u

def gj : Jet := fun j =>
  (![16/5,11/2,90,1600,70000,3000000,1200000000,500000000000,200000000000000,
    120000000000000000] : Fin 10 → ℚ) (Fin.ofNat 10 j)

def amp (l u : ℚ) := move (conv (rv l u) gj) (yv l u)

def lo (i : ℕ) : ℚ := i/32 - 13/100000
def hi (i : ℕ) : ℚ := (i+1)/32 + 6/100000

def Tests (l u : ℚ) : Prop :=
  0 < vq l ∧ 0 < wmin l u ∧ 16 ≤ lower l u ∧
  (∀ j : Fin 4, amp l u j ≤ 10^9 - 100) ∧
  ∀ j : Fin 8, qv l u * amp l u (j.val+2) +
    (j.val+2 : ℚ) * amp l u (j.val+1) ≤ 1000^(j.val+1)

local instance (l u : ℚ) : Decidable (Tests l u) := by unfold Tests; infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
theorem checked : ∀ i : Fin 32, Tests (lo i) (hi i) := by decide +kernel

end Submission.Obl.Clifford__trialChartBudget
