-- Adapted from: here:o046
import Submission.Lib.CliffordFixed.Block0
import Submission.Lib.CliffordFixed.Block1
import Submission.Lib.CliffordFixed.Block2
import Submission.Lib.CliffordFixed.Block3
import Submission.Lib.CliffordFixed.Block4
import Submission.Lib.CliffordFixed.Block5
import Submission.Lib.CliffordFixed.Block6
import Submission.Lib.CliffordFixed.Block7

/-! # A fixed polynomial on the Gaussian triangle

The 114 angular modes come from discrete projection in the Laurent
coefficient space of the 301 by 114 table of x0136 (3873358, o046).
For each mode j, the quotient rows from x0120 (d1258a3, o046)
encode the quotient by (4s)^(2j) at precision 720 after unscaling.
Here U(s,v) uses v=y². The square representation has v=s²x.
Only definitions are given here. Estimates are separate.
-/
open Submission.Lib.CliffordAngular.Spectral (cheb)
set_option autoImplicit false
set_option exponentiation.threshold 1024
noncomputable section
namespace Submission.Lib.CliffordFixed

def quotients := quotients0 ++ (quotients1 ++ (quotients2 ++ (quotients3 ++
  (quotients4 ++ (quotients5 ++ (quotients6 ++ quotients7))))))

/-- The angular Chebyshev polynomial multiplied by s^(2j). -/
def homogeneous : ℕ → ℝ × ℝ → ℝ
  | 0,_ => 1
  | 1,p => 2*p.2-p.1^2
  | n+2,p => 2*(2*p.2-p.1^2) * homogeneous (n+1) p - p.1^4 * homogeneous n p

/-- Symmetric Laurent evaluation as in Series.lean of x0136 (o046). -/
def rest (i : ℕ) : List ℝ → ℝ → ℝ
  | [], _ => 0
  | a :: l, t => 2 * cheb (i+1) (2*t-1) * a + rest (i+1) l t

def radial (l : List ℤ) (s : ℝ) :=
  let a := l.map (Int.castRingHom ℝ)
  a.headD 0 + rest 0 a.tail s

def assemble : ℕ → List (List ℤ) → ℝ × ℝ → ℝ
  | _, [], _ => 0
  | j, q::Q, p => (if j = 0 then 1 else 2) * 4^(2*j) * homogeneous j p * radial q p.1 +
      assemble (j+1) Q p

/-- The polynomial with radial variable s and squared coordinate v. -/
def U (p : ℝ × ℝ) : ℝ := assemble 0 quotients p / 2^720

/-- The polynomial in triangle coordinates s and y. -/
def G (p : ℝ × ℝ) := U (p.1,p.2^2)

/-- The square function with variables s and x = z². -/
def F (p : ℝ × ℝ) := U (p.1,p.1^2*p.2)

end Submission.Lib.CliffordFixed
