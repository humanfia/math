import Submission.Lib.CliffordTriangle
import Submission.Lib.CliffordAngular

/-! # A comparison function and second variation on the fixed Gaussian strip

The finite table specifies the center of a neighborhood in three scaled
jet coordinates. No claim about the residual, spectrum or proximity of
a solution is implicit in these definitions.
-/
open MeasureTheory Set
open Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordTriangle
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordWindow

/-- Numerators in the tensor Chebyshev basis. Rows index the angular
degree and columns the radial degree, both starting at zero. -/
def coeff : Fin 12 → Fin 20 → ℤ :=
  ![![1516960418, -606968560, 169842117, -69960941, 22885988, -10730346, 3687752, -1782273, 644339, -308210, 117012, -57714, 21143, -12874, 3661, -3507, 662, -1046, 168, -318],
    ![-38583520, -19472356, 15341613, -5856482, 239815, 188987, -718702, 529713, -340307, 248984, -121301, 86239, -39886, 25467, -12592, 6935, -3676, 1930, -930, 587],
    ![-1462558, -2035842, -94743, 769499, 228771, -22572, 32411, -13619, 3989, 6893, 2041, 4781, 349, 989, -335, -155, -188, -136, 3, -24],
    ![-209672, -297281, -43641, 130682, 134383, 53258, 813, -9417, -7858, -3829, -437, 521, 613, 297, -4, -111, -132, -80, -35, -3],
    ![-32207, -47252, -8166, 25481, 34095, 20988, 3905, -4851, -5516, -3198, -1018, 163, 463, 339, 137, -2, -51, -47, -24, -4],
    ![-5204, -7687, -1212, 5035, 7489, 5548, 1629, -1322, -2143, -1514, -570, 55, 273, 236, 119, 23, -22, -29, -19, -6],
    ![-796, -1177, -148, 934, 1472, 1218, 447, -293, -617, -517, -231, 10, 117, 114, 64, 16, -10, -17, -12, -5],
    ![-93, -138, -9, 144, 240, 220, 95, -55, -144, -139, -73, -2, 39, 43, 27, 8, -4, -8, -6, -3],
    ![2, 3, 4, 11, 22, 26, 15, -7, -25, -29, -18, -2, 10, 13, 9, 3, -1, -3, -3, -1],
    ![7, 10, 2, -4, -6, -3, 0, 0, -2, -4, -3, -1, 2, 3, 2, 1, 0, -1, -1, -1],
    ![4, 5, 1, -3, -5, -3, -1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 2, 0, -1, -2, -2, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- The angular coordinate is z on the fixed strip, with q = rz. -/
def center (p : ℝ × ℝ) : ℝ :=
  let y := 8 * p.1 / (1 + 7 * p.1)
  Real.sqrt y * (∑ i : Fin 12, ∑ j : Fin 20,
    (coeff i j : ℝ) *
    Submission.Lib.CliffordAngular.Spectral.cheb i.val (2 * p.2^2 - 1) *
    Submission.Lib.CliffordAngular.Spectral.cheb j.val (2 * y - 1)) / 1000000000

/-- The factor 2r(1-r) changes radial differentiation to differentiation
in the logarithm of the affine radius. -/
def Window (A : Function2) : Prop :=
  ∀ r z : ℝ, 0 < r → r ≤ 1 → |z| ≤ 1 →
    |Triangle.shape A (r,z) - center (r,z)| ≤ 1 / 100000 ∧
    |2 * r * (1-r) * (dr (Triangle.shape A) (r,z) - dr center (r,z))| ≤ 1 / 10000 ∧
    |dt (Triangle.shape A) (r,z) - dt center (r,z)| ≤ 1 / 10000

def strip : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo (-1) 1

def rho (r : ℝ) := Real.exp (-(2*(1-r))⁻¹) / (2*(1-r))^3

def variation (F : Function2) : Function2 := fun p => Real.sqrt p.1 * F p

/-- Pointwise second derivative of the area density, varying the
shape b by s times the variation v, with r and z held fixed. -/
def second (b v : Function2) (p : ℝ × ℝ) :=
  deriv (deriv (fun s : ℝ => Real.sqrt (Cylinder.area (Cylinder.radial 0 p.1) p.2
    (b p + s * v p) (dr b p + s * dr v p) (dt b p + s * dt v p)))) 0

/-- Gaussian second variation for the even amplitude F. -/
def energy (A F : Function2) : ℝ :=
  ∫ p in strip, p.1 * rho p.1 * second (Triangle.shape A) (variation F) p

end Submission.Lib.CliffordWindow
