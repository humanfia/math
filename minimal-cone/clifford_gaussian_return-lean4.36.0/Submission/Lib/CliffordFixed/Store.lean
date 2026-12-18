import Submission.Lib.CliffordAngular.Cheb

/-! ## Precision convention for the radial quotient rows -/
set_option autoImplicit false
namespace Submission.Lib.CliffordFixed

/-- Convert an angular quotient from precision 268+4*j to precision 720. -/
def unscale (j : ℕ) (r : List ℤ) :=
  r.map (fun c => c * ((1 <<< (452-4*j) : ℕ) : ℤ))

end Submission.Lib.CliffordFixed
