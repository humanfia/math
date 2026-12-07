import ChallengeDeps

namespace Geometry.Equichordal

open LeanEval.Geometry.Equichordal

abbrev AffinePoint := ℂ × ℂ
def complexifyPoint (p : Plane) : AffinePoint :=
  (Complex.ofReal (p 0), Complex.ofReal (p 1))

def complexSquaredRadius (O : Plane) (z : AffinePoint) : ℂ :=
  (z.1 - Complex.ofReal (O 0))^2 +
    (z.2 - Complex.ofReal (O 1))^2
noncomputable def complexEndpointFlip (O : Plane)
    (z : AffinePoint) : AffinePoint :=
  z - (Complex.sqrt (complexSquaredRadius O z))⁻¹ •
    (z - complexifyPoint O)


def complexEndpointFlipDomain (O : Plane) : Set AffinePoint :=
  {z | complexSquaredRadius O z ∈ Complex.slitPlane ∧
    0 < (Complex.sqrt (complexSquaredRadius O z)).re ∧
    (Complex.sqrt (complexSquaredRadius O z)).re < 1}


end Geometry.Equichordal
