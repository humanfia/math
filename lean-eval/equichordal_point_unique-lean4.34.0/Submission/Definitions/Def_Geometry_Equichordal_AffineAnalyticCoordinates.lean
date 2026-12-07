import Submission.Definitions.Def_Geometry_Equichordal_CartesianAffine

namespace Geometry.Equichordal

def affineParameterDomain : Set (ℂ × ℂ) := {z | z.2 ≠ 0}

def affineCartesianSet (b : ℂ) : Set ((ℂ × ℂ) × (ℂ × ℂ)) :=
  {w | CartesianAffineRelation b w.1 w.2}

noncomputable def affineParameterSource (b : ℂ) (z : ℂ × ℂ) : ℂ × ℂ :=
  signedAffineSource b z.1 (complexCircleDirection z.2)

noncomputable def affineParameterTarget (b : ℂ) (z : ℂ × ℂ) : ℂ × ℂ :=
  signedAffineTarget b z.1 (complexCircleDirection z.2)

noncomputable def affineParameterMap (b : ℂ) (z : ℂ × ℂ) :
    (ℂ × ℂ) × (ℂ × ℂ) :=
  (affineParameterSource b z, affineParameterTarget b z)

def affineParameterInverse (b : ℂ) (w : (ℂ × ℂ) × (ℂ × ℂ)) : ℂ × ℂ :=
  ((w.1.1 - b) * (w.1.1 + w.2.1) + w.1.2 * (w.1.2 + w.2.2),
    w.1.1 + w.2.1 + Complex.I * (w.1.2 + w.2.2))

end Geometry.Equichordal
