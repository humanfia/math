import Mathlib.Data.Complex.Basic

namespace Geometry.Equichordal

def CartesianAffineRelation (b : ℂ) (p q : ℂ × ℂ) : Prop :=
  (p.1 + q.1)^2 + (p.2 + q.2)^2 = 1 ∧
    p.1 * q.2 - p.2 * q.1 = b * (p.2 + q.2)

noncomputable def complexCircleDirection (t : ℂ) : ℂ × ℂ :=
  ((t + t⁻¹) / 2, (t - t⁻¹) / (2 * Complex.I))

def signedAffineSource (b r : ℂ) (d : ℂ × ℂ) : ℂ × ℂ :=
  (b + r * d.1, r * d.2)

def signedAffineTarget (b r : ℂ) (d : ℂ × ℂ) : ℂ × ℂ :=
  (-b + (1 - r) * d.1, (1 - r) * d.2)

noncomputable def affineRelationParam (b : ℂ) (z : ℂ × ℂˣ) :
    (ℂ × ℂ) × (ℂ × ℂ) :=
  (signedAffineSource b z.1 (complexCircleDirection z.2),
    signedAffineTarget b z.1 (complexCircleDirection z.2))

end Geometry.Equichordal
