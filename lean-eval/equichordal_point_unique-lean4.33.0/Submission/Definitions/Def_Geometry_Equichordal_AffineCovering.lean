import Submission.Definitions.Def_Geometry_Equichordal_AffineAnalyticCoordinates

namespace Geometry.Equichordal

def affineDiscriminant (b : ℂ) (p : ℂ × ℂ) : ℂ :=
  (p.1 - b) ^ 2 + p.2 ^ 2

def affineRootSet (b : ℂ) : Set ((ℂ × ℂ) × ℂ) :=
  {z | affineDiscriminant b z.1 = z.2 ^ 2}

def affineRootCoordinate (b : ℂ) (w : (ℂ × ℂ) × (ℂ × ℂ)) :
    (ℂ × ℂ) × ℂ :=
  (w.1, (affineParameterInverse b w).1)

noncomputable def affineRootReconstruction (b : ℂ) (z : (ℂ × ℂ) × ℂ) :
    (ℂ × ℂ) × (ℂ × ℂ) :=
  (z.1, signedAffineTarget b z.2 ((z.1.1 - b) / z.2, z.1.2 / z.2))

end Geometry.Equichordal
