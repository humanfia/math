-- Adapted from: here:o098
import Submission.Lib.SplitToricReduction
namespace Submission.Lib.ToricIdentityModel
open AlgebraicGeometry CategoryTheory IsLocalRing
open Submission.Lib.PointedAlbanese Submission.Lib.SplitToricReduction
/-- A candidate for the identity open of the Néron model of a rational abelian variety. -/
structure Presentation (R K : Type) [CommRing R] [IsDomain R] [IsLocalRing R]
    [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
    (A : AbelianScheme (Spec (.of ℚ))) where
  group : Grp (Over (Spec (.of R)))
  smooth : Smooth group.X.hom
  separated : IsSeparated group.X.hom
  qc : QuasiCompact group.X.hom
  commutative : IsCommMonObj group.X
  mark : (genericFiber K).mapGrp.obj group ≅ (genericFiber K).mapGrp.obj A.group
  lattice : Type
  [addGroup : AddCommGroup lattice]
  [free : Module.Free ℤ lattice]
  [finite : Module.Finite ℤ lattice]
  special : splitTorus (ResidueField R) lattice ≅
    (Over.pullback (Spec.map (CommRingCat.ofHom (residue R)))).mapGrp.obj group
end Submission.Lib.ToricIdentityModel
