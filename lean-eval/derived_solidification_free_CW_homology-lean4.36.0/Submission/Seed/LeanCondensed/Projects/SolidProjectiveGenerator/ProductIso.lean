
-- Seed copy (Apache-2.0) of <link removed> @ 339ecc99fdc4bdb68ef248c16da0148dce61a639, file `LeanCondensed/Projects/SolidProjectiveGenerator/ProductIso.lean`.
-- Changed for the derived_solidification_free_CW_homology seed package: C1 module path / no module system. See NOTICE.md in this directory.
import Submission.Seed.LeanCondensed.Projects.SolidProjectiveGenerator.BoundedIso
import Submission.Seed.LeanCondensed.Projects.SolidProjectiveGenerator.RealVanishing

noncomputable section

open CategoryTheory Limits LightCondensed LightProfinite MonoidalCategory MonoidalClosed OnePoint
open scoped BigOperators

namespace LightCondensed
namespace Solid
namespace ProjectiveGeneratorProof

/-- The solidification of `P ℤ` is the countable product of copies of `ℤ`, obtained by composing
its identification with bounded integer sequences and the real-vanishing product comparison. -/
noncomputable def solidPIsoProduct : solidP ≅ productInt :=
  solidPIsoBounded ≪≫ solidBoundedIsoProduct

lemma solidPIsoProduct_hom_eq :
    solidPIsoProduct.hom =
      (solidPIsoBounded ≪≫ solidBoundedIsoProduct).hom :=
  rfl

end ProjectiveGeneratorProof
end Solid
end LightCondensed
