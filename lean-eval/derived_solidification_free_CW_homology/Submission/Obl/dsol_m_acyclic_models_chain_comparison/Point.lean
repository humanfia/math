import Submission.Obl.dsol_m_acyclic_models_chain_comparison.Models
import Submission.Seed.LeanCondensed.Projects.SolidProjectiveGenerator.TensorDescent

noncomputable section
open CategoryTheory LightCondensed MonoidalCategory
open LightCondensed.Solid.ProjectiveGeneratorProof

namespace Submission.Obl.dsol_m_acyclic_models_chain_comparison

def freePointIsoInteger : LightCondensed.Solid.freeLightCondAbOfTop point ≅ 𝟙_ LightCondAb :=
  (free ℤ).mapIso
    (lightProfiniteToLightCondSetIsoTopCatToLightCondSet.app (LightProfinite.of PUnit.{1})).symm ≪≫
    freePointIsoUnit

end Submission.Obl.dsol_m_acyclic_models_chain_comparison
