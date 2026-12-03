/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/Support/AffineBase.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1015, commit 2dc55c9aa24de2b53dd248fb781998584b975e84.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/Support/AffineBase.lean.
   Concrete original-law construction; no completion end theorem is used. -/
-- Adapted from this LOT tree, o267, session x1028, commit 4316121bf6f0e665480e4dc793a0b157f9e74aeb,
-- file Submission/Obl/k4_original_potential_reference_completion/HeavySourceGroup.lean. Existing attributions are retained below.
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Support.Interface
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Filling.GroupFilling
import Submission.Lib.K4OriginalGeometricReference.JointSupport

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Support

open Submission.Lib.K4OriginalGeometricReference.PhysicalGraphCells
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Filling
noncomputable section

/-- The affine base point of an incidence. -/
def affineBase (a : Line → Base) (V : Line → EuclideanSpace ℝ (Fin 2)) (p : Event) :
    Fin 3 → ℝ :=
  fun j => (a p.1 + p.2 • (WithLp.toLp 2 ![1, V p.1 0, V p.1 1] : Base)) j

lemma baseCode_affineBase (a : Line → Base) (V : Line → EuclideanSpace ℝ (Fin 2)) (mesh : ℝ)
    (p : Event) : baseCode mesh (affineBase a V p) = affineCode a V mesh p := rfl


end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Support
