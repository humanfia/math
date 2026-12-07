import Mathlib
import ChallengeDeps
import Submission.Lib.ModularCuspChart
import Submission.Lib.GroupHomExtension.Descent
open CategoryTheory Limits AlgebraicGeometry
namespace Submission.Obl.Mazur__proper_generic_graph_model_at_five
universe u
/-- Taking the schematic image twice gives the same closed subscheme. -/
theorem schematicallyDominant_toImage {X Y : Scheme.{u}} (h : X ⟶ Y) :
    IsSchemeTheoreticallyDominant h.toImage := by
  let k := h.toImage.imageι
  have hk : (k ≫ h.imageι).ker = h.imageι.ker := by
    apply le_antisymm
    · calc
        (k ≫ h.imageι).ker ≤ (h.toImage.toImage ≫ k ≫ h.imageι).ker :=
          Scheme.Hom.le_ker_comp _ _
        _ = h.imageι.ker := by simp [k]
    · exact Scheme.Hom.le_ker_comp _ _
  have : IsIso k := IsClosedImmersion.isIso_of_ker_eq (k ≫ h.imageι) h.imageι k rfl hk
  exact ⟨h.toImage.ker.ker_subschemeι.symm.trans k.ker_eq_bot_of_isIso⟩
end Submission.Obl.Mazur__proper_generic_graph_model_at_five
open Submission.Lib.ModularCuspChart
open Submission.Obl.Mazur__proper_generic_graph_model_at_five
