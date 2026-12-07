import Mathlib
import Submission.AnthropicFLT.Definitions.Def_GroupCohomology_TateCohomology
import Submission.AnthropicFLT.Definitions.Def_NumberField_ArchimedeanIdeleModule
import Submission.AnthropicFLT.Theorems.Thm_GroupCohomology_RepPi_natCard_tateH0_obj_eq_prod_of_subsingleton
import Submission.AnthropicFLT.Theorems.Thm_GroupCohomology_RepPi_subsingleton_tateHneg1_obj
import Submission.AnthropicFLT.Theorems.Thm_Rep_nonempty_tateH0_coind_linearEquiv
import Submission.AnthropicFLT.Theorems.Thm_Rep_nonempty_tateHneg1_coind_linearEquiv
import Submission.AnthropicFLT.Theorems.Thm_NumberField_InfPlaceDecomp_card_tateH0_units_eq_card_and_subsingleton_tateHneg1
import Submission.AnthropicFLT.P2M.Util

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace P2MW.S_NumberField_ArchIdele_card_tateH0_obj_eq_prod_and_subsingleton_tateHneg1

set_option autoImplicit false
open NumberField CategoryTheory
open scoped NumberField.InfPlaceDecomp

theorem solution (E K : Type) [Field E] [NumberField E]
    [Field K] [NumberField K] [Algebra E K] :
    Nat.card (NumberField.ArchIdele.obj E K).tateH0 =
      ∏ v : InfinitePlace E, Nat.card (NumberField.InfPlaceDecomp.decomp E K (NumberField.ArchIdele.above E K v)) ∧
    Subsingleton (NumberField.ArchIdele.obj E K).tateHneg1 := by
  classical

  have harch : ∀ v : InfinitePlace E,
      Nat.card (NumberField.ArchIdele.fibre E K v).tateH0 =
        Nat.card (NumberField.InfPlaceDecomp.decomp E K (NumberField.ArchIdele.above E K v)) ∧
      Subsingleton (NumberField.ArchIdele.fibre E K v).tateHneg1 := by
    intro v
    obtain ⟨e0⟩ := Rep.nonempty_tateH0_coind_linearEquiv (NumberField.InfPlaceDecomp.decomp E K (NumberField.ArchIdele.above E K v))
      (NumberField.InfPlaceDecomp.localUnits E K (NumberField.ArchIdele.above E K v))
    obtain ⟨e1⟩ := Rep.nonempty_tateHneg1_coind_linearEquiv (NumberField.InfPlaceDecomp.decomp E K (NumberField.ArchIdele.above E K v))
      (NumberField.InfPlaceDecomp.localUnits E K (NumberField.ArchIdele.above E K v))
    have hT := NumberField.InfPlaceDecomp.card_tateH0_units_eq_card_and_subsingleton_tateHneg1 E K (NumberField.ArchIdele.above E K v)
    exact ⟨(Nat.card_congr e0.toEquiv).trans hT.1, e1.toEquiv.subsingleton_congr.2 hT.2⟩

  refine ⟨?_, ?_⟩
  · rw [GroupCohomology.RepPi.natCard_tateH0_obj_eq_prod_of_subsingleton (NumberField.ArchIdele.fibre E K) Finset.univ
        (fun v hv => absurd (Finset.mem_univ v) hv)]
    exact Finset.prod_congr rfl fun v _ => (harch v).1
  · exact GroupCohomology.RepPi.subsingleton_tateHneg1_obj (NumberField.ArchIdele.fibre E K) fun v => (harch v).2
