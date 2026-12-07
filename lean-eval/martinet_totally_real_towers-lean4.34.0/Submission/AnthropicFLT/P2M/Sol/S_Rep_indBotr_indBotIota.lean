import Mathlib
import Submission.AnthropicFLT.Definitions.Def_GroupCohomology_TateCohomology
import Submission.AnthropicFLT.Definitions.Def_GroupCohomology_TateDimensionShift
import Submission.AnthropicFLT.Theorems.Thm_Rep_indBotIota_apply
import Submission.AnthropicFLT.Theorems.Thm_Rep_indBotr_indBotMk
import Submission.AnthropicFLT.P2M.Util

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace P2MW.S_Rep_indBotr_indBotIota

set_option autoImplicit false
universe u
open CategoryTheory Rep

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 1600000

theorem solution {k G : Type u} [CommRing k] [Group G] [Fintype G] (A : Rep.{u} k G) (a : A) :
    A.indBotr ((Rep.indBotι A).hom a) = a := by
  classical
  rw [Rep.indBotIota_apply, map_sum, Finset.sum_eq_single (1 : G)]
  · rw [Rep.indBotr_indBotMk, Finsupp.single_eq_same, one_smul, map_one, Module.End.one_apply]
  · intro g _ hg
    rw [Rep.indBotr_indBotMk, Finsupp.single_apply, ite_eq_right hg, zero_smul]
  · exact fun h => absurd (Finset.mem_univ _) h
