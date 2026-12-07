import Submission.P2M.Context_a86abf39517743e9b1d00c5b189d6353
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic
                                               
                                             
                     

open Set

theorem _root_.P2M_Sol_aeae0ec70c6942258373ba0d2ca73ab0.solution
    (F : Ioo (0 : ℝ) 1 → Ioo (0 : ℝ) 1)
    (hF : Continuous F) (hfix : ∀ t, F t ≠ t) :
    (∀ t, (F t).1 < t.1) ∨ (∀ t, t.1 < (F t).1) := by
  let _ : PreconnectedSpace (Ioo (0 : ℝ) 1) :=
    Subtype.preconnectedSpace isPreconnected_Ioo
  let t₀ : Ioo (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
  have hne : (F t₀).1 ≠ t₀.1 := fun h => hfix t₀ (Subtype.ext h)
  rcases lt_or_gt_of_ne hne with ht₀ | ht₀
  · left
    intro t
    by_contra hnot
    have hle : t.1 ≤ (F t).1 := le_of_not_gt hnot
    obtain ⟨s, hs⟩ := intermediate_value_univ₂
      (continuous_subtype_val.comp hF) continuous_subtype_val ht₀.le hle
    exact hfix s (Subtype.ext hs)
  · right
    intro t
    by_contra hnot
    have hle : (F t).1 ≤ t.1 := le_of_not_gt hnot
    obtain ⟨s, hs⟩ := intermediate_value_univ₂
      continuous_subtype_val (continuous_subtype_val.comp hF) ht₀.le hle
    exact hfix s (Subtype.ext hs.symm)

