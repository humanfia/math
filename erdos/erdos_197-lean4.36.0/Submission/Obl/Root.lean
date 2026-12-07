import Mathlib
import Submission.Helpers
import ChallengeDeps
import Submission.Obl.Root.Reduction
import Submission.Obl.Root.InvariantWidth
import Submission.Obl.E197__exists_maximal_retained_system
import Submission.Obl.E197__two_common_ranks_null_on_wide_bands
import Submission.Obl.E197__maximal_origin_and_joint_stability
import Submission.Obl.E197__two_varying_layer_ranks_null
import Submission.Obl.E197__exists_mixed_residues_of_invariant_means
import Submission.Obl.E197__exists_doubling_width_on_mixed_residues

namespace Submission

open MeasureTheory

/-- **Erdős Problem #197 (Disproof: no partition of ℕ avoids monotone 3-APs under both enumerations).**
Can `ℕ` be partitioned into two sets, each of which can be enumerated (permuted) so that it contains
no monotone three-term arithmetic progression in the order of enumeration? The answer is no. -/
theorem erdos_197 :
    ¬ ∃ left right : Set ℕ, IsCompl left right ∧
      (∃ enumerateLeft : ℕ ≃ left, ¬ HasMonotoneAP (Subtype.val ∘ enumerateLeft) 3) ∧
      (∃ enumerateRight : ℕ ≃ right, ¬ HasMonotoneAP (Subtype.val ∘ enumerateRight) 3) := by
  rintro ⟨left, right, hcompl, ⟨el, hl⟩, ⟨er, hr⟩⟩
  obtain ⟨e, he⟩ :=
    Obl.Root.exists_avoiding_partition_of_counterexample hcompl el er hl hr
  obtain ⟨m, X, hfull, hmax, hretained⟩ := E197.exists_maximal_retained_system e he
  obtain ⟨c, A, hmixed⟩ := E197.exists_mixed_residues_of_invariant_means e m X
    he hfull hmax hretained (by
      intro P
      obtain ⟨_, _, _, _, d, i, hd, hdmax, hfactor, hlaw⟩ := hretained.2.2 P
      have hregular := E197.maximal_origin_and_joint_stability e d he hd hdmax
      exact ⟨d, i, hd, hdmax, hfactor, hlaw, hregular,
        E197.two_common_ranks_null_on_wide_bands e d he hd,
        E197.two_varying_layer_ranks_null e d he hd hdmax hregular⟩)
  obtain ⟨w, hw, hpos, hdouble⟩ := E197.exists_doubling_width_on_mixed_residues e m X
    he hfull hmax hretained (E197.maximal_origin_and_joint_stability e m he hfull hmax) c A hmixed
  have hzero := Obl.Root.ae_eq_zero_of_measurePreserving_of_ae_comp_eq_two_mul
    (X.invariant : Measure X.states) hretained.2.1.toMeasurePreserving hw
    (hpos.mono fun _ hp ↦ hp.le) hdouble
  obtain ⟨P, hp, hz⟩ := (hpos.and hzero).exists
  exact hp.ne' hz

end Submission
