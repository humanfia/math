import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalPreclassFacts

namespace Submission.Obl.k4_profile_adapted_degree_reduction.OriginalWorldMass

open MeasureTheory Set
open scoped ENNReal
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

noncomputable section
set_option autoImplicit false

def worldMass (d : ProblemData) (k : ℕ) (S : Fin (d.W k) → Set Incidence) : ENNReal :=
  ∑ w,ENNReal.ofReal (d.ω k w)*d.incidenceMeasure k w (S w)

theorem worldMass_union (d : ProblemData) (k : ℕ) (S T : Fin (d.W k) → Set Incidence) :
    worldMass d k (fun w => S w ∪ T w) ≤ worldMass d k S+worldMass d k T := by
  unfold worldMass
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun w _ => (mul_le_mul' le_rfl (measure_union_le _ _)).trans_eq
    (mul_add _ _ _))

theorem worldMass_ends {d : ProblemData} {S η : ℝ} (hd : d.Valid S η)
    (k : ℕ) (p : OriginalPath (d.W k)) :
    worldMass d k (fun _ => univ ×ˢ p.blockEnds)=0 := by
  obtain ⟨Mν,Dν,hdata⟩ := hd.2.2.2.2.2.2.2.2.1
  have hzero w : d.incidenceMeasure k w (univ ×ˢ p.blockEnds)=0 := by
    letI : IsProbabilityMeasure (d.ν k w) := ((hdata k).2.2.2.1 w).1
    exact le_antisymm ((Measure.restrict_le_self _).trans_eq
      (Submission.Obl.k4_finite_affine_parent_sources.blockEnds_null p _)) bot_le
  simp only [worldMass,hzero,mul_zero,Finset.sum_const_zero]

end
end Submission.Obl.k4_profile_adapted_degree_reduction.OriginalWorldMass
