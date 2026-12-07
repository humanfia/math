import Mathlib
import ChallengeDeps
import Submission.Lib.LinkedPhaseSections
import Submission.Lib.RankedDilation
import Submission.Obl.E197__exists_ordinary_common_rank_of_null_joint_pullback.AngularSections

theorem Submission.E197.exists_ordinary_common_rank_of_null_joint_pullback : ∀ (e : Bool → ℕ → ℕ) (m : Submission.Lib.RankedDilation.Model), Submission.Lib.RankedDilation.AvoidingPartition e → Submission.Lib.RankedDilation.Model.Full m e → (∀ b : ℚ, 0 < b → Submission.Lib.RankedDilation.Inherits m.law m.law m.haar (Set.Ioo 0 (b : ℝ))) → ∀ G : Set Submission.Lib.RankedDilation.Phase, (∀ᵐ p ∂m.haar, p ∈ G) → (∀ v ∈ G, ∀ w ∈ G, Submission.Lib.LinkedPhaseSections.LinkedAtOrigin m v w) → ∀ A : Set Submission.Lib.RankedDilation.Phase, MeasurableSet A → 0 < m.ordinaryHaar A → m.haar (((Submission.Lib.RankedDilation.project m.ordinaryCoordinate) ⁻¹' A) ∩ (Submission.Lib.RankedDilation.stable m.law m.haar false Set.univ ∩ Submission.Lib.RankedDilation.stable m.law m.haar true Set.univ)) = 0 → ∃ c : Bool, 0 < m.ordinaryHaar (A ∩ Submission.Lib.RankedDilation.common (Submission.Lib.RankedDilation.projectLaw m.ordinaryCoordinate m.law) m.ordinaryHaar c Set.univ) := by
  intro e m he hm
  exact Obl.E197__exists_ordinary_common_rank_of_null_joint_pullback.ordinary_common_rank_of_null_joint he hm
