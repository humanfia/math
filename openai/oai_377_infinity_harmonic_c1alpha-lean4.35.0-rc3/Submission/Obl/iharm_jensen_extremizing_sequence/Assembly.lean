import Submission.Obl.iharm_jensen_extremizing_sequence.Extremizing
import Submission.Obl.iharm_jensen_extremizing_sequence.Positivity

open Filter
open scoped Topology

namespace Submission.Obl.iharm_jensen_extremizing_sequence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem sequence_of_frame_and_slice_rigidity (C0 : ℝ)
    (hnorm : ∀ (v : E × ℝ → ℝ), Fitted C0 v → ∀ (x : E) (t R : ℝ), 0 < R →
      ∃ (p : E) (a : ℝ), Fitted C0 (fittedFrame v x t R p a) ∧
        Centered C0 (fittedFrame v x t R p a))
    (hrigid : ∀ (v : E × ℝ → ℝ), Fitted C0 v →
      (∀ t, ∃ p : E, ∀ x, v (x, t) = inner ℝ p x + v (0, t)) →
      ∃ (p : E) (q c : ℝ), ∀ x t, v (x, t) = inner ℝ p x + q * t + c)
    (A : (E × ℝ → ℝ) → Prop) (hA : ∀ v, A v ↔ Fitted C0 v)
    (C : ℝ → (E × ℝ → ℝ) → E × ℝ → ℝ)
    (hC : ∀ r f z, C r f z = sSup (barycentricValues r f z))
    (hg : ∃ G : ℝ, 0 < G ∧ ∀ v, A v → Centered C0 v → ∀ K : ℝ, 2 ≤ K →
      ∀ (x : E) (t : ℝ), ‖x‖ ≤ K → |t| ≤ K →
        |v (x, t)| ≤ G * K * (1 + Real.log K) ^ 2)
    (hnon : ∃ v, A v ∧ ¬ ∃ (p : E) (q c : ℝ), ∀ x t,
      v (x, t) = inner ℝ p x + q * t + c) :
    ∃ (κ : ℝ) (u : ℕ → E × ℝ → ℝ), 0 < κ ∧
      (∀ k, A (u k) ∧ Centered C0 (u k) ∧ JensenBound κ (u k)) ∧
      Tendsto (fun n => C 1 (u n) (0, 1) - u n (0, 1)) atTop (𝓝 (κ ^ 2 / 2)) := by
  have hnormalize : ∀ (v : E × ℝ → ℝ), A v → ∀ (x : E) (t R : ℝ), 0 < R →
      ∃ (p : E) (a : ℝ), A (fittedFrame v x t R p a) ∧
        Centered C0 (fittedFrame v x t R p a) := by
    intro v hv x t R hR
    obtain ⟨p, a, hw, hc⟩ := hnorm v ((hA v).mp hv) x t R hR
    exact ⟨p, a, (hA _).mpr hw, hc⟩
  have hp : (defectQuotients A).Nonempty := by
    obtain ⟨v, hv, hna⟩ := hnon
    have hv' := (hA v).mp hv
    obtain ⟨w, hw, t, n, θ, y, hθ, hsum, hD⟩ :=
      exists_positive_defect_of_slice_rigidity hv' (hrigid v hv') hna
    have hr := radius_pos_of_defect_pos hθ hsum hD
    exact ⟨defect w t θ y / radius θ y, div_pos hD hr,
      w, t, n, θ, y, (hA _).mpr hw, hθ, hsum, hr, rfl⟩
  exact extremizing_sequence_of_normalization C0 A C hC hnormalize hg hp

end Submission.Obl.iharm_jensen_extremizing_sequence
