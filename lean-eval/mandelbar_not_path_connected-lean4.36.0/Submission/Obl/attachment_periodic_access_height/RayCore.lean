import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.Landing
import Submission.Obl.attachment_periodic_access_height.Reduction
import Submission.Obl.root_parabolic_basin_boettcher

-- v4.36 port: noncomputable section
noncomputable section


/-!
# The access as a periodic dynamic ray

With the accepted Böttcher coordinate (`root_parabolic_basin_boettcher`), the access of the
frozen statement can be taken to be a periodic dynamic ray `ray b k`. `RayCoreStatement` is
the frozen statement with the access given by a ray angle `k / 1023` (`31 ∤ k`) whose ray lands
at `z`, and the height property required for one normalized coordinate pair;
`core_of_rayCore` derives `CoreStatement` from it, hence the frozen statement by
`frozen_of_core (core_of_rayCore h)`.
-/

open Complex Filter Topology Set Function Metric
open scoped ComplexConjugate Real
open LeanEval.ComplexAnalysis

namespace Submission.Obl.attachment_periodic_access_height

/-- The accepted Böttcher coordinate, in the vocabulary of this file. -/
theorem exists_bottcher {c z : ℂ} (hD : Data c z) :
    ∃ b : OpenPartialHomeomorph ℂ ℂ, Bottcher c b :=
  Submission.root_parabolic_basin_boettcher c z hD

/-- At a simple parabolic parameter every ray of angle `k / 1023` lands at a fixed point of
`f_c^10`. -/
theorem exists_ray_landing {c z : ℂ} (hD : Data c z) (k : ℤ) :
    ∃ (b : OpenPartialHomeomorph ℂ ℂ) (p : ℂ), Bottcher c b ∧ (Tantibar c)^[10] p = p ∧
      Tendsto (ray b k) atBot (𝓝 p) := by
  obtain ⟨b, hb⟩ := exists_bottcher hD
  obtain ⟨p, hp, hl⟩ := hb.ray_lands k
  exact ⟨b, p, hb, hp, hl⟩

/-- The frozen statement with the access given by a periodic dynamic ray and the height
property for one coordinate pair. -/
def RayCoreStatement : Prop :=
  ∀ H : Set ℂ, H = connectedComponentIn {a : ℂ | ∃ p : ℂ, (Tantibar a)^[5] p = p ∧
      (∀ n : ℕ, 0 < n → n < 5 → (Tantibar a)^[n] p ≠ p) ∧
      ‖deriv ((Tantibar a)^[10]) p‖ < 1} (Complex.mk (-5883 / 5000) (447 / 2500)) →
    ∃ B : Set ℂ, IsOpen B ∧ Complex.mk (-5883 / 5000) (447 / 2500) ∈ B ∧ (0 : ℂ) ∉ closure B ∧
      H ⊆ B ∧ ∀ c ∈ frontier B ∩ Mandelbar, c ∈ closure (closure B)ᶜ →
        ∃ (z : ℂ) (k : ℤ), Data c z ∧
          ¬ IsPreconnected ({w : ℂ | ∃ M : ℝ, ∀ n : ℕ, ‖(Tantibar c)^[n] w‖ ≤ M} \ {z}) ∧
          c ∈ frontier H ∧ ¬ (31 : ℤ) ∣ k ∧
          ∀ b : OpenPartialHomeomorph ℂ ℂ, Bottcher c b →
            Tendsto (ray b k) atBot (𝓝 z) ∧
            ∃ (Φ Ψ : ℂ → ℂ) (U : Set ℂ) (R : ℝ), Att c z Φ U ∧ Rep c z Ψ R ∧
              HeightBound c z (ray b k) Φ Ψ R

theorem core_of_rayCore (h : RayCoreStatement) : CoreStatement := by
  intro H hH
  obtain ⟨B, hBo, hcW, h0, hHB, hB⟩ := h H hH
  refine ⟨B, hBo, hcW, h0, hHB, fun c hc hc' => ?_⟩
  obtain ⟨z, k, hD, hroot, hfr, hk, hray⟩ := hB c hc hc'
  obtain ⟨b, hb⟩ := exists_bottcher hD
  obtain ⟨hland, hpair⟩ := hray b hb
  exact ⟨z, ray b k, hD, hroot, hfr, hb.access_of_ray hk hland, hpair⟩

end Submission.Obl.attachment_periodic_access_height
