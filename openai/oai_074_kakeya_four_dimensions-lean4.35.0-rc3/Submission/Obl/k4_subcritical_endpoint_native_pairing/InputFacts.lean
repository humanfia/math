import Submission.Obl.k4_subcritical_endpoint_native_pairing.Model
import Submission.Obl.k4_horizontal_coefficient_count.Bounded

namespace Submission.Obl.k4_subcritical_endpoint_native_pairing.Data

open MeasureTheory Set

variable {α : Type} [MeasurableSpace α] {cfg : Data α}

theorem Prepared.incidence_mass_le (h : cfg.Prepared) (k : ℕ) :
    cfg.μ k univ ≤ ENNReal.ofReal (cfg.K k) := by
  letI : IsProbabilityMeasure (cfg.ν k) := (h.basic k).2.1
  exact Submission.Obl.k4_horizontal_coefficient_count.current_total_mass_le
    (cfg.ν k) (cfg.μ k) (h.basic k).2.2.2.1 (h.basic k).2.2.2.2.2.1

theorem Prepared.residual_mass_le (h : cfg.Prepared) (k : ℕ) :
    cfg.ρ k univ ≤ ENNReal.ofReal (cfg.K k) :=
  ((h.basic k).2.2.2.2.1 univ).trans (h.incidence_mass_le k)

theorem Prepared.incidence_finite (h : cfg.Prepared) (k : ℕ) :
    IsFiniteMeasure (cfg.μ k) := ⟨(h.incidence_mass_le k).trans_lt ENNReal.ofReal_lt_top⟩

theorem Prepared.source_finite (h : cfg.Prepared) {k : ℕ} {σ : Measure (α × ℝ)}
    (hσ : σ ≤ cfg.ρ k) : IsFiniteMeasure σ := by
  letI := h.incidence_finite k
  exact isFiniteMeasure_of_le (cfg.μ k) (hσ.trans (h.basic k).2.2.2.2.1)

end Submission.Obl.k4_subcritical_endpoint_native_pairing.Data
