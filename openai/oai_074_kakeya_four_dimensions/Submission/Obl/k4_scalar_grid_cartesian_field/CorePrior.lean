import Submission.Obl.k4_scalar_grid_cartesian_field.CorePacket

namespace Submission.Obl.k4_scalar_grid_cartesian_field

open Set MeasureTheory

/-- The core's original mass budget makes its assigned prior finite, even when the ambient prior is only sigma-finite. -/
theorem CorePacket.assigned_prior_finite {M : ℕ} (p : CorePacket M) : IsFiniteMeasure (p.ν.restrict p.A) := by
  letI := p.finite_ρ
  have htop : ENNReal.ofReal p.h * p.ν p.A ≠ ⊤ :=
    ne_top_of_le_ne_top (by finiteness) p.original_mass
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  exact ENNReal.lt_top_of_mul_ne_top_right htop (ENNReal.ofReal_pos.mpr p.hh).ne'

/-- Restricting to the unchanged assigned prior preserves the core's incidence-density ceiling. -/
theorem CorePacket.assigned_density {M : ℕ} (p : CorePacket M) :
    p.ρ.restrict p.S₀ ≤ ENNReal.ofReal p.Λ • ((p.ν.restrict p.A).prod volume) := by
  letI := p.sigma_ν
  have hmem : ∀ᵐ x ∂p.ρ.restrict p.S₀, x ∈ p.A ×ˢ (univ : Set ℝ) := by
    filter_upwards [ae_restrict_mem p.measurable_S₀] with x hx
    exact ⟨(p.subset_packet hx).1, mem_univ _⟩
  have heq := Measure.restrict_eq_self_of_ae_mem hmem
  have h := Measure.restrict_mono_measure p.original_density (p.A ×ˢ (univ : Set ℝ))
  simpa only [heq, Measure.restrict_smul, Measure.restrict_prod_eq_prod_univ] using h

/-- The original upper incidence ceiling gives the matching assigned-prior capacity on the full block. -/
theorem CorePacket.incidence_capacity {M : ℕ} (p : CorePacket M) :
    p.ρ p.S₀ ≤ ENNReal.ofReal (p.Λ * p.h) * p.ν p.A := by
  letI := p.sigma_ν
  have hblock : MeasurableSet (p.A ×ˢ Icc p.a (p.a + p.h)) := p.measurable_A.prod measurableSet_Icc
  have hsub : p.S₀ ⊆ p.A ×ˢ Icc p.a (p.a + p.h) := p.subset_packet
  have hmass : (p.ρ.restrict p.S₀) (p.A ×ˢ Icc p.a (p.a + p.h)) = p.ρ p.S₀ := by
    rw [Measure.restrict_apply hblock, inter_eq_right.mpr hsub]
  calc
    _ = (p.ρ.restrict p.S₀) (p.A ×ˢ Icc p.a (p.a + p.h)) := hmass.symm
    _ ≤ (ENNReal.ofReal p.Λ • p.ν.prod volume) (p.A ×ˢ Icc p.a (p.a + p.h)) := p.original_density _
    _ = _ := by
      rw [Measure.smul_apply, smul_eq_mul, Measure.prod_prod, Real.volume_Icc]
      simp only [add_sub_cancel_left]
      rw [ENNReal.ofReal_mul (by linarith [p.hΛ] : 0 ≤ p.Λ)]
      ac_rfl

end Submission.Obl.k4_scalar_grid_cartesian_field
