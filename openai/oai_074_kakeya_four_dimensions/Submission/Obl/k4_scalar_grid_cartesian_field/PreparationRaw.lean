import Submission.Obl.k4_scalar_grid_cartesian_field.PreparationAt
import Submission.Obl.k4_scalar_grid_cartesian_field.SplitStatements

namespace Submission.Obl.k4_scalar_grid_cartesian_field

/-- The complete preparation proof also supplies the Mathlib-only proposed split predicate. -/
theorem preparation_statement_proved (data : Data) (hs : scaleHyp data) :
    preparationStatement data := by
  intro hb hcap hpacket H₀ θ E₀ hp hq
  obtain ⟨M, Λ, B, hM, hΛ, hB, hready⟩ := exists_ready_packets data hs hb hcap hpacket H₀ θ E₀ hp hq
  refine ⟨M, Λ, B, hM, hΛ, hB, fun R hR => ?_⟩
  exact (hready R hR).mono fun k hk => input_of_ready hk.some

end Submission.Obl.k4_scalar_grid_cartesian_field
