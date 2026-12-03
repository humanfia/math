import Submission.Obl.br3_forced_root_gap_rate_improvement.NormalGeometry

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

/-- The chosen complex frame has exactly the real aperture's absolute
normal component. This follows from its equivalence for every rectangle. -/
theorem apertureFrame_normal_component (D : Aperture) (v z : E2) :
    |((planeComplex v - planeComplex z) * apertureFrame D).im| = |(D.U (v - z)) 1| := by
  have hr := (apertureFrame_rectangle D v z |(D.U (v - z)) 0| |(D.U (v - z)) 1|).mp
    ⟨le_rfl, le_rfl⟩
  have hc := (apertureFrame_rectangle D v z
    |((planeComplex v - planeComplex z) * apertureFrame D).re|
    |((planeComplex v - planeComplex z) * apertureFrame D).im|).mpr ⟨le_rfl, le_rfl⟩
  exact le_antisymm hr.2 hc.2

/-- The representative depends only on the physical frame. -/
theorem apertureFrame_eq_of_U {D E : Aperture} (hU : D.U = E.U) :
    apertureFrame D = apertureFrame E := by
  exact congrArg (fun U : E2 →ₗᵢ[ℝ] E2 => Classical.choose (exists_complex_rectangle_frame U)) hU

end Submission.Obl.br3_forced_root_gap_rate_improvement
