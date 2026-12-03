import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.ShadedPlankFamily

/-! Canonical choices of the uniformly constructed T1 constants. -/
namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
noncomputable section
set_option autoImplicit false

def shadedT1Eta (ε : ℝ) (hε : 0 < ε) : ℝ :=
  Classical.choose (exists_shaded_class_plank_families ε hε)

def shadedT1Constant (ε : ℝ) (hε : 0 < ε) : ℝ :=
  Classical.choose (Classical.choose_spec (exists_shaded_class_plank_families ε hε)).2

theorem shadedT1Eta_pos (ε : ℝ) (hε : 0 < ε) : 0 < shadedT1Eta ε hε :=
  (Classical.choose_spec (exists_shaded_class_plank_families ε hε)).1

theorem shadedT1Constant_pos (ε : ℝ) (hε : 0 < ε) : 0 < shadedT1Constant ε hε :=
  (Classical.choose_spec (Classical.choose_spec (exists_shaded_class_plank_families ε hε)).2).1

/-- This is the proved family construction at the canonical constants. -/
def shadedT1Cover (ε : ℝ) (hε : 0 < ε) :=
  @And.right _ _ (Classical.choose_spec (Classical.choose_spec (exists_shaded_class_plank_families ε hε)).2)

end
end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
