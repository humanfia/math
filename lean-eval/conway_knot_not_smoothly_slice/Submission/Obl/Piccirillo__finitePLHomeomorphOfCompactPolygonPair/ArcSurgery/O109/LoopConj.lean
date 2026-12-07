
import Mathlib

noncomputable section

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_surface_essential_circle_degree
open unitInterval

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_essential_circle_degree.circleLoop, obligation o109, Submission/Obl/hs_surface_essential_circle_degree/LoopConj.lean:19-24, lib 73afa41051ce.
/-- The standard loop once around the circle, `t ↦ exp (2π t)`. -/
noncomputable def circleLoop : Path (1 : Circle) 1 where
  toFun t := Circle.exp (2 * Real.pi * t)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp [Circle.exp_two_pi]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_essential_circle_degree.circleLoop_apply, obligation o109, Submission/Obl/hs_surface_essential_circle_degree/LoopConj.lean:26-26, lib 73afa41051ce.
theorem circleLoop_apply (t : I) : circleLoop t = Circle.exp (2 * Real.pi * t) := rfl

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_essential_circle_degree.circleLoop_surjective, obligation o109, Submission/Obl/hs_surface_essential_circle_degree/LoopConj.lean:28-42, lib 73afa41051ce.
theorem circleLoop_surjective : Function.Surjective circleLoop := by
  intro z
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  set θ' := toIcoMod hpi 0 θ with hθ'
  have hmem : θ' ∈ Set.Ico 0 (0 + 2 * Real.pi) := toIcoMod_mem_Ico hpi 0 θ
  obtain ⟨k, hk⟩ : ∃ k : ℤ, θ' = θ - k • (2 * Real.pi) :=
    ⟨toIcoDiv hpi 0 θ, rfl⟩
  refine ⟨⟨θ' / (2 * Real.pi), ⟨div_nonneg hmem.1 hpi.le, ?_⟩⟩, ?_⟩
  · rw [div_le_one hpi]
    linarith [hmem.2]
  · rw [circleLoop_apply]
    change Circle.exp (2 * Real.pi * (θ' / (2 * Real.pi))) = Circle.exp θ
    rw [mul_div_cancel₀ _ hpi.ne', Circle.exp_eq_exp]
    exact ⟨-k, by rw [hk, zsmul_eq_mul]; push_cast; ring⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_essential_circle_degree.circleLoop_fibres, obligation o109, Submission/Obl/hs_surface_essential_circle_degree/LoopConj.lean:44-73, lib 73afa41051ce.
theorem circleLoop_fibres (s t : I) (h : circleLoop s = circleLoop t) :
    s = t ∨ s = 0 ∧ t = 1 ∨ s = 1 ∧ t = 0 := by
  rw [circleLoop_apply, circleLoop_apply, Circle.exp_eq_exp] at h
  obtain ⟨m, hm⟩ := h
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hst : (s : ℝ) = t + m := by
    have : 2 * Real.pi * (s : ℝ) = 2 * Real.pi * (t + m) := by rw [hm]; ring
    exact mul_left_cancel₀ hpi.ne' this
  have hs0 := s.2.1
  have hs1 := s.2.2
  have ht0 := t.2.1
  have ht1 := t.2.2
  have hm1 : (m : ℝ) ≤ 1 := by linarith
  have hm2 : (-1 : ℝ) ≤ m := by linarith
  have hm1' : m ≤ 1 := by exact_mod_cast hm1
  have hm2' : -1 ≤ m := by exact_mod_cast hm2
  rcases (show m = -1 ∨ m = 0 ∨ m = 1 by omega) with rfl | rfl | rfl
  · right; left
    push_cast at hst
    have h1 : (s : ℝ) = 0 := by linarith
    have h2 : (t : ℝ) = 1 := by linarith
    exact ⟨Subtype.ext h1, Subtype.ext h2⟩
  · left
    apply Subtype.ext
    simpa using hst
  · right; right
    push_cast at hst
    have h1 : (s : ℝ) = 1 := by linarith
    have h2 : (t : ℝ) = 0 := by linarith
    exact ⟨Subtype.ext h1, Subtype.ext h2⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_surface_essential_circle_degree
end

end
