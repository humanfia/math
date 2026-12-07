import Submission.P2M.Context_50a3c696bc7f49ecb3b44802ab2035e1
import Submission.Theorems.Thm_Geometry_Equichordal_analyticAt_exists_scalar_projection_same_order
                                                                                       

open Geometry.Equichordal Topology Filter

theorem _root_.P2M_Sol_81e6710f6e1c45c194a04d22bb7ce350.solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f g : ℂ → E) (a b : ℂ) (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g b)
    (hnf : ¬ ∀ᶠ z in 𝓝 a, f z = f a) (hng : ¬ ∀ᶠ z in 𝓝 b, g z = g b) :
    ∃ L : E →L[ℂ] ℂ,
      (¬ ∀ᶠ z in 𝓝 a, L (f z) = L (f a)) ∧
      (¬ ∀ᶠ z in 𝓝 b, L (g z) = L (g b)) := by
  obtain ⟨Lf, hLf, horderf⟩ := analyticAt_exists_scalar_projection_same_order f a hf hnf
  obtain ⟨Lg, hLg, horderg⟩ := analyticAt_exists_scalar_projection_same_order g b hg hng
  by_cases hfg : ∀ᶠ z in 𝓝 b, Lf (g z) = Lf (g b)
  · by_cases hgf : ∀ᶠ z in 𝓝 a, Lg (f z) = Lg (f a)
    · refine ⟨Lf + Lg, ?_, ?_⟩
      · intro hs
        apply hLf
        filter_upwards [hs, hgf] with z hz hzg
        change Lf (f z) + Lg (f z) = Lf (f a) + Lg (f a) at hz
        rw [hzg] at hz
        exact add_right_cancel hz
      · intro hs
        apply hLg
        filter_upwards [hs, hfg] with z hz hzf
        change Lf (g z) + Lg (g z) = Lf (g b) + Lg (g b) at hz
        rw [hzf] at hz
        exact add_left_cancel hz
    · exact ⟨Lg, hgf, hLg⟩
  · exact ⟨Lf, hLf, hfg⟩

