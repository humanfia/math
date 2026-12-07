import Submission.P2M.Sol_38cd3b84dec84f559c8ae7bcea2aecb8
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NormNum

open Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.rectangle_paths_intersect {L R B H : ℝ} (hLR : L < R) (hBH : B < H)
    {f g : Icc (0 : ℝ) 1 → ℂ}
    (hf : Continuous f) (hg : Continuous g)
    (hf_rect : ∀ s, L ≤ (f s).re ∧ (f s).re ≤ R ∧
      B ≤ (f s).im ∧ (f s).im ≤ H)
    (hg_rect : ∀ t, L ≤ (g t).re ∧ (g t).re ≤ R ∧
      B ≤ (g t).im ∧ (g t).im ≤ H)
    (hf0 : (f ⟨0, by norm_num⟩).re = L)
    (hf1 : (f ⟨1, by norm_num⟩).re = R)
    (hg0 : (g ⟨0, by norm_num⟩).im = B)
    (hg1 : (g ⟨1, by norm_num⟩).im = H) :
    ∃ s t : Icc (0 : ℝ) 1, f s = g t := by
  first
    | (revert L R B H hLR hBH f g hf hg hf_rect hg_rect hf0 hf1 hg0 hg1; exact @_root_.P2M_Sol_38cd3b84dec84f559c8ae7bcea2aecb8.solution)
    | (revert L R B H hLR hBH f g hf hg hf_rect hg_rect hf0 hf1 hg0 hg1; exact no_implicit_lambda% _root_.P2M_Sol_38cd3b84dec84f559c8ae7bcea2aecb8.solution)
    | (revert L R B H hLR hBH f g hf hg hf_rect hg_rect hf0 hf1 hg0 hg1; exact _root_.P2M_Sol_38cd3b84dec84f559c8ae7bcea2aecb8.solution)
    | (apply _root_.P2M_Sol_38cd3b84dec84f559c8ae7bcea2aecb8.solution <;> assumption)
    | exact _root_.P2M_Sol_38cd3b84dec84f559c8ae7bcea2aecb8.solution
    | (intros; apply _root_.P2M_Sol_38cd3b84dec84f559c8ae7bcea2aecb8.solution <;> assumption)
