import Submission.Definitions.Def_Geometry_Equichordal_FanTrajectories
import Mathlib.Data.List.OfFn

namespace Geometry.Equichordal

/-- The full affine phase history of a signed fan word, in a fixed finite product. -/
noncomputable def fanHistory (b : ℂ) (μ : ℝ) (φ : ℂ → ℂ × ℂ) :
    {n : ℕ} → (Fin n → Bool) → ℂ → Fin (n + 1) → ℂ × ℂ
  | 0, _, z => fun _ ↦ semiProjectivePoint b (φ z).1 (φ z).2
  | _n + 1, w, z =>
      Fin.cons
        (semiProjectivePoint b (fanWordCurve b μ φ (List.ofFn w) z).1
          (fanWordCurve b μ φ (List.ofFn w) z).2)
        (fanHistory b μ φ (Fin.tail w) ((μ : ℂ) * z))

/-- The actual incidence family of all finite affine histories over a parameter disk. -/
def AffineHistoryFamily (b : ℂ) (μ : ℝ) (φ : ℂ → ℂ × ℂ) (r : ℝ) (n : ℕ) :=
  {p : Metric.ball (0 : ℂ) r × (Fin (n + 1) → ℂ × ℂ) |
    IsFiniteAffineTrajectory b
      (semiProjectivePoint b (φ ((μ : ℂ) ^ n * p.1.val)).1
        (φ ((μ : ℂ) ^ n * p.1.val)).2) (List.ofFn p.2)}

end Geometry.Equichordal
