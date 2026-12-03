import Submission.Obl.br3_cartesian_projection_chart.Reflection
import Submission.Obl.br3_weighted_projection_of_ren_wang.RWApply

namespace Submission.Obl.br3_cartesian_projection_chart

theorem interval_budget {δ η L r p q : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hL : L ≤ η) (hr : δ ≤ r) (hr1 : r ≤ 1) (hpq : p ≤ q) :
    δ ^ (-L) * r ^ q ≤ δ ^ (-η) * r ^ p := by
  apply mul_le_mul
    (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (neg_le_neg hL))
    (Real.rpow_le_rpow_of_exponent_ge (hδ.trans_le hr) hr1 hpq)
    (Real.rpow_nonneg (hδ.trans_le hr).le _) (Real.rpow_nonneg hδ.le _)

theorem chart_interval_budget {δ η σ r k : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hconst : 1024 ≤ δ ^ (-σ)) (hση : 3 * σ ≤ η)
    (hk : 0 ≤ k) (hr : δ ≤ r) (hr1 : r ≤ 1) :
    1024 * δ ^ (-σ) / δ ^ σ * r ^ k ≤ δ ^ (-η) * r ^ (k / 64) := by
  have hr0 : 0 < r := hδ.trans_le hr
  have hpow : δ ^ (-σ) * δ ^ (-σ) / δ ^ σ = δ ^ (-(3 * σ)) := by
    rw [← Real.rpow_add hδ, ← Real.rpow_sub hδ]
    congr 1
    ring
  calc
    1024 * δ ^ (-σ) / δ ^ σ * r ^ k ≤
        (δ ^ (-σ) * δ ^ (-σ) / δ ^ σ) * r ^ k := by gcongr
    _ = δ ^ (-(3 * σ)) * r ^ k := by rw [hpow]
    _ ≤ δ ^ (-η) * r ^ (k / 64) := interval_budget hδ hδ1 hση hr hr1 (by linarith)

theorem projection_budget {δ σ η t : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hconst : 1024 ≤ δ ^ (-σ)) (hση : 7 * σ ≤ η) {A : Finset ℝ}
    (hA : δ ^ (5 * σ - t / 2) ≤ (A.card : ℝ)) :
    1024 * δ ^ (-t / 2 - σ) ≤ δ ^ (-η) * A.card := by
  calc
    1024 * δ ^ (-t / 2 - σ) ≤ δ ^ (-σ) * δ ^ (-t / 2 - σ) := by gcongr
    _ = δ ^ (-(7 * σ)) * δ ^ (5 * σ - t / 2) := by
      rw [← Real.rpow_add hδ, ← Real.rpow_add hδ]
      congr 1
      ring
    _ ≤ δ ^ (-(7 * σ)) * A.card := by gcongr
    _ ≤ δ ^ (-η) * A.card := by
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (neg_le_neg hση)

end Submission.Obl.br3_cartesian_projection_chart
