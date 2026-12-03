import Submission.Obl.br3_rw_prepared_incidence_chart_assembly.Definitions
import Submission.Obl.br3_regular_time_mesh_transfer.Parameters
import Submission.Obl.br3_weighted_abc_projection.Assembly

namespace Submission.Obl.br3_rw_prepared_incidence_chart_assembly

lemma product_budget {δ s θ η ξ m B Z : ℝ} (hδ : 0 < δ)
    (hZ : 0 ≤ Z) (hm : δ ^ (η - s) ≤ m)
    (hB : B ≤ 3 * δ ^ (-s - ξ)) (hgraph : m ≤ 10000000 * B * Z)
    (hsmall : 30000000 * δ ^ (θ - η - ξ) ≤ 1) : δ ^ θ ≤ Z := by
  have hh : δ ^ (η - s) ≤ 30000000 * δ ^ (-s - ξ) * Z := by
    exact hm.trans (hgraph.trans (by nlinarith [mul_le_mul_of_nonneg_right hB hZ]))
  have h1 : δ ^ (η + ξ) ≤ 30000000 * Z := by
    have he := mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hδ.le (s + ξ))
    have he1 : δ ^ (η - s) * δ ^ (s + ξ) = δ ^ (η + ξ) := by
      rw [← Real.rpow_add hδ]
      congr 1
      ring
    have he2 : δ ^ (-s - ξ) * δ ^ (s + ξ) = 1 := by
      rw [← Real.rpow_add hδ, show -s - ξ + (s + ξ) = 0 by ring, Real.rpow_zero]
    rw [he1] at he
    calc
      _ ≤ (30000000 * δ ^ (-s - ξ) * Z) * δ ^ (s + ξ) := he
      _ = 30000000 * Z := by rw [show (30000000 * δ ^ (-s - ξ) * Z) * δ ^ (s + ξ) =
          30000000 * Z * (δ ^ (-s - ξ) * δ ^ (s + ξ)) by ring, he2]; ring
  have h2 : 30000000 * δ ^ θ ≤ δ ^ (η + ξ) := by
    calc
      _ = δ ^ (η + ξ) * (30000000 * δ ^ (θ - η - ξ)) := by
        rw [show δ ^ (η + ξ) * (30000000 * δ ^ (θ - η - ξ)) =
          30000000 * (δ ^ (η + ξ) * δ ^ (θ - η - ξ)) by ring,
          ← Real.rpow_add hδ]
        congr 1
        ring
      _ ≤ δ ^ (η + ξ) * 1 := mul_le_mul_of_nonneg_left hsmall (Real.rpow_nonneg hδ.le _)
      _ = _ := mul_one _
  linarith

lemma scale_budgets {h θ : ℝ} (hh : 0 < h) (hθ : 0 < θ) :
    ∃ ε D : ℝ, 0 < ε ∧ 0 < D ∧ ε ≤ θ ∧ ε ≤ h ∧
      ∀ η ξ r : ℝ, η < ε → ξ < ε → 0 < r → r < D → r < 1 →
        900000 * (r * r) ^ (θ - ξ) ≤ 1 ∧
        30000000 * (r * r) ^ (θ - η - ξ) ≤ 1 ∧
        1800000 * (r * r) ^ (-ε) ≤ (r * r) ^ (-h) := by
  let u := min h θ
  have hu : 0 < u := lt_min hh hθ
  have huh : u ≤ h := min_le_left _ _
  have hut : u ≤ θ := min_le_right _ _
  obtain ⟨D, hD, hpow⟩ := br3_regular_time_mesh_transfer.exists_rpow_threshold
    (d := u / 2) (e := 1 / 1000000000) (by positivity) (by norm_num)
  refine ⟨u / 8, D, by positivity, hD, by linarith, by linarith, ?_⟩
  intro η ξ r hη hξ hr hrD hr1
  have hδ : 0 < r * r := mul_pos hr hr
  have hδ1 : r * r ≤ 1 := by nlinarith
  have hsmall : (r * r) ^ (u / 2) ≤ 1 / 1000000000 :=
    hpow _ hδ (lt_trans (by nlinarith : r * r < r) hrD)
  have hsmall' (c p : ℝ) (hc : 0 ≤ c) (hc1 : c ≤ 1000000000) (hp : u / 2 ≤ p) :
      c * (r * r) ^ p ≤ 1 := by
    have he := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hp
    nlinarith [mul_le_mul_of_nonneg_left (he.trans hsmall) hc]
  refine ⟨hsmall' 900000 (θ - ξ) (by norm_num) (by norm_num) (by linarith),
    hsmall' 30000000 (θ - η - ξ) (by norm_num) (by norm_num) (by linarith), ?_⟩
  exact br3_weighted_abc_projection.K_mul_rpow_le hδ hδ1
    (by norm_num : (0 : ℝ) < 1800000)
    (hsmall.trans (by norm_num : (1 / 1000000000 : ℝ) ≤ 1 / 1800000))
    (by linarith : u / 2 ≤ -(u / 8) - -h)

end Submission.Obl.br3_rw_prepared_incidence_chart_assembly
