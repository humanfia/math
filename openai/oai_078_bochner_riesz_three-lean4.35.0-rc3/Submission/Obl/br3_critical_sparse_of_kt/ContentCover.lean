import Submission.Obl.br3_critical_sparse_of_kt.DyadicCover
import Submission.Obl.br3_critical_sparse_of_kt.CoverScales

namespace Submission.Obl.br3_critical_sparse_of_kt

open Finset

/-- A finite planar population has a cover by finitely many complementary
absolute populations, with a bound on the cost of every scale. -/
theorem finite_critical_content_cover (κ : ℝ) (hκ : 0 < κ) :
    ∃ A D : ℝ, 1 ≤ A ∧ 0 < D ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D →
      ∀ t : ℝ, 1 ≤ t → t ≤ 2 → ∀ U : Finset Plane, InBox U →
      ∃ (J : Finset ℕ) (r : ℕ → ℝ) (L : ℕ → Finset Plane),
        J.Nonempty ∧ (J.card : ℝ) ≤ ρ ^ (-κ) ∧
        (∀ j ∈ J, 4 * ρ ≤ r j ∧ r j ≤ 1 ∧ InBox (L j) ∧
          (L j).card * r j ^ t ≤ A * (U.card : ℝ) * ρ ^ t ∧
          ∀ z R, r j ≤ R →
            (((L j).filter (fun x => dist x z ≤ R)).card : ℝ) ≤ A * (R / r j) ^ t) ∧
        (∀ x ∈ U, ∃ j ∈ J, ∃ q ∈ L j, dist x q ≤ r j / 4) := by
  classical
  obtain ⟨D, hD, hscales⟩ := content_cover_scales κ hκ
  refine ⟨1000000, D, by norm_num, hD, ?_⟩
  intro ρ hρ hρD t ht ht2 U hU
  obtain ⟨n, hn, hρn, hnρ, hJ⟩ := hscales ρ hρ hρD
  obtain ⟨Q, hQ, hcov, hmin⟩ := dyadic_content_minimum U t hn
  let J := Icc 4 n
  let r : ℕ → ℝ := fun j => 8 * scale 1 j
  let L : ℕ → Finset Plane := coverLines Q
  refine ⟨J, r, L, ⟨4, mem_Icc.mpr ⟨le_rfl, hn⟩⟩, hJ, ?_, ?_⟩
  · intro j hj
    obtain ⟨hj4, hjn⟩ := mem_Icc.mp hj
    have hρj : ρ ≤ scale 1 j := hρn.trans (scale_antitone 1 hjn)
    have hjtop : scale 1 j ≤ scale 1 4 := scale_antitone 1 hj4
    have htop : 8 * scale 1 4 = (1 / 2 : ℝ) := by norm_num [scale]
    have ht0 : 0 ≤ t := by linarith
    refine ⟨by dsimp [r]; linarith, by dsimp [r]; linarith,
      coverLines_inBox hQ hU j, ?_, ?_⟩
    · have hc := dyadic_level_cost hn ht0 ht2 (by positivity : 0 ≤ 2 * ρ) hnρ hmin j
      have h2 : (2 : ℝ) ^ t ≤ 4 := by
        calc
          _ ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) ht2
          _ = 4 := by norm_num
      have hpow : (2 * ρ) ^ t ≤ 4 * ρ ^ t := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hρ.le]
        exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hρ.le t)
      calc
        _ ≤ 64 * (U.card : ℝ) * (2 * ρ) ^ t := hc
        _ ≤ 64 * (U.card : ℝ) * (4 * ρ ^ t) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
        _ ≤ _ := by nlinarith [mul_nonneg (Nat.cast_nonneg U.card) (Real.rpow_nonneg hρ.le t)]
    · exact dyadic_level_ball_bound hQ hU hcov hmin hj4 hjn ht0 ht2
  · exact coverLines_cover hQ hcov

end Submission.Obl.br3_critical_sparse_of_kt
