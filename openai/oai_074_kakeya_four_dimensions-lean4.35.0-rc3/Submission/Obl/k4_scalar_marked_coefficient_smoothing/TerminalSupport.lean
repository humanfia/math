import Submission.Obl.k4_scalar_marked_coefficient_smoothing.CurveGeometry
import Submission.Obl.k4_scalar_marked_coefficient_smoothing.SupportCover

namespace Submission.Obl.k4_scalar_marked_coefficient_smoothing

open MeasureTheory Set
open scoped ENNReal

/-- Geometric transfer of an arbitrary original terminal support list to the noisy law.
No original cell caps or asymptotic assumptions enter this estimate. -/
theorem terminal_support_transfer {K σ a δ : ℝ}
    (hK : 1 ≤ K) (hδσ : δ ≤ σ) (hσ : 0 < σ) (hσa : σ ≤ a)
    {α : Type} [MeasurableSpace α] (μ : Measure (α × ℝ)) (b : α → Coeff)
    (hb : ∀ l i, |b l i| ≤ K)
    {H J : ℕ} (hJ : 1 ≤ J) (hJscale : 1 ≤ (J : ℝ) * σ)
    (tag : α → Fin H) (b₀ : Fin H → Coeff) (w : Fin H → ℝ)
    (mark : Fin H → Fin J → Bool)
    (hround : ∀ l i, |b l i - b₀ (tag l) i| ≤ δ)
    (hfloor : ∀ j z, mark j z = true →
      ENNReal.ofReal (w j / ((J : ℝ) * (2 * K))) ≤
        μ {p | tag p.1 = j ∧ p.2 ∈ timeCell J z})
    (F : Finset ((Fin 2 → ℤ) × ℤ))
    (hF : ∀ᵐ p ∂μ, (meshCode b σ p, (⌊curveX b p.1 p.2 / a⌋ : ℤ)) ∈ F) :
    ∃ B : Set Obs, MeasurableSet B ∧
      baseRef B ≤ ENNReal.ofReal (70000 * K ^ 3 * ((F.card : ℝ) * σ ^ 2)) ∧
      ∀ᵐ p ∂MarkedLaw σ H J b₀ w mark,
        ((![p.2, curveY Prod.snd p.1 p.2] : Fin 2 → ℝ),
          (⌊curveX Prod.snd p.1 p.2 / a⌋ : ℤ)) ∈ B := by
  classical
  refine ⟨terminalSupportCover K σ F, measurableSet_terminalSupportCover K σ F,
    terminalSupportCover_volume hK hσ.le F, ?_⟩
  have ha : 0 < a := hσ.trans_le hσa
  have hσK : σ ≤ K * σ := by simpa using mul_le_mul_of_nonneg_right hK hσ.le
  have haK : a ≤ K * a := by simpa using mul_le_mul_of_nonneg_right hK ha.le
  filter_upwards [markedLaw_ae_mem σ H J b₀ w mark] with p hp
  obtain ⟨j, z, hj, hw, hz, ht, hnoise⟩ := hp
  obtain ⟨p₀, htag₀, ht₀, hF₀⟩ := exists_original_point_in_mark μ tag w mark
    (by linarith : 0 < 2 * K) hfloor hF j z hw hz
  have hdt : |p.2 - p₀.2| ≤ σ := same_timeCell_error hJ hJscale ht ht₀
  have ht01 : p.2 ∈ Icc (0 : ℝ) 1 :=
    ⟨(timeCell_subset hJ z ht).1, (timeCell_subset hJ z ht).2.le⟩
  have ht₀01 : p₀.2 ∈ Icc (0 : ℝ) 1 :=
    ⟨(timeCell_subset hJ z ht₀).1, (timeCell_subset hJ z ht₀).2.le⟩
  have hround₀ (i : Fin 5) : |b p₀.1 i - b₀ j i| ≤ δ := by
    simpa only [htag₀] using hround p₀.1 i
  obtain ⟨hY, hX⟩ := noisy_trajectory_error hK hσ.le hδσ (hb p₀.1)
    hround₀ hnoise ht01 ht₀01 hdt
  change |curveY Prod.snd p.1 p.2 - curveY b p₀.1 p₀.2| ≤ 18 * K * σ at hY
  change |curveX Prod.snd p.1 p.2 - curveX b p₀.1 p₀.2| ≤ 18 * K * σ at hX
  apply mem_iUnion.mpr
  refine ⟨(meshCode b σ p₀, (⌊curveX b p₀.1 p₀.2 / a⌋ : ℤ)), mem_iUnion.mpr ⟨hF₀, ?_⟩⟩
  apply mem_supportPrism
  · intro i
    fin_cases i
    · change |p.2 - σ * (⌊p₀.2 / σ⌋ : ℝ)| ≤ 20 * K * σ
      have hmesh := Submission.Obl.k4_scalar_coefficient_clustering.floor_scaled_error hσ p₀.2
      have htri := abs_sub_le p.2 p₀.2 (σ * (⌊p₀.2 / σ⌋ : ℝ))
      nlinarith
    · change |curveY Prod.snd p.1 p.2 - σ * (⌊curveY b p₀.1 p₀.2 / σ⌋ : ℝ)| ≤
        20 * K * σ
      have hmesh := Submission.Obl.k4_scalar_coefficient_clustering.floor_scaled_error hσ
        (curveY b p₀.1 p₀.2)
      have htri := abs_sub_le (curveY Prod.snd p.1 p.2) (curveY b p₀.1 p₀.2)
        (σ * (⌊curveY b p₀.1 p₀.2 / σ⌋ : ℝ))
      nlinarith
  · let X := curveX Prod.snd p.1 p.2
    let X₀ := curveX b p₀.1 p₀.2
    let n : ℤ := ⌊X / a⌋
    let n₀ : ℤ := ⌊X₀ / a⌋
    change |((n - n₀ : ℤ) : ℝ)| ≤ 20 * K
    have hnew : |X - a * (n : ℝ)| ≤ a :=
      Submission.Obl.k4_scalar_coefficient_clustering.floor_scaled_error ha X
    have hold : |X₀ - a * (n₀ : ℝ)| ≤ a :=
      Submission.Obl.k4_scalar_coefficient_clustering.floor_scaled_error ha X₀
    have hXa : |X - X₀| ≤ 18 * K * a := hX.trans
      (mul_le_mul_of_nonneg_left hσa (by linarith : 0 ≤ 18 * K))
    have heq : a * ((n : ℝ) - (n₀ : ℝ)) =
        -(X - a * (n : ℝ)) + (X - X₀) + (X₀ - a * (n₀ : ℝ)) := by ring
    have htri := abs_add_three (-(X - a * (n : ℝ))) (X - X₀) (X₀ - a * (n₀ : ℝ))
    rw [← heq, abs_mul, abs_of_pos ha] at htri
    simp only [abs_neg] at htri
    have hscaled : a * |((n - n₀ : ℤ) : ℝ)| ≤ a * (20 * K) := by
      rw [Int.cast_sub]
      nlinarith
    nlinarith

end Submission.Obl.k4_scalar_marked_coefficient_smoothing
