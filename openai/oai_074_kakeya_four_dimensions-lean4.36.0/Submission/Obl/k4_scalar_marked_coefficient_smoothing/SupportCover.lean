import Submission.Obl.k4_scalar_marked_coefficient_smoothing.NoiseSupport
import Submission.Obl.k4_scalar_lift_plank.Cells

namespace Submission.Obl.k4_scalar_marked_coefficient_smoothing

open MeasureTheory Set
open scoped ENNReal

noncomputable def supportBinNeighbors (K : ℝ) (j : ℤ) : Finset ℤ :=
  (Finset.Icc (-⌈20 * K⌉) ⌈20 * K⌉).image (fun d => j + d)

noncomputable def supportPrism (K σ : ℝ) (q : Fin 2 → ℤ) (j : ℤ) : Set Obs :=
  (Set.univ.pi (fun i => Icc (σ * (q i : ℝ) - 20 * K * σ)
    (σ * (q i : ℝ) + 20 * K * σ))) ×ˢ (supportBinNeighbors K j : Set ℤ)

noncomputable def terminalSupportCover (K σ : ℝ) (F : Finset ((Fin 2 → ℤ) × ℤ)) : Set Obs :=
  ⋃ v ∈ F, supportPrism K σ v.1 v.2

theorem supportBinNeighbors_count {K : ℝ} (hK : 1 ≤ K) (j : ℤ) :
    Measure.count (supportBinNeighbors K j : Set ℤ) ≤ ENNReal.ofReal (40 * K + 3) := by
  have hcard : ((supportBinNeighbors K j).card : ℝ) ≤ 40 * K + 3 :=
    calc
      _ ≤ ((Finset.Icc (-⌈20 * K⌉) ⌈20 * K⌉).card : ℝ) := by
        exact_mod_cast (Finset.card_image_le (s := Finset.Icc (-⌈20 * K⌉) ⌈20 * K⌉)
          (f := fun d : ℤ => j + d))
      _ ≤ 40 * K + 3 := by
        have h := Submission.Obl.k4_scalar_lift_plank.card_ceil_interval_le
          (by linarith : 0 ≤ 20 * K)
        linarith
  rw [Measure.count_apply_finset, ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal hcard

theorem measurableSet_supportPrism (K σ : ℝ) (q : Fin 2 → ℤ) (j : ℤ) :
    MeasurableSet (supportPrism K σ q j) :=
  (MeasurableSet.univ_pi (fun _ => measurableSet_Icc)).prod (Finset.measurableSet _)

theorem supportPrism_volume {K σ : ℝ} (hK : 1 ≤ K) (hσ : 0 ≤ σ)
    (q : Fin 2 → ℤ) (j : ℤ) :
    baseRef (supportPrism K σ q j) ≤ ENNReal.ofReal (70000 * K ^ 3 * σ ^ 2) := by
  have hbase : volume (Set.univ.pi (fun i : Fin 2 =>
      Icc (σ * (q i : ℝ) - 20 * K * σ) (σ * (q i : ℝ) + 20 * K * σ))) =
        ENNReal.ofReal ((40 * K * σ) ^ 2) := by
    calc
      _ = ∏ _i : Fin 2, ENNReal.ofReal (40 * K * σ) := by
        rw [volume_pi_pi]
        apply Finset.prod_congr rfl
        intro i _
        rw [Real.volume_Icc]
        congr 1
        ring
      _ = _ := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [ENNReal.ofReal_pow (by positivity)]
  have hgeom : (40 * K * σ) ^ 2 * (40 * K + 3) ≤ 70000 * K ^ 3 * σ ^ 2 := by
    calc
      _ ≤ (40 * K * σ) ^ 2 * (43 * K) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        linarith
      _ = 68800 * K ^ 3 * σ ^ 2 := by ring
      _ ≤ _ := by gcongr; norm_num
  change ((volume : Measure (Fin 2 → ℝ)).prod Measure.count) _ ≤ _
  rw [supportPrism, Measure.prod_prod, hbase]
  calc
    _ ≤ ENNReal.ofReal ((40 * K * σ) ^ 2) * ENNReal.ofReal (40 * K + 3) :=
      mul_le_mul_right (supportBinNeighbors_count hK j) _
    _ = ENNReal.ofReal ((40 * K * σ) ^ 2 * (40 * K + 3)) :=
      (ENNReal.ofReal_mul (sq_nonneg _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hgeom

theorem measurableSet_terminalSupportCover (K σ : ℝ) (F : Finset ((Fin 2 → ℤ) × ℤ)) :
    MeasurableSet (terminalSupportCover K σ F) := by
  apply MeasurableSet.iUnion
  intro v
  apply MeasurableSet.iUnion
  intro _
  exact measurableSet_supportPrism K σ v.1 v.2

theorem terminalSupportCover_volume {K σ : ℝ} (hK : 1 ≤ K) (hσ : 0 ≤ σ)
    (F : Finset ((Fin 2 → ℤ) × ℤ)) :
    baseRef (terminalSupportCover K σ F) ≤
      ENNReal.ofReal (70000 * K ^ 3 * ((F.card : ℝ) * σ ^ 2)) := by
  classical
  calc
    _ ≤ ∑ v ∈ F, baseRef (supportPrism K σ v.1 v.2) :=
      measure_biUnion_finset_le F _
    _ ≤ ∑ _v ∈ F, ENNReal.ofReal (70000 * K ^ 3 * σ ^ 2) :=
      Finset.sum_le_sum (fun v _ => supportPrism_volume hK hσ v.1 v.2)
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      ring

theorem mem_supportPrism {K σ : ℝ} {q : Fin 2 → ℤ} {j : ℤ} {p : Obs}
    (hbase : ∀ i, |p.1 i - σ * (q i : ℝ)| ≤ 20 * K * σ)
    (hbin : |((p.2 - j : ℤ) : ℝ)| ≤ 20 * K) : p ∈ supportPrism K σ q j := by
  classical
  constructor
  · intro i _
    have hi := abs_le.mp (hbase i)
    exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
  · apply Finset.mem_image.mpr
    refine ⟨p.2 - j, ?_, by omega⟩
    apply Finset.mem_Icc.mpr
    have hceil := Int.le_ceil (20 * K)
    have hh := abs_le.mp hbin
    constructor
    · have : -(⌈20 * K⌉ : ℝ) ≤ ((p.2 - j : ℤ) : ℝ) := by linarith [hh.1]
      exact_mod_cast this
    · have : ((p.2 - j : ℤ) : ℝ) ≤ (⌈20 * K⌉ : ℝ) := hh.2.trans hceil
      exact_mod_cast this

end Submission.Obl.k4_scalar_marked_coefficient_smoothing
