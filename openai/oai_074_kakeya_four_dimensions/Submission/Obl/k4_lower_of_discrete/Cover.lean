import Mathlib
import WangZahlLot.Seed.Kakeya

open Set Metric MeasureTheory
open scoped ENNReal NNReal

namespace Submission.Obl.k4_lower_of_discrete

/-- A Hausdorff-null set has a countable cover by positive-radius balls, with
arbitrarily small mesh and cost. No compactness or measurability of the set is needed. -/
theorem exists_ball_cover_of_hausdorffMeasure_eq_zero
    {X : Type*} [MetricSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    {s : ℝ} (hs : 0 < s) {E : Set X} (hE : μH[s] E = 0)
    {r η : ℝ} (hr : 0 < r) (hη : 0 < η) :
    ∃ (c : ℕ → X) (ρ : ℕ → ℝ), (∀ n, 0 < ρ n ∧ ρ n ≤ r) ∧
      E ⊆ ⋃ n, ball (c n) (ρ n) ∧
      (∑' n, ENNReal.ofReal (ρ n ^ s)) < ENNReal.ofReal η := by
  classical
  let q : ℝ := min (η / (8 * 2 ^ s)) ((r / 2) ^ s)
  have hq : 0 < q := by dsimp [q]; positivity
  have hqη : q ≤ η / (8 * 2 ^ s) := min_le_left _ _
  have hqr : q ≤ (r / 2) ^ s := min_le_right _ _
  obtain ⟨U, hEU, hmesh, hcost⟩ :=
    WangZahlLot.Seed.Kakeya.exists_cover_of_hausdorffMeasure_eq_zero' hs hE
      (r := ENNReal.ofReal (r / 2)) (η := ENNReal.ofReal q)
      (by simpa using half_pos hr) (by simpa using hq)
  have hfinite : ∀ n, ediam (U n) ≠ ⊤ := fun n =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hmesh n)
  let a : ℕ → ℝ := fun n => (ediam (U n)).toReal
  have ha : ∀ n, 0 ≤ a n := fun n => ENNReal.toReal_nonneg
  have har : ∀ n, a n ≤ r / 2 := fun n =>
    ENNReal.toReal_le_of_le_ofReal (by positivity) (hmesh n)
  have hediam : ∀ n, ENNReal.ofReal (a n) = ediam (U n) := fun n =>
    ENNReal.ofReal_toReal (hfinite n)
  let b : ℕ → ℝ := fun n => (q * (1 / 2 : ℝ) ^ (n + 1)) ^ s⁻¹
  have hb : ∀ n, 0 < b n := fun n => Real.rpow_pos_of_pos (by positivity) _
  have hbs : ∀ n, b n ^ s = q * (1 / 2 : ℝ) ^ (n + 1) := fun n =>
    Real.rpow_inv_rpow (by positivity) hs.ne'
  have hbr : ∀ n, b n ≤ r / 2 := by
    intro n
    apply (Real.rpow_le_rpow_iff (hb n).le (by positivity) hs).mp
    rw [hbs]
    calc
      q * (1 / 2 : ℝ) ^ (n + 1) ≤ q * 1 := by
        gcongr
        exact pow_le_one₀ (by norm_num) (by norm_num)
      _ ≤ (r / 2) ^ s := by simpa using hqr
  let c : ℕ → X := fun n => if h : (U n).Nonempty then h.some else Classical.arbitrary X
  refine ⟨c, fun n => a n + b n, fun n => ⟨by linarith [ha n, hb n],
    by linarith [har n, hbr n]⟩, ?_, ?_⟩
  · intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hEU hx)
    have hUn : (U n).Nonempty := ⟨x, hn⟩
    have hcn : c n ∈ U n := by simpa [c, hUn] using hUn.some_mem
    have hd := edist_le_ediam_of_mem hn hcn
    rw [← hediam n, edist_dist] at hd
    have hd' : dist x (c n) ≤ a n :=
      (ENNReal.ofReal_le_ofReal_iff (ha n)).mp hd
    exact mem_iUnion.mpr ⟨n, by rw [mem_ball]; linarith [hb n]⟩
  · have hsumA : (∑' n, ENNReal.ofReal (a n ^ s)) ≤ ENNReal.ofReal q := by
      simpa only [← ENNReal.ofReal_rpow_of_nonneg (ha _) hs.le, hediam] using hcost.le
    have hsumB : (∑' n, ENNReal.ofReal (b n ^ s)) = ENNReal.ofReal q := by
      simp_rw [hbs]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)]
      · congr 1
        rw [show (fun n : ℕ => q * (1 / 2 : ℝ) ^ (n + 1)) =
          (fun n : ℕ => q * (1 / 2 : ℝ) ^ n * (1 / 2)) from by funext n; rw [pow_succ]; ring]
        rw [tsum_mul_right, tsum_mul_left, tsum_geometric_two]
        ring
      · simpa only [pow_succ, mul_assoc] using
          (summable_geometric_two.mul_right (1 / 2 : ℝ)).mul_left q
    calc
      (∑' n, ENNReal.ofReal ((a n + b n) ^ s)) ≤
          ∑' n, ENNReal.ofReal (2 ^ s * (a n ^ s + b n ^ s)) :=
        ENNReal.tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal
          (WangZahlLot.Seed.Kakeya.add_rpow_le_two_rpow_mul (ha n) (hb n).le hs.le)
      _ = ENNReal.ofReal (2 ^ s) *
          ((∑' n, ENNReal.ofReal (a n ^ s)) + ∑' n, ENNReal.ofReal (b n ^ s)) := by
        simp_rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 ^ s),
          ENNReal.ofReal_add (by positivity : 0 ≤ a _ ^ s) (by positivity : 0 ≤ b _ ^ s)]
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_add]
      _ ≤ ENNReal.ofReal (2 ^ s) * (ENNReal.ofReal q + ENNReal.ofReal q) := by
        rw [hsumB]
        gcongr
      _ = ENNReal.ofReal (2 ^ s * (q + q)) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add hq.le hq.le]
      _ ≤ ENNReal.ofReal (η / 4) := by
        apply ENNReal.ofReal_le_ofReal
        calc
          2 ^ s * (q + q) ≤ 2 ^ s *
              (η / (8 * 2 ^ s) + η / (8 * 2 ^ s)) := by gcongr
          _ = η / 4 := by field_simp; ring
      _ < ENNReal.ofReal η := (ENNReal.ofReal_lt_ofReal_iff hη).mpr (by linarith)

end Submission.Obl.k4_lower_of_discrete
