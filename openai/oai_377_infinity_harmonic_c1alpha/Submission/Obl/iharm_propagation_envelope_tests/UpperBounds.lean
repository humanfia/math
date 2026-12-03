import Submission.Obl.iharm_propagation_envelope_tests.Basic
import Submission.Obl.iharm_quadratic_envelopes_limit.Growth

namespace Submission.Obl.iharm_propagation_envelope_tests

open Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A constant absorbs the subquadratic logarithmic part of the rescaled growth bound. -/
lemma exists_logarithmic_remainder {G : ℝ} (hG : 0 < G) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ s : ℝ, 2 ≤ s →
      2 * G * s * (1 + Real.log s) ^ 2 ≤ s ^ 2 / 16 + D := by
  obtain ⟨R, hR, _, hr⟩ := iharm_quadratic_envelopes_limit.growth_quadratic_tail
    (2 * G) 0 (1 / 16) (by norm_num)
  refine ⟨2 * G * R * (1 + Real.log R) ^ 2, by positivity, ?_⟩
  intro s hs
  by_cases hsR : R ≤ s
  · exact (hr s hsR).trans (by nlinarith [show 0 ≤ 2 * G * R * (1 + Real.log R) ^ 2 by positivity])
  · have hs0 : 0 < s := by linarith
    have hlog : 0 ≤ Real.log s := Real.log_nonneg (by linarith)
    have hlogR : Real.log s ≤ Real.log R := Real.log_le_log hs0 (not_le.mp hsR).le
    have hh : 2 * G * s * (1 + Real.log s) ^ 2 ≤
        2 * G * R * (1 + Real.log R) ^ 2 := by gcongr <;> linarith
    exact hh.trans (le_add_of_nonneg_left (by positivity))

set_option maxHeartbeats 800000 in
/-- A quadratic cost at the box scale absorbs the spatial logarithmic growth. -/
theorem Growth.integrand_upper_bound {v : E × ℝ → ℝ} (hg : Growth v) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ B : ℝ, 2 ≤ B → ∀ (x y : E) (t : ℝ),
      ‖x‖ ≤ B → |t| ≤ 2 * B →
      |v (y, t)| - ‖y - x‖ ^ 2 / (2 * B) ≤ A * B * (1 + Real.log B) ^ 4 := by
  obtain ⟨G, hG, hg⟩ := hg
  obtain ⟨D, hD, hd⟩ := exists_logarithmic_remainder hG
  refine ⟨16 * G ^ 2 + D + 5, by positivity, ?_⟩
  intro B hB x y t hx ht
  have hB0 : 0 < B := by linarith
  let L := 1 + Real.log B
  have hL : 1 ≤ L := by dsimp [L]; linarith [Real.log_nonneg (show 1 ≤ B by linarith)]
  let s := ‖y‖ / B + 2
  have hs : 2 ≤ s := by dsimp [s]; linarith [div_nonneg (norm_nonneg y) hB0.le]
  have hs0 : 0 < s := by linarith
  have hBs : B * s = ‖y‖ + 2 * B := by dsimp [s]; field_simp
  have hK : 2 ≤ B * s := by nlinarith
  have hyt : |v (y, t)| ≤ G * (B * s) * (1 + Real.log (B * s)) ^ 2 :=
    hg (B * s) hK y t (by rw [hBs]; linarith) (ht.trans (by rw [hBs]; linarith [norm_nonneg y]))
  have hlog : 0 ≤ Real.log s := Real.log_nonneg (by linarith)
  have hlogsplit : 1 + Real.log (B * s) = L + Real.log s := by
    rw [Real.log_mul hB0.ne' hs0.ne']
    dsimp [L]
    ring
  have hlog2 : (L + Real.log s) ^ 2 ≤ 2 * L ^ 2 + 2 * (1 + Real.log s) ^ 2 := by
    nlinarith [sq_nonneg (L - Real.log s)]
  have hval : |v (y, t)| ≤ 2 * G * B * s * L ^ 2 + B * (s ^ 2 / 16 + D) := by
    rw [hlogsplit] at hyt
    have hyt' := mul_le_mul_of_nonneg_left hlog2 (show 0 ≤ G * (B * s) by positivity)
    have hrem := mul_le_mul_of_nonneg_left (hd s hs) hB0.le
    nlinarith only [hyt, hyt', hrem]
  have hnorm : B * s ≤ ‖y - x‖ + 3 * B := by
    rw [hBs]
    have hh := (norm_le_norm_sub_add y x).trans (add_le_add_right hx _)
    linarith
  have hnorm2 := pow_le_pow_left₀ (show 0 ≤ B * s by positivity) hnorm 2
  have hnorm3 : B ^ 2 * s ^ 2 ≤ 2 * ‖y - x‖ ^ 2 + 18 * B ^ 2 := by
    nlinarith [sq_nonneg (‖y - x‖ - 3 * B)]
  have hcosteq : ‖y - x‖ ^ 2 / (2 * B) * (2 * B) = ‖y - x‖ ^ 2 :=
    div_mul_cancel₀ _ (by positivity)
  have hcost : B * s ^ 2 / 4 - 9 * B / 2 ≤ ‖y - x‖ ^ 2 / (2 * B) := by
    apply (mul_le_mul_iff_right₀ hB0).mp
    nlinarith only [hnorm3, hcosteq]
  have hsquare : 2 * G * s * L ^ 2 ≤ s ^ 2 / 16 + 16 * G ^ 2 * L ^ 4 := by
    nlinarith [sq_nonneg (s / 4 - 4 * G * L ^ 2)]
  have hcross := mul_le_mul_of_nonneg_left hsquare hB0.le
  have hL4 : 1 ≤ L ^ 4 := one_le_pow₀ hL
  have hrest : D + 9 / 2 ≤ (D + 5) * L ^ 4 := by nlinarith
  have hrestB := mul_le_mul_of_nonneg_left hrest hB0.le
  change |v (y, t)| - ‖y - x‖ ^ 2 / (2 * B) ≤ (16 * G ^ 2 + D + 5) * B * L ^ 4
  nlinarith only [hval, hcost, hcross, hrestB, mul_nonneg hB0.le (sq_nonneg s)]

/-- Both slopes at the box scale satisfy one logarithmic fourth-power bound. -/
theorem Growth.box_slopes_upper_bound {v : E × ℝ → ℝ} (hg : Growth v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : ℝ, 2 ≤ B → ∀ z : E × ℝ,
      ‖z.1‖ ≤ B → |z.2| ≤ B →
      (Penv B v z - v z) / B ≤ C * (1 + Real.log B) ^ 4 ∧
      (v z - Menv B v z) / B ≤ C * (1 + Real.log B) ^ 4 := by
  obtain ⟨A, hA, ha⟩ := hg.integrand_upper_bound
  obtain ⟨G, hG, hgb⟩ := hg
  refine ⟨A + G, by positivity, ?_⟩
  intro B hB z hx ht
  have hB0 : 0 < B := by linarith
  let L := 1 + Real.log B
  have hL : 1 ≤ L := by dsimp [L]; linarith [Real.log_nonneg (show 1 ≤ B by linarith)]
  have htime (r : ℝ) (hr : |r| ≤ B) : |z.2 + r| ≤ 2 * B :=
    (abs_add_le _ _).trans (by linarith)
  have hp : Penv B v z ≤ A * B * L ^ 4 := by
    apply csSup_le (range_nonempty _)
    rintro _ ⟨y, rfl⟩
    exact (sub_le_sub_right (le_abs_self _) _).trans
      (ha B hB z.1 y (z.2 + B) hx (htime B (by rw [abs_of_pos hB0])))
  have hm : -(A * B * L ^ 4) ≤ Menv B v z := by
    apply le_csInf (range_nonempty _)
    rintro _ ⟨y, rfl⟩
    have hh := ha B hB z.1 y (z.2 - B) hx
      (by simpa only [sub_eq_add_neg] using htime (-B) (by rw [abs_neg, abs_of_pos hB0]))
    have hn := neg_le_abs (v (y, z.2 - B))
    linarith
  have hb : |v z| ≤ G * B * L ^ 4 := by
    have hh := hgb B hB z.1 z.2 hx ht
    change |v z| ≤ G * B * L ^ 2 at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hL (by norm_num : 2 ≤ 4)) (by positivity))
  constructor
  · apply (div_le_iff₀ hB0).mpr
    have hh := (abs_le.mp hb).1
    nlinarith only [hp, hh]
  · apply (div_le_iff₀ hB0).mpr
    have hh := (abs_le.mp hb).2
    nlinarith only [hm, hh]

/-- Monotonicity transfers the box-scale estimate to all small mean slopes. -/
theorem Growth.mean_slopes_upper_bound {v : E × ℝ → ℝ} (hg : Growth v)
    (hp : ∀ (z : E × ℝ) (r R : ℝ), 0 < r → r ≤ R →
      (Penv r v z - v z) / r ≤ (Penv R v z - v z) / R)
    (hm : ∀ (z : E × ℝ) (r R : ℝ), 0 < r → r ≤ R →
      (v z - Menv r v z) / r ≤ (v z - Menv R v z) / R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : ℝ, 2 ≤ B → ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∀ z : E × ℝ, ‖z.1‖ ≤ B → |z.2| ≤ B →
        (Penv r v z - Menv r v z) / (2 * r) ≤ C * (1 + Real.log B) ^ 4 := by
  obtain ⟨C, hC, hb⟩ := hg.box_slopes_upper_bound
  refine ⟨C, hC, ?_⟩
  intro B hB r hr hr1 z hx ht
  obtain ⟨hpu, hmu⟩ := hb B hB z hx ht
  have hp' := (hp z r B hr (by linarith)).trans hpu
  have hm' := (hm z r B hr (by linarith)).trans hmu
  have he : (Penv r v z - Menv r v z) / (2 * r) =
      (((Penv r v z - v z) / r) + ((v z - Menv r v z) / r)) / 2 := by ring
  rw [he]
  linarith only [hp', hm']

end Submission.Obl.iharm_propagation_envelope_tests
