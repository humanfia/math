import Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay.ScalarComparison
import Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay.ScalarProfile

namespace Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay

open Set Filter
open scoped Topology

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- A fixed spatial comparison gives two-sided Type-I bounds from extremal Riccati inequalities. -/
theorem scalar_typeI_of_comparison
    (S : ℝ → X → ℝ) {T a c C : ℝ} (hc : 0 < c) (hC : 0 < C) (ha : a ∈ Ico 0 T)
    (hcont : ContinuousOn (fun p : ℝ × X => S p.1 p.2) (Ico 0 T ×ˢ univ))
    (hpos : ∀ t ∈ Ico 0 T, ∀ x, 0 < S t x)
    (hmin : ∀ t ∈ Ioo 0 T, ∀ x, (∀ y, S t x ≤ S t y) →
      ∃ d, HasDerivWithinAt (fun s => S s x) d (Ico 0 T) t ∧ c * S t x ^ 2 ≤ d)
    (hmax : ∀ t ∈ Ioo 0 T, ∀ x, (∀ y, S t y ≤ S t x) →
      ∃ d, HasDerivWithinAt (fun s => S s x) d (Ico 0 T) t ∧ d ≤ C * S t x ^ 2)
    (hblow : ¬ ∃ B : ℝ, ∀ t ∈ Ico 0 T, ∀ x, S t x ≤ B)
    (hratio : ∀ t ∈ Ico a T, ∀ x y, S t x ≤ 2 * S t y) :
    ∀ t ∈ Ico a T, ∀ x,
      1 / (2 * C) ≤ (T - t) * S t x ∧ (T - t) * S t x ≤ 2 / c := by
  have hlarge := scalar_uniform_blowup_of_comparison S (by norm_num : (0 : ℝ) < 2) ha hcont
    (by
      intro t ht x hx
      obtain ⟨d, hd, hdc⟩ := hmin t ht x hx
      exact ⟨d, hd, (mul_nonneg hc.le (sq_nonneg _)).trans hdc⟩) hblow hratio
  have hlim := reciprocal_tendsto_zero_of_uniform_blowup S hlarge
  intro t ht x
  have ht0 : t ∈ Ico 0 T := ⟨ha.1.trans ht.1, ht.2⟩
  have hsub : Ico t T ⊆ Ico 0 T := fun s hs => ⟨ht0.1.trans hs.1, hs.2⟩
  have hinvcont : ContinuousOn (fun p : ℝ × X => (S p.1 p.2)⁻¹) (Ico t T ×ˢ univ) :=
    (hcont.mono (prod_mono hsub subset_rfl)).inv₀ (fun p hp => (hpos p.1 (hsub hp.1) p.2).ne')
  have hb := compact_terminal_bounds (fun s y => (S s y)⁻¹) ht.2 (by norm_num : (0 : ℝ) ≤ 1)
    hinvcont (c := c) (C := C)
    (by
      intro s hs y hy
      have hs0 : s ∈ Ico 0 T := hsub ⟨hs.1.le, hs.2⟩
      have hys : ∀ z, S s z ≤ S s y := fun z =>
        (inv_le_inv₀ (hpos s hs0 y) (hpos s hs0 z)).mp (hy z)
      obtain ⟨d, hd, hdC⟩ := hmax s ⟨ht0.1.trans_lt hs.1, hs.2⟩ y hys
      refine ⟨-d / S s y ^ 2, (hd.inv (hpos s hs0 y).ne').mono hsub, ?_⟩
      exact (le_div_iff₀ (sq_pos_of_pos (hpos s hs0 y))).mpr (by nlinarith))
    (by
      intro s hs y hy
      have hs0 : s ∈ Ico 0 T := hsub ⟨hs.1.le, hs.2⟩
      have hys : ∀ z, S s y ≤ S s z := fun z =>
        (inv_le_inv₀ (hpos s hs0 z) (hpos s hs0 y)).mp (hy z)
      obtain ⟨d, hd, hdc⟩ := hmin s ⟨ht0.1.trans_lt hs.1, hs.2⟩ y hys
      refine ⟨-d / S s y ^ 2, (hd.inv (hpos s hs0 y).ne').mono hsub, ?_⟩
      exact (div_le_iff₀ (sq_pos_of_pos (hpos s hs0 y))).mpr (by nlinarith)) hlim
    (by
      intro y z
      have h := hratio t ht z y
      have hz := hpos t ht0 z
      have hy := hpos t ht0 y
      norm_num
      rw [inv_eq_one_div]
      apply (div_le_iff₀ hy).mpr
      have h' := (div_le_div_iff_of_pos_right hz).mpr h
      simpa only [div_self hz.ne', div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h') x
  norm_num at hb
  have hp := hpos t ht0 x
  have heq : (S t x)⁻¹ * S t x = 1 := inv_mul_cancel₀ hp.ne'
  have hlo := mul_le_mul_of_nonneg_right hb.1 hp.le
  have hup := mul_le_mul_of_nonneg_right hb.2 hp.le
  constructor
  · apply (div_le_iff₀ (by positivity : 0 < 2 * C)).mpr
    nlinarith only [hup, heq]
  · apply (le_div_iff₀ hc).mpr
    nlinarith only [hlo, heq]

/-- Quantitative spatial constancy and an extremal derivative error give the reciprocal
extinction profile, without differentiating the extremal-value functions. -/
theorem reciprocal_power_profile_of_extrema
    (q : ℝ → X → ℝ) {a T c K δ : ℝ} (hc : 0 < c) (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (hcont : ContinuousOn (fun p : ℝ × X => q p.1 p.2) (Ico a T ×ˢ univ))
    (hmin : ∀ t ∈ Ioo a T, ∀ x, (∀ y, q t x ≤ q t y) →
      ∃ d, HasDerivWithinAt (fun s => q s x) d (Ico a T) t ∧ -c - K * (T - t) ^ δ ≤ d)
    (hmax : ∀ t ∈ Ioo a T, ∀ x, (∀ y, q t y ≤ q t x) →
      ∃ d, HasDerivWithinAt (fun s => q s x) d (Ico a T) t ∧ d ≤ -c)
    (hlim : ∀ x, Tendsto (fun t => q t x) (𝓝[<] T) (𝓝 0))
    (hratio : ∀ t ∈ Ico a T, ∀ x y, q t x ≤ (1 + K * (T - t) ^ δ) * q t y)
    {t : ℝ} (ht : t ∈ Ico a T) (ht1 : T - t ≤ 1) (x : X) :
    |q t x - c * (T - t)| ≤ K * (c + 1 + K) * (T - t) ^ (δ + 1) := by
  have hr : 0 < T - t := sub_pos.mpr ht.2
  have hrpow : 0 ≤ (T - t) ^ δ := Real.rpow_nonneg hr.le δ
  have hrpow1 : (T - t) ^ δ ≤ 1 := Real.rpow_le_one hr.le ht1 hδ
  let η := K * (T - t) ^ δ
  have hη : 0 ≤ η := mul_nonneg hK hrpow
  have hηK : η ≤ K := by simpa using mul_le_mul_of_nonneg_left hrpow1 hK
  have hsub : Ico t T ⊆ Ico a T := fun s hs => ⟨ht.1.trans hs.1, hs.2⟩
  have hb := compact_terminal_bounds q ht.2 hη (hcont.mono (prod_mono hsub subset_rfl))
    (c := c) (C := c + η)
    (by
      intro s hs y hy
      obtain ⟨d, hd, hbound⟩ := hmin s ⟨ht.1.trans_lt hs.1, hs.2⟩ y hy
      refine ⟨d, hd.mono hsub, ?_⟩
      have hpower := Real.rpow_le_rpow (sub_nonneg.mpr hs.2.le)
        (show T - s ≤ T - t by linarith [hs.1]) hδ
      have he := mul_le_mul_of_nonneg_left hpower hK
      dsimp [η]
      linarith)
    (by
      intro s hs y hy
      obtain ⟨d, hd, hbound⟩ := hmax s ⟨ht.1.trans_lt hs.1, hs.2⟩ y hy
      exact ⟨d, hd.mono hsub, hbound⟩) hlim (hratio t ht) x
  have hη1 : 0 < 1 + η := by linarith
  have hl : c * (T - t) - c * (T - t) * η ≤ q t x := by
    apply le_trans _ hb.1
    apply (le_div_iff₀ hη1).mpr
    nlinarith [mul_nonneg (mul_nonneg hc.le hr.le) (sq_nonneg η)]
  have hu : q t x - c * (T - t) ≤ (c + 1 + K) * η * (T - t) := by
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hηK hη) hr.le
    nlinarith only [hb.2, h]
  have heq : K * (c + 1 + K) * (T - t) ^ (δ + 1) =
      (c + 1 + K) * η * (T - t) := by
    rw [Real.rpow_add hr, Real.rpow_one]
    dsimp [η]
    ring
  rw [heq, abs_le]
  constructor
  · have hh : c * (T - t) * η ≤ (c + 1 + K) * η * (T - t) := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + K) (mul_nonneg hη hr.le)]
    linarith
  · exact hu

end Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay
