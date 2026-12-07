import Submission.Obl.iharm_constant_slope_comparison.Continuity

open Set Filter
open scoped Topology

namespace Submission.Obl.iharm_step_drift_from_optimizers

open Submission.Obl.iharm_constant_slope_comparison

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A spatial shear preserves the polynomial growth used for envelope continuity. -/
lemma quartic_growth_spatial_shear {f : E × ℝ → ℝ} (hf : HasQuarticGrowth f)
    (d : E) (t0 : ℝ) :
    HasQuarticGrowth (fun z : E × ℝ => f (z.1 + (z.2 - t0) • d, z.2)) := by
  obtain ⟨C, hC, hg⟩ := hf
  let A : ℝ := 1 + (1 + |t0|) * ‖d‖
  have hA : 1 ≤ A := by
    dsimp [A]
    exact le_add_of_nonneg_right (by positivity)
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hA4 : A ≤ A ^ 4 := by simpa using pow_le_pow_right₀ hA (by norm_num : 1 ≤ 4)
  have hA5 : 1 ≤ A ^ 5 := one_le_pow₀ hA
  refine ⟨C * A ^ 5, ?_, ?_⟩
  · simpa only [one_mul] using mul_le_mul hC hA5 zero_le_one (zero_le_one.trans hC)
  intro R hR x t hx ht
  have hR4 : 1 ≤ R ^ 4 := one_le_pow₀ hR
  have hAR : 1 ≤ A * R := by
    simpa only [one_mul] using mul_le_mul hA hR zero_le_one hA0
  have htime : |t - t0| ≤ (1 + |t0|) * R ^ 4 := by
    have h := abs_sub t t0
    have hm := mul_le_mul_of_nonneg_left hR4 (abs_nonneg t0)
    nlinarith only [h, ht, hm]
  have hspace : ‖x + (t - t0) • d‖ ≤ (A * R) ^ 4 := by
    calc
      ‖x + (t - t0) • d‖ ≤ ‖x‖ + ‖(t - t0) • d‖ := norm_add_le _ _
      _ = ‖x‖ + |t - t0| * ‖d‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ R ^ 4 + ((1 + |t0|) * R ^ 4) * ‖d‖ := by gcongr
      _ = A * R ^ 4 := by dsimp [A]; ring
      _ ≤ A ^ 4 * R ^ 4 := mul_le_mul_of_nonneg_right hA4 (by positivity)
      _ = (A * R) ^ 4 := by ring
  have htt : |t| ≤ (A * R) ^ 4 := by
    calc
      |t| ≤ R ^ 4 := ht
      _ ≤ A ^ 4 * R ^ 4 := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hA)
      _ = (A * R) ^ 4 := by ring
  calc
    |f (x + (t - t0) • d, t)| ≤ C * (A * R) ^ 5 := hg _ hAR _ _ hspace htt
    _ = (C * A ^ 5) * R ^ 5 := by ring

lemma clamp_time_quartic_bound (a t R : ℝ) (hR : 1 ≤ R) (ht : |t| ≤ R ^ 4) :
    |max a t| ≤ (1 + |a|) * R ^ 4 := by
  have hR4 : 1 ≤ R ^ 4 := one_le_pow₀ hR
  have hm := mul_le_mul_of_nonneg_left hR4 (abs_nonneg a)
  apply abs_le.2
  constructor
  · have hma : a ≤ max a t := le_max_left _ _
    linarith only [neg_abs_le a, hma, hR4, hm]
  · apply max_le
    · linarith only [le_abs_self a, hR4, hm]
    · linarith only [le_abs_self t, ht, hm, abs_nonneg a]

/-- Clamping below a positive time extends the sandwich to a global growth bound. -/
lemma clamped_sandwich_quartic {v W : E × ℝ → ℝ} {κ a : ℝ}
    (hg : HasQuarticGrowth v) (ha : 0 < a)
    (hsand : ∀ z : E × ℝ, 0 < z.2 → v z - κ ^ 2 * z.2 / 2 ≤ W z ∧ W z ≤ v z) :
    HasQuarticGrowth (fun z : E × ℝ => W (z.1, max a z.2)) := by
  obtain ⟨C, hC, hbound⟩ := hg
  let A : ℝ := 1 + |a|
  have hA : 1 ≤ A := by
    dsimp [A]
    exact le_add_of_nonneg_right (by positivity)
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hA4 : A ≤ A ^ 4 := by simpa using pow_le_pow_right₀ hA (by norm_num : 1 ≤ 4)
  have hA5 : 1 ≤ A ^ 5 := one_le_pow₀ hA
  have hCA : 1 ≤ C * A ^ 5 := by
    simpa only [one_mul] using mul_le_mul hC hA5 zero_le_one (zero_le_one.trans hC)
  refine ⟨C * A ^ 5 + κ ^ 2 * A / 2, (by linarith only [hCA, show 0 ≤ κ ^ 2 * A / 2 by positivity]), ?_⟩
  intro R hR x t hx ht
  have hR4 : 1 ≤ R ^ 4 := one_le_pow₀ hR
  have hR45 : R ^ 4 ≤ R ^ 5 := pow_le_pow_right₀ hR (by norm_num)
  have hAR : 1 ≤ A * R := by
    simpa only [one_mul] using mul_le_mul hA hR zero_le_one hA0
  have htime : |max a t| ≤ A * R ^ 4 := clamp_time_quartic_bound a t R hR ht
  have hspace' : ‖x‖ ≤ (A * R) ^ 4 := by
    calc
      ‖x‖ ≤ R ^ 4 := hx
      _ ≤ A ^ 4 * R ^ 4 := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hA)
      _ = (A * R) ^ 4 := by ring
  have htime' : |max a t| ≤ (A * R) ^ 4 := by
    calc
      |max a t| ≤ A * R ^ 4 := htime
      _ ≤ A ^ 4 * R ^ 4 := mul_le_mul_of_nonneg_right hA4 (by positivity)
      _ = (A * R) ^ 4 := by ring
  have hval := hbound (A * R) hAR x (max a t) hspace' htime'
  have hs := hsand (x, max a t) (ha.trans_le (le_max_left _ _))
  have hcorr : 0 ≤ κ ^ 2 * max a t / 2 := by positivity
  have hwabs : |W (x, max a t)| ≤ |v (x, max a t)| + κ ^ 2 * max a t / 2 := by
    apply abs_le.2
    constructor
    · linarith only [hs.1, neg_abs_le (v (x, max a t))]
    · linarith only [hs.2, le_abs_self (v (x, max a t)), hcorr]
  have hmax : max a t ≤ A * R ^ 5 := by
    calc
      max a t ≤ |max a t| := le_abs_self _
      _ ≤ A * R ^ 4 := htime
      _ ≤ A * R ^ 5 := mul_le_mul_of_nonneg_left hR45 hA0
  calc
    |W (x, max a t)| ≤ |v (x, max a t)| + κ ^ 2 * max a t / 2 := hwabs
    _ ≤ C * (A * R) ^ 5 + κ ^ 2 * (A * R ^ 5) / 2 := by gcongr
    _ = (C * A ^ 5 + κ ^ 2 * A / 2) * R ^ 5 := by ring

/-- Positive-time envelope continuity along a moving affine spatial center, including length zero. -/
lemma continuousOn_moving_forward [FiniteDimensional ℝ E] {v W : E × ℝ → ℝ} {κ : ℝ}
    (hg : HasQuarticGrowth v) (hcW : ContinuousOn W {z : E × ℝ | 0 < z.2})
    (hsand : ∀ z : E × ℝ, 0 < z.2 → v z - κ ^ 2 * z.2 / 2 ≤ W z ∧ W z ≤ v z)
    (P : ℝ → E × ℝ → ℝ)
    (hP : ∀ r z, P r z = sSup (Set.range fun w : E =>
      W (w, z.2 + r) - ‖w - z.1‖ ^ 2 / (2 * r)))
    (x d : E) (t : ℝ) (ht : 0 < t) :
    ContinuousOn (fun r : ℝ => if r = 0 then W (x, t) else P r (x + r • d, t)) (Set.Ici 0) := by
  let a : ℝ := t / 2
  have ha : 0 < a := by dsimp [a]; positivity
  let g : E × ℝ → ℝ := fun z => W (z.1, max a z.2)
  have hgc : Continuous g := by
    apply hcW.comp_continuous (by fun_prop)
    intro z
    exact ha.trans_le (le_max_left _ _)
  have hgg : HasQuarticGrowth g := clamped_sandwich_quartic hg ha hsand
  let F : E × ℝ → ℝ := fun z => g (z.1 + (z.2 - t) • d, z.2)
  have hFc : Continuous F := by
    exact hgc.comp (show Continuous (fun z : E × ℝ => (z.1 + (z.2 - t) • d, z.2)) by fun_prop)
  have hFg : HasQuarticGrowth F := quartic_growth_spatial_shear hgg d t
  have hcont := forwardEnvelope_continuousOn hFg hFc x t
  apply hcont.congr
  intro r hr
  have hrt : a ≤ t + r := by
    have hrle : 0 ≤ r := hr
    dsimp [a]
    linarith only [ht, hrle]
  have hFt : F (x, t) = W (x, t) := by
    dsimp [F, g]
    rw [sub_self, zero_smul, add_zero, max_eq_right (show a ≤ t by dsimp [a]; linarith only [ht])]
  by_cases hr0 : r = 0
  · simp [hr0, hFt]
  simp only [if_neg hr0]
  rw [hP, forwardEnvelope]
  have hFval (w : E) : F (w, t + r) = W (w + r • d, t + r) := by
    dsimp [F, g]
    rw [show t + r - t = r by ring, max_eq_right hrt]
  simp only [Prod.fst, Prod.snd, hFval]
  congr 1
  ext b
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨w - r • d, ?_⟩
    change W ((w - r • d) + r • d, t + r) - ‖(w - r • d) - x‖ ^ 2 / (2 * r) = _
    rw [sub_add_cancel, show (w - r • d) - x = w - (x + r • d) by abel]
  · rintro ⟨w, rfl⟩
    refine ⟨w + r • d, ?_⟩
    change W (w + r • d, t + r) - ‖(w + r • d) - (x + r • d)‖ ^ 2 / (2 * r) = _
    rw [show (w + r • d) - (x + r • d) = w - x by abel]

/-- Positive-time forward envelopes have maximizers and the usual competitor inequality. -/
lemma forward_data_on_positive_times [FiniteDimensional ℝ E] {v W : E × ℝ → ℝ} {κ : ℝ}
    (hg : HasQuarticGrowth v) (hcW : ContinuousOn W {z : E × ℝ | 0 < z.2})
    (hsand : ∀ z : E × ℝ, 0 < z.2 → v z - κ ^ 2 * z.2 / 2 ≤ W z ∧ W z ≤ v z)
    (P : ℝ → E × ℝ → ℝ)
    (hP : ∀ r z, P r z = sSup (Set.range fun w : E =>
      W (w, z.2 + r) - ‖w - z.1‖ ^ 2 / (2 * r)))
    (x : E) (t ell : ℝ) (ht : 0 < t) (hell : 0 < ell) :
    ∃ y : E, P ell (x, t) = W (y, t + ell) - ‖y - x‖ ^ 2 / (2 * ell) ∧
      ∀ w : E, W (w, t + ell) - ‖w - x‖ ^ 2 / (2 * ell) ≤ P ell (x, t) := by
  let a : ℝ := t / 2
  have ha : 0 < a := by dsimp [a]; positivity
  let g : E × ℝ → ℝ := fun z => W (z.1, max a z.2)
  have hgc : Continuous g := by
    apply hcW.comp_continuous (by fun_prop)
    intro z
    exact ha.trans_le (le_max_left _ _)
  have hgg : HasQuarticGrowth g := clamped_sandwich_quartic hg ha hsand
  have hslice (w : E) : g (w, t + ell) = W (w, t + ell) := by
    dsimp [g]
    rw [max_eq_right (show a ≤ t + ell by dsimp [a]; linarith only [ht, hell])]
  have heq : forwardEnvelope g x t ell = P ell (x, t) := by
    rw [forwardEnvelope, hP]
    simp only [hslice]
  obtain ⟨y, hy⟩ := forwardEnvelope_attained hgg hgc x t ell hell
  rw [heq, hslice] at hy
  refine ⟨y, hy, ?_⟩
  intro w
  have h := le_forwardEnvelope hgg hgc x w t ell hell
  rwa [heq, hslice] at h

end Submission.Obl.iharm_step_drift_from_optimizers
