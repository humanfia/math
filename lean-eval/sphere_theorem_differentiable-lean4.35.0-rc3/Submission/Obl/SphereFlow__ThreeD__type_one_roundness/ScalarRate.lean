import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.Comparison
import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.Pinching
import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.Rate

/-!
The scalar extinction rate, assuming asymptotic spatial constancy. The continuation
obstruction is used here to prove uniform divergence, rather than assuming an endpoint
limit. The geometric task is to supply the spatial comparison and the scalar evolution
bounds at extrema.
-/

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness

open Set Filter
open scoped Topology

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- A continuous scalar on a compact space-time slab is bounded before the terminal time. -/
theorem scalar_bounded_on_initial_intervals
    (S : ℝ → X → ℝ) {T : ℝ}
    (hcont : ContinuousOn (fun p : ℝ × X => S p.1 p.2) (Ico 0 T ×ˢ univ)) :
    ∀ a < T, ∃ B : ℝ, ∀ t ∈ Ico 0 a, ∀ x, S t x ≤ B := by
  intro a ha
  have hc : ContinuousOn (fun p : ℝ × X => S p.1 p.2) (Icc 0 a ×ˢ univ) :=
    hcont.mono (fun p hp => ⟨⟨hp.1.1, hp.1.2.trans_lt ha⟩, hp.2⟩)
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_univ).bddAbove_image hc
  exact ⟨B, fun t ht x => hB ⟨(t, x), ⟨⟨ht.1, ht.2.le⟩, mem_univ x⟩, rfl⟩⟩

/-- A nondecreasing spatial minimum and one uniform spatial comparison turn a global
unboundedness obstruction into uniform divergence at the terminal time. -/
theorem scalar_uniform_blowup_of_comparison
    (S : ℝ → X → ℝ) {T K a : ℝ} (hK : 0 < K) (ha : a ∈ Ico 0 T)
    (hcont : ContinuousOn (fun p : ℝ × X => S p.1 p.2) (Ico 0 T ×ˢ univ))
    (hmin : ∀ t ∈ Ioo 0 T, ∀ x, (∀ y, S t x ≤ S t y) →
      ∃ d, HasDerivWithinAt (fun s => S s x) d (Ico 0 T) t ∧ 0 ≤ d)
    (hblow : ¬ ∃ B : ℝ, ∀ t ∈ Ico 0 T, ∀ x, S t x ≤ B)
    (hcomp : ∀ t ∈ Ico a T, ∀ x y, S t x ≤ K * S t y) :
    ∀ B : ℝ, ∃ b ∈ Ico 0 T, ∀ t ∈ Ico b T, ∀ x, B ≤ S t x := by
  intro B
  have htail := unbounded_on_every_tail S (scalar_bounded_on_initial_intervals S hcont)
    hblow ha.2
  push Not at htail
  obtain ⟨b, hb, x, hx⟩ := htail (K * B)
  have hb0 : 0 ≤ b := ha.1.trans hb.1
  have hinitial : ∀ y, B ≤ S b y := by
    intro y
    exact ((mul_lt_mul_iff_right₀ hK).mp (hx.trans_le (hcomp b hb x y))).le
  refine ⟨b, ⟨hb0, hb.2⟩, ?_⟩
  intro t ht y
  have hsub : Icc b t ⊆ Ico 0 T :=
    fun s hs => ⟨hb0.trans hs.1, hs.2.trans_lt ht.2⟩
  apply compact_minimum S ht.1 (hcont.mono (prod_mono hsub subset_rfl)) _ hinitial y
  intro s hs z hz
  obtain ⟨d, hd, hd0⟩ := hmin s ⟨hb0.trans_lt hs.1, hs.2.trans_lt ht.2⟩ z hz
  exact ⟨d, hd.mono hsub, hd0⟩

omit [TopologicalSpace X] [CompactSpace X] in
/-- Convert uniform divergence on tails to the pointwise zero limit of the reciprocal. -/
theorem reciprocal_tendsto_zero_of_uniform_blowup
    (S : ℝ → X → ℝ) {T : ℝ}
    (hlarge : ∀ B : ℝ, ∃ b ∈ Ico 0 T, ∀ t ∈ Ico b T, ∀ x, B ≤ S t x)
    (x : X) : Tendsto (fun t => (S t x)⁻¹) (𝓝[<] T) (𝓝 0) := by
  apply Tendsto.inv_tendsto_atTop
  apply tendsto_atTop.2
  intro B
  obtain ⟨b, hb, hB⟩ := hlarge B
  filter_upwards [Ico_mem_nhdsLT hb.2] with t ht
  exact hB t ht x

/-- The scalar extinction rate follows from asymptotic spatial constancy, the sharp
lower evolution inequality at minima, and an asymptotically sharp upper inequality at
maxima. No regularity of the extremal-value functions is needed. -/
theorem scalar_rate_of_extremal_evolution
    (S : ℝ → X → ℝ) {T c : ℝ} (hc : 0 < c)
    (hcont : ContinuousOn (fun p : ℝ × X => S p.1 p.2) (Ico 0 T ×ˢ univ))
    (hpos : ∀ t ∈ Ico 0 T, ∀ x, 0 < S t x)
    (hmin : ∀ t ∈ Ioo 0 T, ∀ x, (∀ y, S t x ≤ S t y) →
      ∃ d, HasDerivWithinAt (fun s => S s x) d (Ico 0 T) t ∧ c * S t x ^ 2 ≤ d)
    (hmax : ∀ η : ℝ, 0 < η → ∃ a ∈ Ico 0 T,
      ∀ t ∈ Ioo a T, ∀ x, (∀ y, S t y ≤ S t x) →
        ∃ d, HasDerivWithinAt (fun s => S s x) d (Ico 0 T) t ∧
          d ≤ (c + η) * S t x ^ 2)
    (hblow : ¬ ∃ B : ℝ, ∀ t ∈ Ico 0 T, ∀ x, S t x ≤ B)
    (hratio : ∀ η : ℝ, 0 < η → ∃ a ∈ Ico 0 T,
      ∀ t ∈ Ico a T, ∀ x y, S t x ≤ (1 + η) * S t y) :
    ∀ ε : ℝ, 0 < ε → ∃ a ∈ Ico 0 T,
      ∀ t ∈ Ico a T, ∀ x, |c * (T - t) * S t x - 1| ≤ ε := by
  obtain ⟨a₁, ha₁, hcomp⟩ := hratio 1 zero_lt_one
  have hlarge := scalar_uniform_blowup_of_comparison S
    (show (0 : ℝ) < 1 + 1 by norm_num) ha₁ hcont
    (by
      intro t ht x hx
      obtain ⟨d, hd, hdc⟩ := hmin t ht x hx
      exact ⟨d, hd, (mul_nonneg hc.le (sq_nonneg _)).trans hdc⟩) hblow hcomp
  have hlim := reciprocal_tendsto_zero_of_uniform_blowup S hlarge
  intro ε hε
  let η := min (c / 2) (ε * c / 4)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηc : η < c := (min_le_left _ _).trans_lt (by linarith)
  have hηhalf : η ≤ c / 2 := min_le_left _ _
  have hηε : η ≤ ε * c / 4 := min_le_right _ _
  let ρ := min 1 (η / (c + 2))
  have hρ : 0 < ρ := lt_min zero_lt_one (div_pos hη (by linarith))
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  have hρη : (c + 2) * ρ ≤ η := by
    have := (le_div_iff₀ (show 0 < c + 2 by linarith)).mp (min_le_right 1 (η / (c + 2)))
    simpa only [mul_comm] using this
  obtain ⟨a₂, ha₂, hupper⟩ := hmax ρ hρ
  obtain ⟨a₃, ha₃, hspatial⟩ := hratio ρ hρ
  let a := max a₂ a₃
  have ha : a ∈ Ico 0 T :=
    ⟨ha₂.1.trans (le_max_left _ _), max_lt ha₂.2 ha₃.2⟩
  refine ⟨a, ha, ?_⟩
  intro t ht x
  have ht0 : t ∈ Ico 0 T := ⟨ha.1.trans ht.1, ht.2⟩
  have hsub : Ico t T ⊆ Ico 0 T := fun s hs => ⟨ht0.1.trans hs.1, hs.2⟩
  have hinvcont : ContinuousOn (fun p : ℝ × X => (S p.1 p.2)⁻¹) (Ico t T ×ˢ univ) :=
    (hcont.mono (prod_mono hsub subset_rfl)).inv₀
      (fun p hp => (hpos p.1 (hsub hp.1) p.2).ne')
  have hbounds := compact_terminal_bounds (fun s y => (S s y)⁻¹) ht.2 hρ.le hinvcont
    (c := c) (C := c + ρ)
    (by
      intro s hs y hy
      have hs0 : s ∈ Ico 0 T := hsub ⟨hs.1.le, hs.2⟩
      have hys : ∀ z, S s z ≤ S s y := fun z =>
        (inv_le_inv₀ (hpos s hs0 y) (hpos s hs0 z)).mp (hy z)
      obtain ⟨d, hd, hdC⟩ := hupper s
        ⟨(le_max_left a₂ a₃).trans_lt (ht.1.trans_lt hs.1), hs.2⟩ y hys
      refine ⟨-d / S s y ^ 2, (hd.inv (hpos s hs0 y).ne').mono hsub, ?_⟩
      exact (le_div_iff₀ (sq_pos_of_pos (hpos s hs0 y))).mpr (by nlinarith))
    (by
      intro s hs y hy
      have hs0 : s ∈ Ico 0 T := hsub ⟨hs.1.le, hs.2⟩
      have hys : ∀ z, S s y ≤ S s z := fun z =>
        (inv_le_inv₀ (hpos s hs0 z) (hpos s hs0 y)).mp (hy z)
      obtain ⟨d, hd, hdc⟩ := hmin s ⟨ht0.1.trans_lt hs.1, hs.2⟩ y hys
      refine ⟨-d / S s y ^ 2, (hd.inv (hpos s hs0 y).ne').mono hsub, ?_⟩
      exact (div_le_iff₀ (sq_pos_of_pos (hpos s hs0 y))).mpr (by nlinarith))
    hlim
    (by
      intro y z
      have hratio' := hspatial t ⟨(le_max_right a₂ a₃).trans ht.1, ht.2⟩ z y
      rw [inv_eq_one_div]
      apply (div_le_iff₀ (hpos t ht0 y)).mpr
      have hz : 0 < S t z := hpos t ht0 z
      have := (div_le_div_iff_of_pos_right hz).mpr hratio'
      simpa only [div_self hz.ne', div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using this)
    x
  have hdt : 0 ≤ T - t := sub_nonneg.mpr ht.2.le
  have hlow : (c - η) * (T - t) ≤ (S t x)⁻¹ := by
    apply le_trans _ hbounds.1
    apply (le_div_iff₀ (show 0 < 1 + ρ by linarith)).mpr
    have hsmall : (c - η) * (1 + ρ) ≤ c := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hsmall hdt]
  have hupp : (S t x)⁻¹ ≤ (c + η) * (T - t) := by
    apply hbounds.2.trans
    have hsmall : (1 + ρ) * (c + ρ) ≤ c + η := by
      nlinarith [mul_nonneg hρ.le (sub_nonneg.mpr hρ1)]
    exact mul_le_mul_of_nonneg_right hsmall hdt
  have herr : |(S t x)⁻¹ - c * (T - t)| ≤ η * (T - t) := by
    rw [abs_le]
    constructor <;> nlinarith
  apply (normalized_rate_of_inverse_estimate (hpos t ht0 x) hη.le hηc herr).trans
  apply (div_le_iff₀ (sub_pos.mpr hηc)).mpr
  nlinarith [mul_le_mul_of_nonneg_left hηhalf hε.le]

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
