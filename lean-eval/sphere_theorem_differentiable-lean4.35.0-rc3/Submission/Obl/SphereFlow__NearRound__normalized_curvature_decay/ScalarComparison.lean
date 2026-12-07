import Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay.CompactComparison

/-! Scalar comparison, relocated from same-tree o083/x0300. -/

namespace Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay

open Set Filter
open scoped Topology

/-- Boundedness on every initial compact interval moves an obstruction to every tail. -/
theorem unbounded_on_every_tail
    {X : Type*} (f : ℝ → X → ℝ) {T : ℝ}
    (hlocal : ∀ a < T, ∃ B : ℝ, ∀ t ∈ Set.Ico 0 a, ∀ x, f t x ≤ B)
    (hunbounded : ¬ ∃ B : ℝ, ∀ t ∈ Set.Ico 0 T, ∀ x, f t x ≤ B)
    {a : ℝ} (ha : a < T) :
    ¬ ∃ B : ℝ, ∀ t ∈ Set.Ico a T, ∀ x, f t x ≤ B := by
  rintro ⟨B, hB⟩
  obtain ⟨A, hA⟩ := hlocal a ha
  apply hunbounded
  refine ⟨max A B, ?_⟩
  intro t ht x
  by_cases hta : t < a
  · exact (hA t ⟨ht.1, hta⟩ x).trans (le_max_left _ _)
  · exact (hB t ⟨le_of_not_gt hta, ht.2⟩ x).trans (le_max_right _ _)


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

/-- A quadratic upper evolution bound at scalar maxima gives a lower blow-up rate for
every maximum, solely from the continuation obstruction. -/
theorem scalar_maximum_lower_rate (S : ℝ → X → ℝ) {T c : ℝ} (hc : 0 < c)
    (hcont : ContinuousOn (fun p : ℝ × X => S p.1 p.2) (Ico 0 T ×ˢ univ))
    (hpos : ∀ t ∈ Ico 0 T, ∀ x, 0 < S t x)
    (hmax : ∀ t ∈ Ioo 0 T, ∀ x, (∀ y, S t y ≤ S t x) →
      ∃ d, HasDerivWithinAt (fun s => S s x) d (Ico 0 T) t ∧ d ≤ c * S t x ^ 2)
    (hblow : ¬ ∃ B : ℝ, ∀ t ∈ Ico 0 T, ∀ x, S t x ≤ B)
    {a : ℝ} (ha : a ∈ Ico 0 T) (x₀ : X) (hx₀ : ∀ y, S a y ≤ S a x₀) :
    1 ≤ c * (T - a) * S a x₀ := by
  by_contra hbad
  have hbad : c * (T - a) * S a x₀ < 1 := lt_of_not_ge hbad
  have hxpos := hpos a ha x₀
  let b := (S a x₀)⁻¹ - c * (T - a)
  have hb : 0 < b := by
    dsimp [b]
    rw [sub_pos, inv_eq_one_div]
    exact (lt_div_iff₀ hxpos).mpr hbad
  have htail := unbounded_on_every_tail S (scalar_bounded_on_initial_intervals S hcont)
    hblow ha.2
  apply htail
  refine ⟨b⁻¹, ?_⟩
  intro t ht x
  have hsub : Icc a t ⊆ Ico 0 T :=
    fun r hr => ⟨ha.1.trans hr.1, hr.2.trans_lt ht.2⟩
  have hinvcont : ContinuousOn (fun p : ℝ × X => (S p.1 p.2)⁻¹) (Icc a t ×ˢ univ) :=
    (hcont.mono (prod_mono hsub subset_rfl)).inv₀
      (fun p hp => (hpos p.1 (hsub hp.1) p.2).ne')
  have hbound : (S a x₀)⁻¹ - c * (t - a) ≤ (S t x)⁻¹ := by
    apply compact_linear_lower (fun r y => (S r y)⁻¹) ht.1 hinvcont
    · intro r hr y hmin
      have hrT : r ∈ Ico 0 T := hsub ⟨hr.1.le, hr.2⟩
      have hys : ∀ z, S r z ≤ S r y := fun z =>
        (inv_le_inv₀ (hpos r hrT y) (hpos r hrT z)).mp (hmin z)
      obtain ⟨d, hd, hdc⟩ := hmax r ⟨ha.1.trans_lt hr.1, hrT.2⟩ y hys
      refine ⟨-d / S r y ^ 2, (hd.inv (hpos r hrT y).ne').mono hsub, ?_⟩
      exact (le_div_iff₀ (sq_pos_of_pos (hpos r hrT y))).mpr (by nlinarith)
    · intro y
      exact (inv_le_inv₀ hxpos (hpos a ha y)).mpr (hx₀ y)
  have hbx : b ≤ (S t x)⁻¹ := by
    dsimp [b]
    have hct : c * (t - a) ≤ c * (T - a) :=
      mul_le_mul_of_nonneg_left (by linarith [ht.2]) hc.le
    linarith
  have htT : t ∈ Ico 0 T := ⟨ha.1.trans ht.1, ht.2⟩
  simpa only [inv_inv] using
    (inv_le_inv₀ (inv_pos.mpr (hpos t htT x)) hb).mpr hbx

omit [TopologicalSpace X] [CompactSpace X] in
/-- Every scalar maximum diverges uniformly as the terminal time is approached. -/
theorem scalar_maxima_eventually_large (S : ℝ → X → ℝ) {T c : ℝ}
    (hT : 0 < T) (hc : 0 < c)
    (hrate : ∀ t ∈ Ico 0 T, ∀ x₀, (∀ y, S t y ≤ S t x₀) →
      1 ≤ c * (T - t) * S t x₀) :
    ∀ B : ℝ, ∃ a ∈ Ico 0 T, ∀ t ∈ Ico a T, ∀ x₀,
      (∀ y, S t y ≤ S t x₀) → B ≤ S t x₀ := by
  intro B
  let Q := max B 1
  have hQ : 0 < Q := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let a := max 0 (T - (c * Q)⁻¹)
  have ha0 : 0 ≤ a := le_max_left _ _
  have haT : a < T := max_lt hT (by have := inv_pos.mpr (mul_pos hc hQ); linarith)
  refine ⟨a, ⟨ha0, haT⟩, ?_⟩
  intro t ht x₀ hx₀
  have htT : t ∈ Ico 0 T := ⟨ha0.trans ht.1, ht.2⟩
  have hdt : T - t ≤ (c * Q)⁻¹ := by
    have := (le_max_right (0 : ℝ) (T - (c * Q)⁻¹)).trans ht.1
    linarith
  have hprod : c * (T - t) * Q ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left hdt (mul_pos hc hQ).le
    have hinv : (c * Q) * (c * Q)⁻¹ = 1 := mul_inv_cancel₀ (mul_pos hc hQ).ne'
    rw [hinv] at hh
    nlinarith
  have hscale : 0 < c * (T - t) := mul_pos hc (sub_pos.mpr ht.2)
  have hQle : Q ≤ S t x₀ :=
    (mul_le_mul_iff_right₀ hscale).mp (hprod.trans (hrate t htT x₀ hx₀))
  exact (le_max_left _ _).trans hQle


end Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay
