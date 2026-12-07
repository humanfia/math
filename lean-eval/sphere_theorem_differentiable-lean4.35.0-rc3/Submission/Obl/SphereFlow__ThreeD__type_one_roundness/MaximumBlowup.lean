import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.ScalarRate

/-!
# Blow-up of the scalar maximum without spatial comparison

The upper scalar evolution inequality and the continuation obstruction suffice to show
`1 ≤ c (T-t) S_max(t)`. Only the maximum is controlled here; the minimum and the spatial
ratio still require the geometric closing argument.
-/

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness

open Set Filter
open scoped Topology

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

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

omit [TopologicalSpace X] [CompactSpace X] in
/-- The additive Hamilton bound becomes a small gradient relative to the cube of the
scalar maximum once those maxima diverge. -/
theorem hamilton_relative_gradient (S G : ℝ → X → ℝ) {T : ℝ}
    (hpos : ∀ t ∈ Ico 0 T, ∀ x, 0 ≤ S t x)
    (hlarge : ∀ B : ℝ, ∃ a ∈ Ico 0 T, ∀ t ∈ Ico a T, ∀ x₀,
      (∀ y, S t y ≤ S t x₀) → B ≤ S t x₀)
    (hgradient : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 ≤ B ∧
      ∀ t ∈ Ico 0 T, ∀ x, G t x ≤ ε * S t x ^ 3 + B) :
    ∀ η : ℝ, 0 < η → ∃ a ∈ Ico 0 T, ∀ t ∈ Ico a T, ∀ x₀,
      (∀ y, S t y ≤ S t x₀) → ∀ x, G t x ≤ η ^ 2 * S t x₀ ^ 3 := by
  intro η hη
  let ε := η ^ 2 / 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨B, hB, hb⟩ := hgradient ε hε
  obtain ⟨a, ha, hlarge⟩ := hlarge (max 1 (B / ε))
  refine ⟨a, ha, ?_⟩
  intro t ht x₀ hx₀ x
  have htT : t ∈ Ico 0 T := ⟨ha.1.trans ht.1, ht.2⟩
  have hl := hlarge t ht x₀ hx₀
  have h1 : 1 ≤ S t x₀ := (le_max_left _ _).trans hl
  have hB' : B ≤ S t x₀ * ε := (div_le_iff₀ hε).mp ((le_max_right _ _).trans hl)
  have hcube : S t x₀ ≤ S t x₀ ^ 3 := by
    have hsq : 1 ≤ S t x₀ ^ 2 := by nlinarith [sq_nonneg (S t x₀ - 1)]
    nlinarith [mul_le_mul_of_nonneg_left hsq (hpos t htT x₀)]
  have hspatial : S t x ^ 3 ≤ S t x₀ ^ 3 := pow_le_pow_left₀ (hpos t htT x) (hx₀ x) 3
  have hsmall := mul_le_mul_of_nonneg_left hspatial hε.le
  have hB'' := mul_le_mul_of_nonneg_left hcube hε.le
  have hηeq : 2 * ε = η ^ 2 := by dsimp [ε]; ring
  nlinarith [hb t htT x]

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
