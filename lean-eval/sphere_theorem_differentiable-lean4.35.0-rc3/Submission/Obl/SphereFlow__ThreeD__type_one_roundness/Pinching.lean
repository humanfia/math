import Mathlib

/-!
Elementary asymptotics of the pinching estimate. The eventual lower bound on curvature
is explicit: it must be supplied by the spatial and parabolic part of the argument.
-/

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness

open Filter
open scoped Topology

/-- The sublinear pinching bound becomes a relative error at sufficiently large curvature. -/
theorem pinching_threshold (C δ η : ℝ) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ B : ℝ, 0 < B ∧ ∀ q : ℝ, B ≤ q → C * q ^ (1 - δ) ≤ η * q := by
  have hlim : Tendsto (fun q : ℝ => C * q ^ (-δ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hδ).const_mul C
  obtain ⟨b, hb⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 η hη)
  refine ⟨max b 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro q hq
  have hqpos : 0 < q := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hq)
  have hsmall := hb q ((le_max_left _ _).trans hq)
  have hpow : q ^ (1 - δ) = q * q ^ (-δ) := by
    rw [sub_eq_add_neg, Real.rpow_add hqpos, Real.rpow_one]
  rw [hpow]
  nlinarith [mul_le_mul_of_nonneg_right hsmall.le hqpos.le]

/-- Once all reference curvatures diverge uniformly, sublinear pinching controls the
relative spread uniformly over any family of directions. -/
theorem relative_pinching_eventually
    {α β : Type*} {l : Filter α} (q : α → β → ℝ)
    (C δ : ℝ) (hδ : 0 < δ)
    (hlarge : ∀ B : ℝ, ∀ᶠ t in l, ∀ i, B ≤ q t i)
    (hpinch : ∀ᶠ t in l, ∀ i j, |q t i - q t j| ≤ C * q t j ^ (1 - δ))
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ t in l, ∀ i j, |q t i - q t j| ≤ η * q t j := by
  obtain ⟨B, -, hB⟩ := pinching_threshold C δ η hδ hη
  filter_upwards [hlarge B, hpinch] with t ht hp i j
  exact (hp i j).trans (hB _ (ht j))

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

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
