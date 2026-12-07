-- Adapted from this LOT tree, o060/x0157 at 85118ab, Dissipation.lean.
import Mathlib

/-! # Action inequalities on an entire cylinder with a unit varying interval -/

noncomputable section

namespace Submission.Obl.Weinstein__forcedCrossingSlabBudget

open Set Filter MeasureTheory
open scoped Topology Interval

private theorem decreasing_ends {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (h : ∀ t, t < 0 ∨ 1 < t → deriv f t ≤ 0) :
    AntitoneOn f (Iic 0) ∧ AntitoneOn f (Ici 1) := by
  refine ⟨antitoneOn_of_deriv_nonpos (convex_Iic _) hf.continuous.continuousOn hf.differentiableOn ?_,
    antitoneOn_of_deriv_nonpos (convex_Ici _) hf.continuous.continuousOn hf.differentiableOn ?_⟩
  · intro t ht
    exact h t (.inl (by simpa using ht))
  · intro t ht
    exact h t (.inr (by simpa using ht))

/-- Bounds on the two autonomous ends of a decreasing action supply actual
limits on both tails, ordered by the specified crossing levels. -/
theorem limits_of_end_bounds {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hd : ∀ t, t < 0 ∨ 1 < t → deriv f t ≤ 0) {l v : ℝ}
    (left : ∀ t ≤ 0, f t ≤ l) (right : ∀ t ≥ 1, v ≤ f t) :
    ∃ a b, Tendsto f atBot (𝓝 a) ∧ Tendsto f atTop (𝓝 b) ∧ a ≤ l ∧ v ≤ b := by
  obtain ⟨lo,hi⟩ := decreasing_ends hf hd
  let L (s : ℝ) := f (min s 0)
  let R (s : ℝ) := f (max s 1)
  have monoL : Antitone L := fun _ _ hrs =>
    lo (mem_Iic.mpr (min_le_right ..)) (mem_Iic.mpr (min_le_right ..)) (min_le_min_right _ hrs)
  have monoR : Antitone R := fun _ _ hrs =>
    hi (mem_Ici.mpr (le_max_right ..)) (mem_Ici.mpr (le_max_right ..)) (max_le_max_right _ hrs)
  have bL (s : ℝ) : L s ≤ l := left _ (min_le_right ..)
  have bR (s : ℝ) : v ≤ R s := right _ (le_max_right ..)
  have eL : L =ᶠ[atBot] f := (eventually_le_atBot (0:ℝ)).mono fun s hs => by
    simp only [L,min_eq_left hs]
  have eR : R =ᶠ[atTop] f := (eventually_ge_atTop (1:ℝ)).mono fun s hs => by
    simp only [R,max_eq_left hs]
  exact ⟨_,_,(tendsto_atBot_ciSup monoL ⟨l,Set.forall_mem_range.mpr bL⟩).congr' eL,
    (tendsto_atTop_ciInf monoR ⟨v,Set.forall_mem_range.mpr bR⟩).congr' eR,
    ciSup_le bL,le_ciInf bR⟩

/-- If the parameter work absorbs at most half of the instantaneous kinetic
energy on the varying interval, bounded limiting actions control *every*
symmetric slab, including both infinite autonomous ends. -/
theorem kinetic_bound_of_rates {A k : ℝ → ℝ} {left right C : ℝ}
    (hA : Differentiable ℝ A) (hk : Continuous k) (hk₀ : ∀ t, 0 ≤ k t)
    (hleft : Tendsto A atBot (𝓝 left)) (hright : Tendsto A atTop (𝓝 right))
    (hends : ∀ t, t < 0 ∨ 1 < t → deriv A t + k t ≤ 0)
    (hramp : ∀ t ∈ Ioo (0 : ℝ) 1, deriv A t + k t / 2 ≤ C) :
    ∀ T : ℝ, 0 ≤ T → (∫ t in -T..T, k t) ≤ 2 * (left - right + C) := by
  let accum (t : ℝ) := ∫ s in (0 : ℝ)..t, k s
  let f (t : ℝ) := A t + accum t / 2
  have hd (t : ℝ) : HasDerivAt f (deriv A t + k t / 2) t :=
    (hA t).hasDerivAt.add ((hk.integral_hasStrictDerivAt 0 t).hasDerivAt.div_const 2)
  have hf : Differentiable ℝ f := fun t => (hd t).differentiableAt
  obtain ⟨hl,hr⟩ := decreasing_ends hf (fun t ht => by rw [(hd t).deriv]; linarith [hends t ht, hk₀ t])
  obtain ⟨u,hu,hs⟩ := exists_deriv_eq_slope f zero_lt_one hf.continuous.continuousOn hf.differentiableOn
  have step : f 1 - f 0 ≤ C := by
    simp only [sub_zero, div_one, (hd u).deriv] at hs
    exact hs ▸ hramp u hu
  intro T hT
  have htail : ∀ᶠ S : ℝ in atTop, (∫ t in -T..T, k t) ≤ 2*(A (-S) - A S + C) := by
    filter_upwards [eventually_ge_atTop (max T 1)] with S hS
    have hTS := (le_max_left ..).trans hS
    have hS₁ := (le_max_right ..).trans hS
    have hS₀ : -S ≤ 0 := by linarith
    have low := hl (show -S ∈ Iic 0 from hS₀) (mem_Iic.mpr le_rfl) hS₀
    have high := hr (mem_Ici.mpr le_rfl) (show S ∈ Ici 1 from hS₁) hS₁
    have hsub : (∫ t in -S..S, k t) = accum S - accum (-S) := by
      have h := intervalIntegral.integral_add_adjacent_intervals
        (hk.intervalIntegrable (μ := volume) 0 (-S)) (hk.intervalIntegrable (-S) S)
      dsimp [accum]
      linarith
    have hle := intervalIntegral.integral_mono_interval (μ := volume) (neg_le_neg hTS) (by linarith : -T ≤ T)
      hTS (ae_of_all _ hk₀) (hk.intervalIntegrable (-S) S)
    change A 0 + accum 0/2 ≤ A (-S) + accum (-S)/2 at low
    change A S + accum S/2 ≤ A 1 + accum 1/2 at high
    dsimp only [f] at step
    linarith only [low, high, step, hsub, hle]
  exact ge_of_tendsto (((hleft.comp tendsto_neg_atTop_atBot).sub hright).add_const C |>.const_mul 2) htail

/-- The increase between critical ends is bounded by the integral of the
upper rate on the unit interval and the regularizing action error there. -/
theorem gain_bound_of_rates {A G : ℝ → ℝ} {left right ε : ℝ}
    (hA : Differentiable ℝ A) (hG : Continuous G)
    (hleft : Tendsto A atBot (𝓝 left)) (hright : Tendsto A atTop (𝓝 right))
    (hends : ∀ t, t < 0 ∨ 1 < t → deriv A t ≤ 0)
    (hramp : ∀ t ∈ Ioo (0 : ℝ) 1, deriv A t ≤ G t + ε) :
    right ≤ left + (∫ t in (0 : ℝ)..1, G t) + ε := by
  obtain ⟨hl,hr⟩ := decreasing_ends hA hends
  have h₀ : A 0 ≤ left := ge_of_tendsto hleft <|
    (eventually_le_atBot (0:ℝ)).mono fun t ht => hl ht (mem_Iic.mpr le_rfl) ht
  have h₁ : right ≤ A 1 := le_of_tendsto hright <|
    (eventually_ge_atTop (1:ℝ)).mono fun t ht => hr (mem_Ici.mpr le_rfl) ht ht
  let f (t : ℝ) := A t - ∫ s in (0 : ℝ)..t, G s
  have hd (t : ℝ) : HasDerivAt f (deriv A t - G t) t :=
    (hA t).hasDerivAt.sub (hG.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hf : Differentiable ℝ f := fun t => (hd t).differentiableAt
  obtain ⟨u,hu,hs⟩ := exists_deriv_eq_slope f zero_lt_one hf.continuous.continuousOn hf.differentiableOn
  rw [(hd u).deriv] at hs
  simp only [f, intervalIntegral.integral_same, sub_zero, div_one] at hs
  linarith [hramp u hu]

end Submission.Obl.Weinstein__forcedCrossingSlabBudget
