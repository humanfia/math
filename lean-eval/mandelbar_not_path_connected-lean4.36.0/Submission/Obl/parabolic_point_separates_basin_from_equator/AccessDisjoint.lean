import Submission.Port.RealIrreducible
import Mathlib

open Set Filter Topology Function

namespace Submission.Obl.parabolic_point_separates_basin_from_equator

/-- Opposite translation rays have disjoint sufficiently deep tails. A forward
iterate takes any hypothetical intersection into a fixed compact fundamental
interval of the repelling ray, while remaining arbitrarily close to the limit
along the attracting ray. -/
lemma disjoint_opposite_translation_rays {X : Type*} [TopologicalSpace X] [T2Space X]
    {α β : ℝ → X} {F : X → X} {z : X} {A x : ℝ}
    (hα : Tendsto α atTop (𝓝 z))
    (hαstep : ∀ t : ℝ, A ≤ t → F (α t) = α (t + 1))
    (hβc : ContinuousOn β (Icc (x - 1) x))
    (hβne : ∀ t : ℝ, t ∈ Icc (x - 1) x → β t ≠ z)
    (hβstep : ∀ t : ℝ, t ≤ x → F (β t) = β (t + 1)) :
    ∃ A' : ℝ, A ≤ A' ∧ Disjoint (α '' Ici A') (β '' Iic x) := by
  let B := β '' Icc (x - 1) x
  have hBc : IsCompact B := isCompact_Icc.image_of_continuousOn hβc
  have hzB : z ∉ B := by
    rintro ⟨t, ht, htz⟩
    exact hβne t ht htz
  obtain ⟨A₀, hA₀⟩ := eventually_atTop.mp
    (hα.eventually (hBc.isClosed.isOpen_compl.mem_nhds hzB))
  have hαit : ∀ n : ℕ, ∀ t : ℝ, A ≤ t → F^[n] (α t) = α (t + n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro t ht
      rw [Function.iterate_succ_apply', ih t ht,
        hαstep (t + n) (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])]
      congr 1
      push_cast
      ring
  have hβit : ∀ n : ℕ, ∀ t : ℝ, t + n ≤ x → F^[n] (β t) = β (t + n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro t ht
      have htn : t + (n : ℝ) ≤ x := by
        push_cast at ht
        linarith
      rw [Function.iterate_succ_apply', ih t htn, hβstep _ htn]
      congr 1
      push_cast
      ring
  refine ⟨max A A₀, le_max_left _ _, Set.disjoint_left.mpr ?_⟩
  rintro w ⟨s, hs, rfl⟩ ⟨t, ht, hts⟩
  have hsA : A ≤ s := (le_max_left _ _).trans hs
  have hsA₀ : A₀ ≤ s := (le_max_right _ _).trans hs
  let n : ℕ := ⌊x - t⌋₊
  have hn : (n : ℝ) ≤ x - t := Nat.floor_le (sub_nonneg.mpr ht)
  have hn' : x - t < (n : ℝ) + 1 := Nat.lt_floor_add_one (x - t)
  have htn : t + n ∈ Icc (x - 1) x := ⟨by linarith, by linarith⟩
  have heq : α (s + n) = β (t + n) := by
    rw [← hαit n s hsA, ← hβit n t htn.2, hts]
  apply hA₀ (s + n) (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
  exact ⟨t + n, htn, heq.symm⟩

/-- The same forward argument separates an attracting tail from any fixed
bounded-height strip in the repelling coordinate. -/
lemma disjoint_opposite_translation_strip {X : Type*} [TopologicalSpace X] [T2Space X]
    {α : ℝ → X} {β : ℂ → X} {F : X → X} {z : X} {A x M : ℝ}
    (hα : Tendsto α atTop (𝓝 z))
    (hαstep : ∀ t : ℝ, A ≤ t → F (α t) = α (t + 1))
    (hβc : ContinuousOn β (Complex.reProdIm (Icc (x - 1) x) (Icc (-M) M)))
    (hβne : ∀ ξ ∈ Complex.reProdIm (Icc (x - 1) x) (Icc (-M) M), β ξ ≠ z)
    (hβstep : ∀ ξ : ℂ, ξ.re ≤ x → F (β ξ) = β (ξ + 1)) :
    ∃ A' : ℝ, A ≤ A' ∧
      Disjoint (α '' Ici A') (β '' Complex.reProdIm (Iic x) (Icc (-M) M)) := by
  let B := β '' Complex.reProdIm (Icc (x - 1) x) (Icc (-M) M)
  have hBc : IsCompact B :=
    (isCompact_Icc.reProdIm isCompact_Icc).image_of_continuousOn hβc
  have hzB : z ∉ B := by
    rintro ⟨ξ, hξ, hξz⟩
    exact hβne ξ hξ hξz
  obtain ⟨A₀, hA₀⟩ := eventually_atTop.mp
    (hα.eventually (hBc.isClosed.isOpen_compl.mem_nhds hzB))
  have hαit : ∀ n : ℕ, ∀ t : ℝ, A ≤ t → F^[n] (α t) = α (t + n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro t ht
      rw [Function.iterate_succ_apply', ih t ht,
        hαstep (t + n) (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])]
      congr 1
      push_cast
      ring
  have hβit : ∀ n : ℕ, ∀ ξ : ℂ, ξ.re + n ≤ x → F^[n] (β ξ) = β (ξ + n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro ξ hξ
      have hξn : ξ.re + (n : ℝ) ≤ x := by push_cast at hξ; linarith
      rw [Function.iterate_succ_apply', ih ξ hξn, hβstep _ (by
        simpa only [Complex.add_re, Complex.natCast_re] using hξn)]
      congr 1
      push_cast
      ring
  refine ⟨max A A₀, le_max_left _ _, Set.disjoint_left.mpr ?_⟩
  rintro w ⟨s, hs, rfl⟩ ⟨ξ, hξ, hξs⟩
  have hsA : A ≤ s := (le_max_left _ _).trans hs
  have hsA₀ : A₀ ≤ s := (le_max_right _ _).trans hs
  let n : ℕ := ⌊x - ξ.re⌋₊
  have hn : (n : ℝ) ≤ x - ξ.re := Nat.floor_le (sub_nonneg.mpr hξ.1)
  have hn' : x - ξ.re < (n : ℝ) + 1 := Nat.lt_floor_add_one (x - ξ.re)
  have hξn : ξ + n ∈ Complex.reProdIm (Icc (x - 1) x) (Icc (-M) M) := by
    simp only [Complex.mem_reProdIm, Complex.add_re, Complex.natCast_re,
      Complex.add_im, Complex.natCast_im, add_zero, mem_Icc]
    exact ⟨⟨by linarith, by linarith⟩, hξ.2⟩
  have heq : α (s + n) = β (ξ + n) := by
    rw [← hαit n s hsA, ← hβit n ξ (by linarith), hξs]
  apply hA₀ (s + n) (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
  exact ⟨ξ + n, hξn, heq.symm⟩

end Submission.Obl.parabolic_point_separates_basin_from_equator
