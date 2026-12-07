import Submission.FiveRootExceptional

namespace Submission.FiveRootReality

open NumberField
open scoped ZMod

theorem real_sum_three_roots
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 5)]
    [IsCyclotomicExtension {5 * m} ℚ K]
    (hpm : Nat.Coprime 5 m)
    {u v w : K} (hu : IsOfFinOrder u) (hv : IsOfFinOrder v)
    (hw : IsOfFinOrder w)
    (hreal : u + v + w ∈ NumberField.maximalRealSubfield K)
    (hhouse : house (u + v + w) < (76 : ℝ) / 33) :
    u + v + w ∈ Cassels.lowerCyclotomicField (K := K) 5 m ∨
      Cassels.IsSumOfTwoRootsOfUnity (u + v + w) ∨
      u = 1 ∨ u = -1 ∨ v = 1 ∨ v = -1 ∨ w = 1 ∨ w = -1 := by
  obtain ⟨r₁, d₁, hd₁, hd₁lower, huform⟩ :=
    SquarefreeRoots.root_eq_weight_mul_lower_root 5 m hpm hu
  obtain ⟨r₂, d₂, hd₂, hd₂lower, hvform⟩ :=
    SquarefreeRoots.root_eq_weight_mul_lower_root 5 m hpm hv
  obtain ⟨r₃, d₃, hd₃, hd₃lower, hwform⟩ :=
    SquarefreeRoots.root_eq_weight_mul_lower_root 5 m hpm hw
  rcases missing_or_full_phase_cases r₁ r₂ r₃ with
      hmissing | hfirst | hsecond | hthird
  · exact SevenRootReality.real_sum_three_roots_of_explicit_phases
      5 m (by norm_num) hpm r₁ r₂ r₃ d₁ d₂ d₃
      hd₁ hd₂ hd₃ hd₁lower hd₂lower hd₃lower hmissing
      (phase_triple_cases r₁ r₂ r₃)
      hu hv hw huform hvform hwform hreal
  · obtain ⟨hr₁, hr₂, hr₃, hr₂r₃, hr₂nr₃⟩ := hfirst
    subst r₁
    exact (no_full_phase_real_sum_three_roots_zero_first
      m hpm r₂ r₃ hr₂ hr₃ hr₂r₃ hr₂nr₃
      d₁ d₂ d₃ hd₁ hd₂ hd₁lower hd₂lower hd₃lower
      hu hv hw huform hvform hwform hreal hhouse).elim
  · obtain ⟨hr₂, hr₁, hr₃, hr₁r₃, hr₁nr₃⟩ := hsecond
    subst r₂
    have hreal' :
        v + u + w ∈ NumberField.maximalRealSubfield K := by
      rw [show v + u + w = u + v + w by ring]
      exact hreal
    have hhouse' : house (v + u + w) < (76 : ℝ) / 33 := by
      rw [show v + u + w = u + v + w by ring]
      exact hhouse
    exact (no_full_phase_real_sum_three_roots_zero_first
      m hpm r₁ r₃ hr₁ hr₃ hr₁r₃ hr₁nr₃
      d₂ d₁ d₃ hd₂ hd₁ hd₂lower hd₁lower hd₃lower
      hv hu hw hvform huform hwform hreal' hhouse').elim
  · obtain ⟨hr₃, hr₁, hr₂, hr₁r₂, hr₁nr₂⟩ := hthird
    subst r₃
    have hreal' :
        w + u + v ∈ NumberField.maximalRealSubfield K := by
      rw [show w + u + v = u + v + w by ring]
      exact hreal
    have hhouse' : house (w + u + v) < (76 : ℝ) / 33 := by
      rw [show w + u + v = u + v + w by ring]
      exact hhouse
    exact (no_full_phase_real_sum_three_roots_zero_first
      m hpm r₁ r₂ hr₁ hr₂ hr₁r₂ hr₁nr₂
      d₃ d₁ d₂ hd₃ hd₁ hd₃lower hd₁lower hd₂lower
      hw hu hv hwform huform hvform hreal' hhouse').elim

end Submission.FiveRootReality
