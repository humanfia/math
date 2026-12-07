import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.Bernstein

/-! Bernstein estimates from pointwise differential data in independently chosen charts. -/

open Set

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

variable {M : Type*} [TopologicalSpace M] [CompactSpace M]

/-- The diffusion values may be supplied separately at each point, for example
using a basis orthonormal at that point. Only their behavior at maxima is needed. -/
theorem bernstein_extinction_power_of_pointwise_data
    (u v : ℝ → M → ℝ) {a T B C β : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hβ : β ≤ 2)
    (huc : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Ico a T ×ˢ univ))
    (hvc : ContinuousOn (fun p : ℝ × M => v p.1 p.2) (Ico a T ×ˢ univ))
    (hu : ∀ t ∈ Ico a T, ∀ x, 0 ≤ u t x ∧ u t x ≤ B * (T-t)^(β-2))
    (hv : ∀ t ∈ Ico a T, ∀ x, 0 ≤ v t x)
    (hdata : ∀ t ∈ Ioo a T, ∀ x, ∃ du dv Lu Lv : ℝ,
      HasDerivAt (fun s => u s x) du t ∧ HasDerivAt (fun s => v s x) dv t ∧
      du ≤ Lu - v t x + C/(T-t)*u t x ∧ dv ≤ Lv + C/(T-t)*v t x ∧
      ∀ α γ : ℝ,
        (∀ y, α*u t y + γ*v t y ≤ α*u t x + γ*v t x) → α*Lu + γ*Lv ≤ 0) :
    ∀ t ∈ Ico ((a+T)/2) T, ∀ x,
      v t x ≤ (1+C)^2*B*(T-t)^(β-3) := by
  classical
  have hall : ∀ t x, ∃ du dv Lu Lv : ℝ, t ∈ Ioo a T →
      HasDerivAt (fun s => u s x) du t ∧ HasDerivAt (fun s => v s x) dv t ∧
      du ≤ Lu - v t x + C/(T-t)*u t x ∧ dv ≤ Lv + C/(T-t)*v t x ∧
      ∀ α γ : ℝ,
        (∀ y, α*u t y + γ*v t y ≤ α*u t x + γ*v t x) → α*Lu + γ*Lv ≤ 0 := by
    intro t x
    by_cases ht : t ∈ Ioo a T
    · obtain ⟨du,dv,Lu,Lv,hh⟩ := hdata t ht x
      exact ⟨du,dv,Lu,Lv,fun _ => hh⟩
    · exact ⟨0,0,0,0,fun h => (ht h).elim⟩
  choose du dv Lu Lv hh using hall
  apply bernstein_extinction_power u v du dv Lu Lv hB hC hβ huc hvc hu hv
    (fun t ht x => (hh t x ht).1) (fun t ht x => (hh t x ht).2.1)
    (fun t ht x => (hh t x ht).2.2.1) (fun t ht x => (hh t x ht).2.2.2.1)
  intro a' ha' t ht A _ x hmax
  have h := (hh t x ⟨ha'.trans_lt ht.1, ht.2⟩).2.2.2.2 A (t-a')
    (by simpa only [add_comm] using hmax)
  simpa only [add_comm] using h

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
