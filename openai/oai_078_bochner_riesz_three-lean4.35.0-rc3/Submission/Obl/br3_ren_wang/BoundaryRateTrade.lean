import Mathlib

/-!
The scalar boundary trade behind three possible profile improvements.
The root point exponent, terminal point exponent and original pencil
exponent enter explicitly. Geometric realization of the boundary
exponents remains a separate step.
-/

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.BoundaryRateTrade

/-- The accepted raw classical/endpoint/soft lower envelope. -/
noncomputable def rate (α γ D : ℝ) : ℝ :=
  min D (min 1 (D / 2 + α / 2 - γ))

theorem rate_cases (α γ D : ℝ) :
    rate α γ D = D ∨ rate α γ D = 1 ∨ rate α γ D = D / 2 + α / 2 - γ := by
  by_cases hD : D ≤ min 1 (D / 2 + α / 2 - γ)
  · exact Or.inl (min_eq_left hD)
  · rw [rate, min_eq_right (le_of_not_ge hD)]
    rcases le_total 1 (D / 2 + α / 2 - γ) with hh | hh
    · exact Or.inr (Or.inl (min_eq_left hh))
    · exact Or.inr (Or.inr (min_eq_right hh))

/-- Unless all three boundary dimensions coincide with the baseline,
at least one of the head, tail or tube coefficients is profitable.
The margin is quantitative and includes the endpoint saturations. -/
theorem boundary_trade {s d γ α D₀ D₁ : ℝ}
    (hγ : 0 < γ) (hsd : s ≤ d) (hds : d + s ≤ 2)
    (hsα : s ≤ α) (hα1 : α ≤ 1) (hD₀ : d ≤ D₀) (hD₁ : D₁ ≤ d) :
    let t := (d + s) / 2 - γ
    min (γ / 8) ((α - s + D₀ - D₁) / 16) ≤
      max (rate α γ D₀ - D₀ + d - t)
        (max (rate α γ D₁ - t)
          ((rate α γ D₀ + rate α γ D₁ - D₁ - α) / 2 + γ)) := by
  dsimp only
  let e := min (γ / 8) ((α - s + D₀ - D₁) / 16)
  have heγ : e ≤ γ / 8 := min_le_left _ _
  have hesum : e ≤ (α - s + D₀ - D₁) / 16 := min_le_right _ _
  have hsum : 0 ≤ α - s + D₀ - D₁ := by linarith only [hsα, hD₀, hD₁]
  by_contra hn
  have hh : max (rate α γ D₀ - D₀ + d - ((d + s) / 2 - γ))
      (max (rate α γ D₁ - ((d + s) / 2 - γ))
        ((rate α γ D₀ + rate α γ D₁ - D₁ - α) / 2 + γ)) < e := lt_of_not_ge hn
  have hhead := (le_max_left _ _).trans_lt hh
  have htail := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hh
  have htube := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hh
  rcases rate_cases α γ D₀ with hR₀ | hR₀ | hR₀ <;>
    rcases rate_cases α γ D₁ with hR₁ | hR₁ | hR₁
  all_goals
    rw [hR₀] at hhead htube
    rw [hR₁] at htail htube
    linarith only [hhead, htail, htube, heγ, hesum, hsd, hds, hα1, hsum, hγ]

/-- A strict discrepancy of either boundary pair gives a strictly
positive scalar improvement in one of the three strategies. -/
theorem exists_positive_boundary_trade {s d γ α D₀ D₁ : ℝ}
    (hγ : 0 < γ) (hsd : s ≤ d) (hds : d + s ≤ 2)
    (hsα : s ≤ α) (hα1 : α ≤ 1) (hD₀ : d ≤ D₀) (hD₁ : D₁ ≤ d)
    (hstrict : s < α ∨ D₁ < D₀) :
    let t := (d + s) / 2 - γ
    ∃ e : ℝ, 0 < e ∧
      (e ≤ rate α γ D₀ - D₀ + d - t ∨ e ≤ rate α γ D₁ - t ∨
        e ≤ (rate α γ D₀ + rate α γ D₁ - D₁ - α) / 2 + γ) := by
  dsimp only
  have hsum : 0 < α - s + D₀ - D₁ := by
    rcases hstrict with hh | hh <;> linarith only [hh, hsα, hD₀, hD₁]
  refine ⟨min (γ / 8) ((α - s + D₀ - D₁) / 16), by positivity, ?_⟩
  have hh := boundary_trade hγ hsd hds hsα hα1 hD₀ hD₁
  simpa only [le_max_iff, or_assoc] using hh

end Submission.Obl.br3_ren_wang.BoundaryRateTrade
