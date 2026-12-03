import Mathlib

/-!
# The projection hypothesis in sequence form

Adapted from: here:o103
Written by session x0379 (Mathlib only).  `ProjHyp` is the PROJ hypothesis of
o103, verbatim.  `rate_of_projConfigs`: if finite configurations exist at
arbitrarily fine precision with arbitrarily small loss, whose point weights have
Frostman dimension `d`, whose slope weights have dimension `s`, whose incidences
have mass at least `ρ^κ`, and whose projections over every slope occupy at most
`ρ^(-(e+κ))` intervals of length `ρ`, then `min(1, d, (d+s)/2) ≤ e`.
`transfer_of_chain` turns such a chain inequality into the transfer rule
`x > 0 → min 1 (x+s) ≤ y` of the paper's Proposition 7.1.
-/

namespace Submission.Lib.BR3FiniteCore

/-- The projection hypothesis of o103, verbatim. -/
def ProjHyp : Prop :=
  ∀ d s α:ℝ,0 < d → d ≤ 2 → 0 < s → s ≤ 1 → 0 < α → ∃ η ρ₁:ℝ,0 < η ∧ 0 < ρ₁ ∧ ∀ ρ:ℝ,0 < ρ → ρ < ρ₁ → ∀ (X:Finset (EuclideanSpace ℝ (Fin 2))) (μ:EuclideanSpace ℝ (Fin 2) → ℝ) (B:Finset ℕ) (ν a:ℕ → ℝ) (G:Finset (EuclideanSpace ℝ (Fin 2) × ℕ)) (M:ℕ),(∀ x ∈ X,0 ≤ μ x ∧ |x 0| ≤ 1 ∧ |x 1| ≤ 1) → ∑ x ∈ X,μ x = 1 → (∀ b ∈ B,0 ≤ ν b ∧ |a b| ≤ 1) → ∑ b ∈ B,ν b = 1 → (∀ (z:EuclideanSpace ℝ (Fin 2)) (r:ℝ),ρ ≤ r → r ≤ 1 → ∑ x ∈ X.filter (fun x => dist x z ≤ r),μ x ≤ ρ^(-η)*r^d) → (∀ t r:ℝ,ρ ≤ r → r ≤ 1 → ∑ b ∈ B.filter (fun b => |a b - t| ≤ r),ν b ≤ ρ^(-η)*r^s) → ρ^η ≤ ∑ p ∈ G.filter (fun p => p.1 ∈ X ∧ p.2 ∈ B),μ p.1*ν p.2 → (∀ b ∈ B,∃ S:Finset ℝ,S.card ≤ M ∧ ∀ x ∈ X,(x,b) ∈ G → ∃ c ∈ S,|x 1 - a b*x 0 - c| ≤ ρ) → ρ^(-(min 1 (min d ((d+s) / 2)))+α) ≤ (M:ℝ)

/-- One finite projection configuration at precision `ρ` with loss `κ`, point
dimension `d`, slope dimension `s` and projection exponent `e`. -/
structure ProjConfig (ρ κ d s e : ℝ) where
  X : Finset (EuclideanSpace ℝ (Fin 2))
  μ : EuclideanSpace ℝ (Fin 2) → ℝ
  B : Finset ℕ
  ν : ℕ → ℝ
  a : ℕ → ℝ
  G : Finset (EuclideanSpace ℝ (Fin 2) × ℕ)
  M : ℕ
  points : ∀ x ∈ X, 0 ≤ μ x ∧ |x 0| ≤ 1 ∧ |x 1| ≤ 1
  points_sum : ∑ x ∈ X, μ x = 1
  slopes : ∀ b ∈ B, 0 ≤ ν b ∧ |a b| ≤ 1
  slopes_sum : ∑ b ∈ B, ν b = 1
  frostman_points : ∀ (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ), ρ ≤ r → r ≤ 1 →
    ∑ x ∈ X.filter (fun x => dist x z ≤ r), μ x ≤ ρ ^ (-κ) * r ^ d
  frostman_slopes : ∀ t r : ℝ, ρ ≤ r → r ≤ 1 →
    ∑ b ∈ B.filter (fun b => |a b - t| ≤ r), ν b ≤ ρ ^ (-κ) * r ^ s
  incidence : ρ ^ κ ≤ ∑ p ∈ G.filter (fun p => p.1 ∈ X ∧ p.2 ∈ B), μ p.1 * ν p.2
  cover : ∀ b ∈ B, ∃ S : Finset ℝ, S.card ≤ M ∧
    ∀ x ∈ X, (x, b) ∈ G → ∃ c ∈ S, |x 1 - a b * x 0 - c| ≤ ρ
  count : (M : ℝ) ≤ ρ ^ (-(e + κ))

/-- PROJ along arbitrarily fine configurations with arbitrarily small loss. -/
theorem rate_of_projConfigs (hP : ProjHyp) {d s e : ℝ} (hd : 0 < d) (hd2 : d ≤ 2)
    (hs : 0 < s) (hs1 : s ≤ 1)
    (hcfg : ∀ ε : ℝ, 0 < ε → ∃ ρ κ : ℝ, 0 < ρ ∧ ρ < ε ∧ 0 ≤ κ ∧ κ ≤ ε ∧
      Nonempty (ProjConfig ρ κ d s e)) :
    min 1 (min d ((d + s) / 2)) ≤ e := by
  refine le_of_forall_pos_le_add fun α hα => ?_
  obtain ⟨η, ρ₁, hη, hρ₁, H⟩ := hP d s (α / 2) hd hd2 hs hs1 (half_pos hα)
  obtain ⟨ρ, κ, hρ, hρε, hκ, hκε, ⟨C⟩⟩ :=
    hcfg (min (min η ρ₁) (min (α / 2) (1 / 2))) (lt_min (lt_min hη hρ₁) (lt_min (half_pos hα)
      (by norm_num)))
  have hρη : κ ≤ η := hκε.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hρρ₁ : ρ < ρ₁ := hρε.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hκα : κ ≤ α / 2 := hκε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ1 : ρ < 1 := hρε.trans_le ((min_le_right _ _).trans (min_le_right _ _) |>.trans
    (by norm_num))
  have hpow : ρ ^ (-κ) ≤ ρ ^ (-η) :=
    Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith)
  have hpow' : ρ ^ η ≤ ρ ^ κ := Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le hρη
  have hM := H ρ hρ hρρ₁ C.X C.μ C.B C.ν C.a C.G C.M C.points C.points_sum C.slopes
    C.slopes_sum
    (fun z r h1 h2 => (C.frostman_points z r h1 h2).trans
      (mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (hρ.le.trans h1) _)))
    (fun t r h1 h2 => (C.frostman_slopes t r h1 h2).trans
      (mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (hρ.le.trans h1) _)))
    (hpow'.trans C.incidence) C.cover
  have hle : ρ ^ (-(min 1 (min d ((d + s) / 2))) + α / 2) ≤ ρ ^ (-(e + κ)) := hM.trans C.count
  rw [Real.rpow_le_rpow_left_iff_of_base_lt_one hρ hρ1] at hle
  linarith

/-- A chain inequality gives the transfer rule of the paper's Proposition 7.1. -/
theorem transfer_of_chain {x y s : ℝ}
    (h : min 1 (min (x + y) ((x + y + s) / 2)) ≤ y) : 0 < x → min 1 (x + s) ≤ y := by
  intro hx
  by_cases hy : 1 ≤ y
  · exact (min_le_left _ _).trans hy
  push Not at hy
  rcases min_le_iff.mp h with h1 | h1
  · linarith
  rcases min_le_iff.mp h1 with h2 | h2
  · linarith
  · exact (min_le_right _ _).trans (by linarith)

end Submission.Lib.BR3FiniteCore
