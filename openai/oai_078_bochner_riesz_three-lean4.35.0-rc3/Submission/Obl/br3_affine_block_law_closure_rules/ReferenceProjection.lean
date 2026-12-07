import Submission.Obl.br3_affine_block_law_closure_rules.ChainTest

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset Submission.Lib.BR3RateModel

/-- A finite projection graph with named point and slope comparison laws.
These need not be its actual marginals. -/
structure ReferenceData (ρ κ d s : ℝ) where
  np : ℕ
  nl : ℕ
  π : Fin np → Fin nl → ℝ
  nonneg : ∀ P θ, 0 ≤ π P θ
  total : ∑ P, ∑ θ, π P θ = 1
  μ : Fin np → ℝ
  ν : Fin nl → ℝ
  μ_nonneg : ∀ P, 0 ≤ μ P
  ν_nonneg : ∀ θ, 0 ≤ ν θ
  μ_total : ∑ P, μ P = 1
  ν_total : ∑ θ, ν θ = 1
  K : ℝ
  K_pos : 0 < K
  K_le : K ≤ ρ ^ (-κ)
  pair : ∀ P θ, π P θ ≤ K * μ P * ν θ
  x : Fin np → ℝ
  y : Fin np → ℝ
  xy_le : ∀ P, |x P| ≤ 1 ∧ |y P| ≤ 1
  a : Fin nl → ℝ
  a_le : ∀ θ, |a θ| ≤ 1
  point_frostman : ∀ z₀ z₁ r : ℝ, ρ ≤ r → r ≤ 1 →
    ∑ P ∈ univ.filter (fun P => |x P - z₀| ≤ r ∧ |y P - z₁| ≤ r), μ P ≤ ρ ^ (-κ) * r ^ d
  label_frostman : ∀ z r : ℝ, ρ ≤ r → r ≤ 1 →
    ∑ θ ∈ univ.filter (fun θ => |a θ - z| ≤ r), ν θ ≤ ρ ^ (-κ) * r ^ s

/-- Projection data together with an upper bound on the actual image covers. -/
structure ReferenceTest (ρ κ d s t : ℝ) extends ReferenceData ρ κ d s where
  M : ℕ
  M_le : (M : ℝ) ≤ ρ ^ (-t - κ)
  cover : ∀ θ, ∃ S : Finset ℝ, S.card ≤ M ∧
    ∀ P, 0 < π P θ → ∃ c ∈ S, |y P - a θ * x P - c| ≤ ρ

namespace ReferenceTest

theorem incidence_mass {ρ κ d s t : ℝ} (T : ReferenceTest ρ κ d s t) :
    1 / T.K ≤ ∑ P, ∑ θ, if 0 < T.π P θ then T.μ P * T.ν θ else 0 := by
  classical
  apply (div_le_iff₀ T.K_pos).mpr
  have hpt (P : Fin T.np) (θ : Fin T.nl) :
      T.π P θ ≤ T.K * (if 0 < T.π P θ then T.μ P * T.ν θ else 0) := by
    by_cases h : 0 < T.π P θ
    · simpa only [ite_eq_left h, mul_assoc] using T.pair P θ
    · have hz : T.π P θ = 0 := le_antisymm (not_lt.mp h) (T.nonneg P θ)
      simp [hz]
  have h := sum_le_sum (s := univ) (fun P _ =>
    sum_le_sum (s := univ) (fun θ _ => hpt P θ))
  rw [T.total] at h
  simp only [← mul_sum] at h
  simpa only [mul_comm T.K] using h

theorem cell_lower (H : ProjectionHypothesis) {d s α : ℝ}
    (hd : 0 < d) (hd2 : d ≤ 2) (hs : 0 < s) (hs1 : s ≤ 1) (hα : 0 < α) :
    ∃ η ρ₁ : ℝ, 0 < η ∧ 0 < ρ₁ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ₁ →
      ∀ κ t : ℝ, κ ≤ η → ∀ T : ReferenceTest ρ κ d s t,
        ρ ^ (-(min 1 (min d ((d + s) / 2))) + α) ≤ (T.M : ℝ) := by
  obtain ⟨η, ρ₁, hη, hρ₁, HP⟩ := projection_finite_types.{0, 0} H hd hd2 hs hs1 hα
  refine ⟨η, min ρ₁ 1, hη, lt_min hρ₁ one_pos, ?_⟩
  intro ρ hρ hρ₁' κ t hκη T
  have hρ1 := hρ₁'.trans_le (min_le_right _ _)
  have hmono := rpow_neg_le_rpow_neg hρ hρ1 hκη
  refine HP ρ hρ (hρ₁'.trans_le (min_le_left _ _)) (Fin T.np) (Fin T.nl)
    T.μ T.x T.y T.ν T.a (fun P θ => 0 < T.π P θ) T.M
    T.μ_nonneg T.μ_total T.xy_le T.ν_nonneg T.ν_total T.a_le
    (fun z₀ z₁ r hr hr1 => (T.point_frostman z₀ z₁ r hr hr1).trans
      (mul_le_mul_of_nonneg_right hmono (Real.rpow_nonneg (hρ.le.trans hr) _)))
    (fun z r hr hr1 => (T.label_frostman z r hr hr1).trans
      (mul_le_mul_of_nonneg_right hmono (Real.rpow_nonneg (hρ.le.trans hr) _))) ?_ T.cover
  apply le_trans ?_ T.incidence_mass
  have hK := T.K_le.trans hmono
  calc
    ρ ^ η = (ρ ^ (-η))⁻¹ := by rw [← Real.rpow_neg hρ.le]; simp
    _ ≤ T.K⁻¹ := inv_anti₀ T.K_pos hK
    _ = 1 / T.K := (one_div T.K).symm

theorem rate_ge (H : ProjectionHypothesis) {d s t : ℝ}
    (hd : 0 < d) (hd2 : d ≤ 2) (hs : 0 < s) (hs1 : s ≤ 1)
    (hfam : ∀ κ : ℝ, 0 < κ → ∀ ρ₁ : ℝ, 0 < ρ₁ →
      ∃ ρ : ℝ, 0 < ρ ∧ ρ < ρ₁ ∧ Nonempty (ReferenceTest ρ κ d s t)) :
    min 1 (min d ((d + s) / 2)) ≤ t := by
  by_contra! hbad
  let α := (min 1 (min d ((d + s) / 2)) - t) / 2
  have hα : 0 < α := by dsimp [α]; linarith
  obtain ⟨η, ρ₁, hη, hρ₁, HP⟩ := cell_lower H hd hd2 hs hs1 hα
  obtain ⟨ρ, hρ, hρlt, ⟨T⟩⟩ := hfam (min η (α / 2))
    (lt_min hη (half_pos hα)) (min ρ₁ 1) (lt_min hρ₁ one_pos)
  have hlo := HP ρ hρ (hρlt.trans_le (min_le_left _ _)) _ t (min_le_left _ _) T
  have hexp := exponent_of_cell_bounds hρ (hρlt.trans_le (min_le_right _ _)) hlo T.M_le
  have hsmall : min η (α / 2) ≤ α / 2 := min_le_right _ _
  dsimp [α] at hsmall hexp
  linarith

end ReferenceTest

end Submission.Obl.br3_affine_block_law_closure_rules
