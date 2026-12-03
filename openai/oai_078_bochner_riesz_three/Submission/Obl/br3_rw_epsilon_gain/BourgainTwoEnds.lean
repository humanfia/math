-- Adapted from this tree, o005, branch x0114, commit 32fccdccc43250452e958faf49984435e4ec4412, Submission/Obl/br3_ren_wang/BourgainTwoEnds.lean.
-- Original source attributions are retained below.
import Submission.Obl.br3_rw_epsilon_gain.BourgainGraph

namespace Submission.Obl.br3_rw_epsilon_gain.TorusGrid

open Submission.Lib.BR3Incidence
open scoped BigOperators Classical

/-- The tagged projection gain needs only two-ends nonconcentration in each
line's set of columns. No independent nonconcentration of all columns is
assumed. All dimensions in the open interval `(0,2)` are allowed. -/
theorem uniform_two_ends_tagged_graph_gain_interval {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ e η D : ℝ, 0 < e ∧ 0 < η ∧ 0 < D ∧ D ≤ 1 ∧
      ∀ t k ρ : ℝ, κ ≤ t → t ≤ 2 - κ → κ ≤ k → 0 < ρ → ρ < D →
      ∀ {ι : Type*} (J : Finset ι) (z : ι → Plane),
      (∀ x ∈ J.image z, ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) →
      (∀ x ∈ J.image z, ∀ y ∈ J.image z, x ≠ y → ρ ≤ dist x y) →
      ρ ^ (η - t) ≤ ((J.image z).card : ℝ) →
      ((J.image z).card : ℝ) ≤ ρ ^ (-t - η) →
      Nonconcentrated ρ k (ρ ^ (-η)) (J.image z) →
      (∀ x, ((J.filter (fun j => z j = x)).card : ℝ) ≤ ρ ^ (-η)) →
      ∀ S : Finset ℝ, S.Nonempty →
      (∀ a ∈ S, a ∈ Set.Icc (0 : ℝ) 1) →
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ρ ≤ |a - b|) →
      ∀ R : ℝ → ι → Prop,
      (∀ j ∈ J, Nonconcentrated ρ k (ρ ^ (-η)) (S.filter (fun a => R a j))) →
      ρ ^ η * (S.card : ℝ) * J.card ≤
        ((((S ×ˢ J).filter (fun p : ℝ × ι => R p.1 p.2))).card : ℝ) →
      ∀ code : ℝ → ι → ℝ,
      (∀ a ∈ S, ∀ j ∈ J, R a j →
        |(z j 1 - a * z j 0) - code a j| ≤ 2 * ρ) →
      ∃ a ∈ S, ρ ^ (-t / 2 - e) ≤
        (((J.filter (R a)).image (fun j => ⌊code a j / ρ⌋)).card : ℝ) := by
  obtain ⟨e, η, D, he, hη, hD, hD1, hgraph⟩ := uniform_tagged_graph_gain_interval hκ hκ1
  let η₀ := η / 4
  have hη₀ : 0 < η₀ := by dsimp [η₀]; positivity
  have hη₀η : η₀ ≤ η := by dsimp [η₀]; linarith
  obtain ⟨D₁, hD₁, hD₁1, h4⟩ :=
    Submission.Obl.br3_bourgain_subset_projection.Counting.exists_power_bound 4 hη₀
  refine ⟨e, η₀, min D D₁, he, hη₀, lt_min hD hD₁,
    (min_le_left _ _).trans hD1, ?_⟩
  intro t k ρ ht ht' hk hρ hρD ι J z hbox hsep hlo hhi hnc hfib S hS hSbox hSsep
    R htwo hdense code hclose
  have hρ1 : ρ ≤ 1 := hρD.le.trans ((min_le_left _ _).trans hD1)
  have h4ρ : (4 : ℝ) ≤ ρ ^ (-η₀) := h4 ρ hρ (hρD.le.trans (min_le_right _ _))
  have hA : 1 ≤ ρ ^ (-η₀) := (by norm_num : (1 : ℝ) ≤ 4).trans h4ρ
  have hP : (J.image z).Nonempty := Finset.card_pos.mp (by
    exact_mod_cast (Real.rpow_pos_of_pos hρ (η₀ - t)).trans_le hlo)
  have hJ : J.Nonempty := Finset.image_nonempty.mp hP
  let H := Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData.heavyCols
    S J R (ρ ^ η₀)
  have hHS : H ⊆ S := Finset.filter_subset _ _
  have hHpop := Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData.card_heavy_ge
    S J R hJ hdense
  change ρ ^ η₀ / 2 * (S.card : ℝ) ≤ (H.card : ℝ) at hHpop
  have hH : H.Nonempty := Finset.card_pos.mp (by
    exact_mod_cast (mul_pos (div_pos (Real.rpow_pos_of_pos hρ _) (by norm_num))
      (by exact_mod_cast hS.card_pos)).trans_le hHpop)
  have hclass : ∀ j ∈ J, ∀ x r : ℝ, ρ ≤ r →
      ((S.filter (fun a => R a j ∧ |a - x| ≤ r)).card : ℝ) ≤
        ρ ^ (-η₀) * r ^ k * S.card := by
    intro j hj x r hρr
    have hh := (htwo j hj).count_le hA (hκ.le.trans hk) x r hρr
    simp only [Finset.filter_filter, Real.dist_eq] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (by exact_mod_cast Finset.card_filter_le S (fun a => R a j))
      (mul_nonneg (Real.rpow_nonneg hρ.le _) (Real.rpow_nonneg (hρ.le.trans hρr) _)))
  have hcoef : 4 / (ρ ^ η₀) ^ 2 * ρ ^ (-η₀) ≤ ρ ^ (-η) := by
    have hid : 4 / (ρ ^ η₀) ^ 2 * ρ ^ (-η₀) = 4 * ρ ^ (-3 * η₀) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.le, div_eq_mul_inv,
        ← Real.rpow_neg hρ.le, mul_assoc, ← Real.rpow_add hρ]
      congr 2
      ring
    rw [hid]
    exact Submission.Obl.br3_heavy_transverse_projection_grid.constant_mul_rpow_le
      hρ hρ1 h4ρ (by dsimp [η₀]; linarith)
  have hHnc : Nonconcentrated ρ k (ρ ^ (-η)) H := by
    intro x r hρr hr1
    have hh := Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData.heavy_frostman
      S J R (Real.rpow_pos_of_pos hρ _) hJ (Real.rpow_nonneg hρ.le _)
      (Nat.cast_nonneg S.card) le_rfl hdense hclass x r hρr (hρ.le.trans hρr)
    simp only [Real.dist_eq]
    exact hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg (hρ.le.trans hρr) _))
      (Nat.cast_nonneg _))
  have hhalf : ρ ^ η ≤ ρ ^ η₀ / 2 := by
    have hh := Submission.Obl.br3_heavy_transverse_projection_grid.constant_mul_rpow_le
      hρ hρ1 ((by norm_num : (2 : ℝ) ≤ 4).trans h4ρ)
      (show η₀ + η₀ ≤ η by dsimp [η₀]; linarith)
    linarith
  have hHdens : ρ ^ η * (H.card : ℝ) * J.card ≤
      ((((H ×ˢ J).filter (fun p : ℝ × ι => R p.1 p.2))).card : ℝ) :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hhalf (Nat.cast_nonneg _)) (Nat.cast_nonneg _)).trans
        (Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData.heavy_density
          S J R (Real.rpow_pos_of_pos hρ _))
  obtain ⟨a, ha, hlarge⟩ := hgraph t k ρ ht ht' hk hρ
    (hρD.trans_le (min_le_left _ _)) J z hbox hsep
    ((Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)).trans hlo)
    (hhi.trans (Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)))
    (hnc.mono_constant hρ (Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)))
    (fun x => (hfib x).trans (Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)))
    H hH (fun a ha => hSbox a (hHS ha))
    (fun a ha b hb hab => hSsep a (hHS ha) b (hHS hb) hab) hHnc R hHdens code
    (fun a ha j hj hjR => hclose a (hHS ha) j hj hjR)
  exact ⟨a, hHS ha, hlarge⟩

end Submission.Obl.br3_rw_epsilon_gain.TorusGrid
