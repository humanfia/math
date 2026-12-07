import Submission.P2M.Context_53c305c0f9644029bd41d8a1febb1d14
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_horizontal_constant_product_connection
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_matching_product_strict_descent
import Submission.Theorems.Thm_Geometry_Equichordal_positive_lower_bound_contraction_obstruction
import Mathlib.Tactic.Linarith
                                                                                                     
                                                                                              
                                                                                     
                              

open Geometry.Equichordal Set Filter Topology Function
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_54198bcb627b4bdb885ddac98737d644.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D) : False := by
  classical
  obtain ⟨J, hJi, hJ, _, X, t, hX⟩ :=
    rawBoundaryTrajectory_horizontal_constant_product_connection cfg D T
  let := t
  obtain ⟨hXne, hXsep, hXcount, c, hX⟩ := hX
  let := hXne
  let := hXsep
  let := hXcount
  let := c
  obtain ⟨hXm, R, hR, _, _, _, hRrange, hmatch, hphase, _, hrest⟩ := hX
  let := hXm
  dsimp only at hrest
  obtain ⟨hs, _, _, _, hn, _, hprod, ⟨δ, hδ, _, hlower⟩, _, S,
    _, _, _, _, hshift, _, _, hinv, _⟩ := hrest
  let W := DirectLimit (BoundaryAnchoredHistory D) T.transition
  let P : X → (Fin 2 → W) := (Homeomorph.finTwoArrow (X := W)).symm ∘ R
  have hP : IsProperMap P := (Homeomorph.finTwoArrow (X := W)).symm.isProperMap.comp hR
  let w : X → ℝ := fun x => ‖T.parameter (R x).1 * T.parameter (R x).2‖
  let q : ℝ := ((1 - 2 * cfg.b) / (1 + 2 * cfg.b)) *
    ((3 - 2 * cfg.b) / (3 + 2 * cfg.b))
  have hq : q < 1 := by
    have hd1 : 0 < 1 + 2 * cfg.b := by linarith [cfg.b_pos]
    have hd3 : 0 < 3 + 2 * cfg.b := by linarith [cfg.b_pos]
    have hfirst : (1 - 2 * cfg.b) / (1 + 2 * cfg.b) < 1 := by
      apply (div_lt_one hd1).2
      linarith [cfg.b_pos]
    have hfirstpos : 0 < (1 - 2 * cfg.b) / (1 + 2 * cfg.b) := by
      apply div_pos _ hd1
      linarith [cfg.b_lt_half]
    have hsecond : (3 - 2 * cfg.b) / (3 + 2 * cfg.b) < 1 := by
      apply (div_lt_one hd3).2
      linarith [cfg.b_pos]
    change _ * _ < 1
    exact (mul_lt_of_lt_one_right hfirstpos hsecond).trans hfirst
  have hδweight : 0 < D.B.μ * δ ^ 2 :=
    mul_pos D.B.μ_mem.1 (sq_pos_of_pos hδ)
  apply positive_lower_bound_contraction_obstruction w (D.B.μ * δ ^ 2) q hδweight hq
  · intro x
    exact (hlower x).2.2.1
  · intro x
    have hnP : ∀ x, ¬ ∀ᶠ y in 𝓝 x,
        T.parameter (P y 0) = T.parameter (P x 0) := fun x => (hn x).1
    have hshiftP : ∀ x, P (S x) 0 = T.shift (P x 0) := fun x => (hshift x).1
    have hinvP : ∀ x, T.parameter (P (S x) 0) * T.parameter (P (S x) 1) =
        T.parameter (P x 0) * T.parameter (P x 1) := by
      intro x
      change T.parameter (R (S x)).1 * T.parameter (R (S x)).2 =
        T.parameter (R x).1 * T.parameter (R x).2
      simpa only [zpow_one] using hinv (1 : ℤ) x
    obtain ⟨a, _, ha, haq, _, p, hp, hpvalue⟩ :=
      rawBoundaryTrajectory_matching_product_strict_descent cfg D T P hP hphase hs hnP
        hprod S hshiftP hinvP J hJi hJ hmatch
        (T.parameter (P x 0) * T.parameter (P x 1))
        (mul_ne_zero (hlower x).1 (hlower x).2.1) (mem_range_self x)
    obtain ⟨y, rfl⟩ := hRrange.symm ▸ hp
    change T.parameter (R y).1 * T.parameter (R y).2 =
      (a : ℂ) * (T.parameter (R x).1 * T.parameter (R x).2) at hpvalue
    refine ⟨y, ?_⟩
    change ‖T.parameter (R y).1 * T.parameter (R y).2‖ ≤ q * w x
    rw [hpvalue, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le]
    exact mul_le_mul_of_nonneg_right haq (norm_nonneg _)

