import Submission.Obl.qsec_upper_polygon_isotopy.Polygon
import Submission.Obl.qsec_upper_polygon_isotopy.Average
import Submission.Obl.qsec_upper_polygon_isotopy.Isotopy
set_option linter.unusedVariables false

/-!
# `Submission.qsec_upper_polygon_isotopy`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.qsec_upper_polygon_isotopy`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/qsec_upper_polygon_isotopy/`
belong to this obligation.
-/

open LeanEval.KnotTheory.Quadrisecant
open Submission.Seed.Quadrisecant
open Submission.Obl.qsec_upper_polygon_isotopy

theorem Submission.qsec_upper_polygon_isotopy : ∀ (r : ℝ → LeanEval.KnotTheory.Quadrisecant.Space), LeanEval.KnotTheory.Quadrisecant.IsSmoothKnot r → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ a b : ℝ, b - a = 2 * Real.pi - 2 * δ → ∀ ε : ℝ, 0 < ε → ε < δ → ∀ f : ℝ → LeanEval.KnotTheory.Quadrisecant.Space, (∀ t : ℝ, f t = (fun q w : ℝ => if q ≤ δ then r a + (q / δ) • (r (a + δ) - r a) else if q ≤ w - δ then r (a + q) else if q ≤ w then r (b - δ) + ((q - (w - δ)) / δ) • (r b - r (b - δ)) else r b + ((q - w) / (LeanEval.KnotTheory.Quadrisecant.period - w)) • (r a - r b)) (t - (⌊t / LeanEval.KnotTheory.Quadrisecant.period⌋ : ℝ) * LeanEval.KnotTheory.Quadrisecant.period) (b - a)) → ∃ H : ℝ → ℝ → LeanEval.KnotTheory.Quadrisecant.Space, Continuous (fun p : ℝ × ℝ => H p.1 p.2) ∧ (∀ s : ℝ, Differentiable ℝ (fun t : ℝ => H t s)) ∧ Continuous (fun p : ℝ × ℝ => deriv (fun t : ℝ => H t p.2) p.1) ∧ (∀ s ∈ Set.Icc (0 : ℝ) 1, Function.Periodic (fun t : ℝ => H t s) LeanEval.KnotTheory.Quadrisecant.period ∧ Set.InjOn (fun t : ℝ => H t s) (Set.Ico (0 : ℝ) LeanEval.KnotTheory.Quadrisecant.period) ∧ ∀ t : ℝ, deriv (fun t : ℝ => H t s) t ≠ 0) ∧ (∀ t : ℝ, H t 0 = r t) ∧ (∀ t : ℝ, H t 1 = ((2 * ε)⁻¹ : ℝ) • (∫ u in t - ε..t + ε, f u)) := by
  intro r hr
  obtain ⟨M, hM, hMl⟩ := exists_deriv_lipschitz hr
  obtain ⟨η, hη, hstab⟩ := exists_shift_stability hr
  refine ⟨min (period / 4) (η / (4 * M)), lt_min (div_pos period_pos (by norm_num)) (by positivity), ?_⟩
  intro δ hδ hδsmall a b hab ε hε hεδ f hf
  have hδT : δ < period / 4 := hδsmall.trans_le (min_le_left _ _)
  have hδη : 4 * M * δ < η := by
    have h := (lt_div_iff₀ (show 0 < 4 * M by positivity)).mp
      (hδsmall.trans_le (min_le_right _ _))
    nlinarith
  have hw : b - a = period - 2 * δ := hab
  let R : ℝ → Space := fun t => r (a + t)
  have hRd : Differentiable ℝ R :=
    (Knot.differentiable hr).comp ((differentiable_const a).add differentiable_id)
  have hRl : ∀ x y : ℝ, ‖deriv R y - deriv R x‖ ≤ M * |y - x| := by
    intro x y
    dsimp [R]
    rw [deriv_shift, deriv_shift]
    simpa only [add_sub_add_left_eq_sub] using hMl (a + x) (a + y)
  have hfpoly : f = fun t => polygon R δ (b - a) (residue t) := by
    funext t
    rw [hf t]
    exact (polygon_shift_formula hr.periodic δ a b (residue t)).symm
  have hpoly := polygon_periodic_error hRd (shift_periodic hr.periodic a)
    hM.le hδ hw hδT hRl
  change Function.Periodic (fun t => polygon R δ (b - a) (residue t)) period ∧
    Continuous (fun t => polygon R δ (b - a) (residue t)) ∧
    (∀ x y : ℝ, ‖(polygon R δ (b - a) (residue y) - R y) -
      (polygon R δ (b - a) (residue x) - R x)‖ ≤ 2 * M * δ * |y - x|) at hpoly
  rw [← hfpoly] at hpoly
  obtain ⟨hfp, hfc, hfe⟩ := hpoly
  have hclose : ∀ t : ℝ, ‖deriv (average f ε) t - deriv r (a + t)‖ ≤ η := by
    intro t
    have hb := average_deriv_error hfc hRd hM.le hε hRl (by simpa only [hfpoly] using hfe) t
    dsimp [R] at hb
    rw [deriv_shift] at hb
    have hprod : 2 * M * ε ≤ 2 * M * δ :=
      mul_le_mul_of_nonneg_left hεδ.le (by positivity)
    linarith
  exact isotopy_of_shift_close hr (average_contDiff hfc ε) (average_periodic hfp ε)
    a η hη.le (hstab a) hclose
