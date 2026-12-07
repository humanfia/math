import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.CoreGraphGeometry
import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.SpatialBandMass

/-!
# The actual regular sheet signal supplies the slab bound

The second polynomial is evaluated at the exact native sheet. Its hidden derivative
needs no quantitative ceiling: compactness supplies a finite one, which multiplies
the zero width of the exact native equation. The only surviving bound is the native
hidden-derivative ceiling divided by its floor times the true selected partial.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set MvPolynomial Metric
open Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling
open Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
open Submission.Obl.k4_paired_sheet_discrepancy_matching.Pairing
open Submission.Obl.k4_physical_parent_potential_candidates.Analytic
open Submission.Obl.k4_physical_parent_potential_candidates.FubiniJets

noncomputable section

/-- Affine visible slices of the genuine signal satisfy the fixed-degree slab estimate.
All polynomial value and relative-Jacobian hypotheses are manufactured from the exact
sheet and the retained true first-partial cutoff. -/
theorem core_graph_band_mass (Q R : Poly) (hQ : Q.totalDegree ≤ 2) (hR : R.totalDegree ≤ 2)
    (c : Base) {r σ : ℝ} (hr : 0 < r) (hσ : σ ^ 2 = 1) (hpos : DiscPosOn Q c (2 * r))
    (i : Fin 3) {X : Type} [MeasurableSpace X] (μ : Measure X) (a : X → Base)
    (T : Set (X × ℝ)) (A : Set X) (hT : MeasurableSet T) (hA : MeasurableSet A)
    (hsub : T ⊆ A ×ˢ univ) (offset ε m U γ : ℝ)
    (hε : 0 ≤ ε) (hm : 0 ≤ m) (hU : 0 ≤ U) (hγ : 0 ≤ γ)
    (hcore : ∀ z ∈ T, a z.1 + z.2 • basis i ∈ closedBall (0 : Base) 1)
    (hband : ∀ z ∈ T, |coreSheetSignal Q R c r σ (a z.1 + z.2 • basis i) - offset| ≤ ε)
    (hpartial : ∀ z ∈ T,
      γ ≤ |signalPartial (coreSheetSignal Q R c r σ) i (a z.1 + z.2 • basis i)|)
    (hfloor : ∀ z ∈ T,
      let x := a z.1 + z.2 • basis i
      m ≤ |eval (Fin.snoc (fun j => (c + (4 * r) • x) j) (realCoreSheet Q c r σ x))
        (pderiv (3 : Fin 4) Q)|)
    (hceil : ∀ z ∈ T,
      let x := a z.1 + z.2 • basis i
      |eval (Fin.snoc (fun j => (c + (4 * r) • x) j) (realCoreSheet Q c r σ x))
        (pderiv (3 : Fin 4) Q)| ≤ U) :
    ENNReal.ofReal (m * γ) * (μ.prod volume) T ≤
      ENNReal.ofReal U * ((spatialBandMultiplicity 2 : ENNReal) * ENNReal.ofReal (2 * ε)) * μ A := by
  let Qc := corePolynomial Q (fun j => c j) (4 * r)
  let Rc := corePolynomial R (fun j => c j) (4 * r)
  let ψ := realCoreSheet Q c r σ
  have hRd : (pderiv (3 : Fin 4) R).totalDegree ≤ 2 :=
    (Submission.Lib.K4HiddenQuadratic.totalDegree_pderiv_le_pred R 3).trans (by omega)
  have hext := (coreSheetSignal_first_extensions Q hQ c hr hσ hpos
    (pderiv (3 : Fin 4) R) hRd 1 one_ne_zero).1
  have hex0 : HasRealExtension 578
      (fun x => coreSheetSignal Q (pderiv (3 : Fin 4) R) c r σ x / 1) := hext
  have hcont : ContinuousOn (fun x => |coreSheetSignal Q (pderiv (3 : Fin 4) R) c r σ x|)
      (closedBall (0 : Base) 1) := by
    have hex : HasRealExtension 578 (coreSheetSignal Q (pderiv (3 : Fin 4) R) c r σ) := by
      simpa only [div_one] using hex0
    exact (hex.contDiffOn.continuousOn.mono
      (closedBall_subset_ball (by norm_num : (1 : ℝ) < 4))).abs
  obtain ⟨x₀, hx₀, hmax⟩ := (isCompact_closedBall (0 : Base) 1).exists_isMaxOn
    ⟨0, by simp⟩ hcont
  let V := |coreSheetSignal Q (pderiv (3 : Fin 4) R) c r σ x₀|
  have hbound := (uniform_spatial_band_mass 2).choose_spec.2 μ
    (fun b => Fin.snoc (fun j => a b j) 0)
    (fun _ => Fin.snoc (fun j => basis i j) 0) Qc (Rc - C offset)
    ((corePolynomial_degree _ _ _).trans hQ)
    ((totalDegree_sub _ _).trans (max_le ((corePolynomial_degree _ _ _).trans hR) (by simp)))
    T A hT hA hsub 0 ε U V (m * γ) (by rfl) hε hU (abs_nonneg _)
    (mul_nonneg hm hγ) ?_
  · simpa only [mul_zero, ENNReal.ofReal_zero, mul_zero, add_zero, spatialBandMultiplicity]
      using hbound
  intro z hz
  let x := a z.1 + z.2 • basis i
  have hx := hcore z hz
  have hx4 : x ∈ ball (0 : Base) 4 := closedBall_subset_ball (by norm_num : (1 : ℝ) < 4) hx
  have hplane : spatialPlanePoint (Fin.snoc (fun j => a z.1 j) 0)
      (Fin.snoc (fun j => basis i j) 0) z.2 (ψ x) = Fin.snoc (fun j => x j) (ψ x) := by
    ext j
    induction j using Fin.lastCases with
    | last => change 0 + z.2 * 0 + ψ x = ψ x; ring
    | cast j =>
      have hj : j.castSucc ≠ (3 : Fin 4) := by fin_cases j <;> decide
      simp only [spatialPlanePoint, Fin.snoc_castSucc, hj, ite_false, add_zero]
      rfl
  refine ⟨ψ x, ?_⟩
  rw [hplane]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hzero := (realCoreSheet_spec Q hQ c hr hσ hpos x hx4).1
    exact le_of_eq (by rw [hzero, abs_zero])
  · simpa only [map_sub, eval_C, Rc, eval_corePolynomial, coreSheetSignal, ψ, x,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hband z hz
  · simpa only [Qc, pderiv_corePolynomial, eval_corePolynomial, ψ, x,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hceil z hz
  · rw [map_sub, pderiv_C, sub_zero, pderiv_corePolynomial, eval_corePolynomial]
    exact hmax hx
  · rw [directionalRelativeJacobian_sub_const,
      core_graph_signal_jacobian Q R hQ hR c hr hσ hpos i x hx4, abs_mul]
    apply mul_le_mul _ (hpartial z hz) hγ (abs_nonneg _)
    simpa only [Qc, pderiv_corePolynomial, eval_corePolynomial, ψ, x,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hfloor z hz

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
