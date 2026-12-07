import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.SignalGradient
import Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling.SheetJacobian
import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.SpatialBandMass

/-!
# The manufactured maximal partial supplies the actual slab Jacobian

All calculations stay on the EXACT original native sheet. Its root equation kills the
native polynomial's derivative and the hidden sheet derivative cancels. The resulting
Jacobian is precisely the one consumed by the coefficient-uniform spatial slab kernel.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set MvPolynomial Metric Filter
open Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling
open Submission.Obl.k4_paired_sheet_discrepancy_matching.Pairing
open Submission.Obl.k4_physical_parent_potential_candidates.Analytic
open Submission.Obl.k4_physical_parent_potential_candidates.FubiniJets
open scoped Topology

noncomputable section

/-- The three-base polynomial Jacobian is the actual affine-slice Jacobian with zero hidden
component in its prescribed base direction. -/
theorem eval_relativeBaseJacobian_directional (Q R : Poly) (x : Base) (w : ℝ) (v : Base) :
    eval (Fin.snoc (fun i => x i) w) (relativeBaseJacobian Q R v) =
      Narrow.directionalRelativeJacobian Q R (Fin.snoc (fun i => x i) w)
        (Fin.snoc (fun i => v i) 0) := by
  have hs (P : Poly) : (∑ j : Fin 4,
      eval (Fin.snoc (fun i => x i) w) (pderiv j P) * (Fin.snoc (fun i : Fin 3 => v i) (0 : ℝ) : Fin 4 → ℝ) j) =
      ∑ j : Fin 3, eval (Fin.snoc (fun i => x i) w) (pderiv j.castSucc P) * v j := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, mul_zero, add_zero]
  simp only [relativeBaseJacobian, baseDirectional, map_sub, map_mul, map_sum, eval_C,
    Narrow.directionalRelativeJacobian, hs]


/-- Subtracting an intercept never changes the relative slab Jacobian. -/
theorem directionalRelativeJacobian_sub_const (Q R : Poly) (offset : ℝ) (x v : Fin 4 → ℝ) :
    Narrow.directionalRelativeJacobian Q (R - C offset) x v =
      Narrow.directionalRelativeJacobian Q R x v := by
  simp only [Narrow.directionalRelativeJacobian, map_sub, pderiv_C, sub_zero]

/-- The exact canonical native sheet manufactures the relative-Jacobian identity for the
SAME scalar partial selected by `exists_native_signal_gradient`. -/
theorem native_core_signal_jacobian {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (hQ : (p.test b).totalDegree ≤ 2) (B : ℝ) (c : Base) {r σ : ℝ}
    (hr : 0 < r) (hσ : σ ^ 2 = 1)
    (hpos : DiscPosOn (unitNativeTest p b B (p.test b)) c (2 * r))
    (P : Poly) (hP : P.totalDegree ≤ 2) (i : Fin 3) (x : Base)
    (hx : x ∈ ball (0 : Base) 4) :
    let Qc := corePolynomial (unitNativeTest p b B (p.test b)) (fun j => c j) (4 * r)
    let Pc := corePolynomial (unitNativeTest p b 1 P) (fun j => c j) (4 * r)
    let ψ := realCoreSheet (unitNativeTest p b B (p.test b)) c r σ
    Narrow.directionalRelativeJacobian Qc Pc (Fin.snoc (fun j => x j) (ψ x))
        (Fin.snoc (fun j => basis i j) 0) =
      eval (Fin.snoc (fun j => x j) (ψ x)) (pderiv (3 : Fin 4) Qc) *
        signalPartial (quarterNativeSignal p b B σ P c r) i x := by
  let Q := unitNativeTest p b B (p.test b)
  let Qc := corePolynomial Q (fun j => c j) (4 * r)
  let Pc := corePolynomial (unitNativeTest p b 1 P) (fun j => c j) (4 * r)
  let ψ := realCoreSheet Q c r σ
  have hQd : Q.totalDegree ≤ 2 := (unitNativeTest_degree _ _ _ _).trans hQ
  have heq : sheetSignal Pc ψ = quarterNativeSignal p b B σ P c r := by
    funext y
    change eval (Fin.snoc (fun j => y j) (ψ y)) Pc = _
    rw [eval_corePolynomial]
    rfl
  have hψext : HasRealExtension 2 ψ := realCoreSheet_extension Q hQd c hr hσ hpos
  have hψ : DifferentiableAt ℝ ψ x :=
    (hψext.contDiffOn.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
  have hSext := (quarterNativeSignal_first_extensions p b hQ B c hr hσ hpos P hP 1 one_ne_zero).1
  have hSext0 : HasRealExtension 578 (fun y => quarterNativeSignal p b B σ P c r y / 1) := hSext
  have hSext' : HasRealExtension 578 (sheetSignal Pc ψ) := by
    rw [heq]
    simpa only [div_one] using hSext0
  have hR : DifferentiableAt ℝ (sheetSignal Pc ψ) x :=
    (hSext'.contDiffOn.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
  have hzero : ∀ᶠ y in 𝓝 x, sheetSignal Qc ψ y = 0 := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact (realCoreSheet_spec Q hQd c hr hσ hpos y hy).1
  have h := sheetSignal_relative_jacobian Qc Pc ψ x (basis i) hψ hR hzero
  rw [eval_relativeBaseJacobian_directional, heq] at h
  simpa only [signalPartial, jet, iteratedFDeriv_one_apply] using h

/-- A retained large maximal partial supplies a true relative-Jacobian cutoff on the exact
sheet. The actual class intercept can be subtracted after the choice of partial. -/
theorem native_core_signal_jacobian_lower {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (hQ : (p.test b).totalDegree ≤ 2) (B : ℝ) (c : Base) {r σ : ℝ}
    (hr : 0 < r) (hσ : σ ^ 2 = 1)
    (hpos : DiscPosOn (unitNativeTest p b B (p.test b)) c (2 * r))
    (P : Poly) (hP : P.totalDegree ≤ 2) (i : Fin 3) (x : Base)
    (hx : x ∈ ball (0 : Base) 4) (offset : ℝ) {qfloor dfloor : ℝ} (hd : 0 ≤ dfloor)
    (hqlow : qfloor ≤ |eval (Fin.snoc (fun j => x j)
      (realCoreSheet (unitNativeTest p b B (p.test b)) c r σ x))
      (pderiv (3 : Fin 4)
        (corePolynomial (unitNativeTest p b B (p.test b)) (fun j => c j) (4 * r)))|)
    (hpartial : dfloor ≤ |signalPartial (quarterNativeSignal p b B σ P c r) i x|) :
    let Qc := corePolynomial (unitNativeTest p b B (p.test b)) (fun j => c j) (4 * r)
    let Pc := corePolynomial (unitNativeTest p b 1 P) (fun j => c j) (4 * r)
    let ψ := realCoreSheet (unitNativeTest p b B (p.test b)) c r σ
    qfloor * dfloor ≤ |Narrow.directionalRelativeJacobian Qc (Pc - C offset)
      (Fin.snoc (fun j => x j) (ψ x)) (Fin.snoc (fun j => basis i j) 0)| := by
  dsimp only
  rw [directionalRelativeJacobian_sub_const,
    native_core_signal_jacobian p b hQ B c hr hσ hpos P hP i x hx, abs_mul]
  exact mul_le_mul hqlow hpartial hd (abs_nonneg _)

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
