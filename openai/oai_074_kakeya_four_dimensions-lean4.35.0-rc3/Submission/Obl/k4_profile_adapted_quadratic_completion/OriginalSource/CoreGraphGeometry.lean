import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.NativeSheetJacobian
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.RootCoordinates

/-!
# Shared geometry of original native roots and affine critical centers

The native graph test may be the original quadratic itself or the linear equation of
its hidden critical center. Both branches use the SAME manufactured gradient, algebraic
critical cut, polynomial slab Jacobian, and globally fixed class window.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set MvPolynomial Metric Filter
open Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling
open Submission.Obl.k4_paired_sheet_discrepancy_matching.Pairing
open Submission.Obl.k4_physical_parent_potential_candidates.Analytic
open Submission.Obl.k4_physical_parent_potential_candidates.FubiniJets
open scoped Topology

noncomputable section

/-- Any genuine simple native graph supplies its own maximal gradient data before c. -/
theorem exists_core_graph_gradient (Q S : Poly) (hQ : Q.totalDegree ≤ 2) (hS : S.totalDegree ≤ 2)
    (c : Base) {r σ : ℝ} (hr : 0 < r) (hσ : σ ^ 2 = 1) (hpos : DiscPosOn Q c (2 * r)) :
    Nonempty (SignalGradientData (coreSheetSignal Q S c r σ)) := by
  have hext := (coreSheetSignal_first_extensions Q hQ c hr hσ hpos S hS 1 one_ne_zero).1
  have hex0 : HasRealExtension 578 (fun x => coreSheetSignal Q S c r σ x / 1) := hext
  have hex : HasRealExtension 578 (coreSheetSignal Q S c r σ) := by
    simpa only [div_one] using hex0
  exact exists_signal_gradient_data _ hex.contDiffOn

/-- Exact-root and affine-center sheets have the SAME actual Jacobian identity. -/
theorem core_graph_signal_jacobian (Q S : Poly) (hQ : Q.totalDegree ≤ 2) (hS : S.totalDegree ≤ 2)
    (c : Base) {r σ : ℝ} (hr : 0 < r) (hσ : σ ^ 2 = 1) (hpos : DiscPosOn Q c (2 * r))
    (i : Fin 3) (x : Base) (hx : x ∈ ball (0 : Base) 4) :
    let Qc := corePolynomial Q (fun j => c j) (4 * r)
    let Sc := corePolynomial S (fun j => c j) (4 * r)
    let ψ := realCoreSheet Q c r σ
    Narrow.directionalRelativeJacobian Qc Sc (Fin.snoc (fun j => x j) (ψ x))
        (Fin.snoc (fun j => basis i j) 0) =
      eval (Fin.snoc (fun j => x j) (ψ x)) (pderiv (3 : Fin 4) Qc) *
        signalPartial (coreSheetSignal Q S c r σ) i x := by
  let Qc := corePolynomial Q (fun j => c j) (4 * r)
  let Sc := corePolynomial S (fun j => c j) (4 * r)
  let ψ := realCoreSheet Q c r σ
  have heq : sheetSignal Sc ψ = coreSheetSignal Q S c r σ := by
    funext y
    change eval (Fin.snoc (fun j => y j) (ψ y)) Sc = _
    rw [eval_corePolynomial]
    rfl
  have hψext : HasRealExtension 2 ψ := realCoreSheet_extension Q hQ c hr hσ hpos
  have hψ : DifferentiableAt ℝ ψ x :=
    (hψext.contDiffOn.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
  have hSext := (coreSheetSignal_first_extensions Q hQ c hr hσ hpos S hS 1 one_ne_zero).1
  have hSext0 : HasRealExtension 578 (fun y => coreSheetSignal Q S c r σ y / 1) := hSext
  have hSext' : HasRealExtension 578 (sheetSignal Sc ψ) := by
    rw [heq]
    simpa only [div_one] using hSext0
  have hR : DifferentiableAt ℝ (sheetSignal Sc ψ) x :=
    (hSext'.contDiffOn.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
  have hzero : ∀ᶠ y in 𝓝 x, sheetSignal Qc ψ y = 0 := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact (realCoreSheet_spec Q hQ c hr hσ hpos y hy).1
  have h := sheetSignal_relative_jacobian Qc Sc ψ x (basis i) hψ hR hzero
  rw [eval_relativeBaseJacobian_directional, heq] at h
  simpa only [signalPartial, jet, iteratedFDeriv_one_apply] using h

/-- A global class polynomial has the same hidden partial in its exact core equation. -/
theorem core_graph_hidden_signal {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (Q : Poly) (c : Base) (r σ : ℝ) (P : Poly) (x : Base) :
    eval (Fin.snoc (fun i => x i) (realCoreSheet Q c r σ x))
      (pderiv (3 : Fin 4) (corePolynomial (unitNativeTest p b 1 P) (fun i => c i) (4 * r))) =
        coreSheetSignal Q (unitNativeTest p b 1 (pderiv (3 : Fin 4) P)) c r σ x := by
  rw [pderiv_corePolynomial, pderiv_unitNativeTest, eval_corePolynomial]
  rfl

/-- Any actual native graph core returns to the globally fixed class graph. The graph test
may be an original root equation or its linear hidden-center equation. -/
theorem core_graph_class_window {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (hframe : (p.frame b).det ≠ 0) (hκ : 0 < p.κ)
    (Q : Poly) (hQ : Q.totalDegree ≤ 2) (B : ℝ) (hB : 0 < B)
    (c : Base) {r σ : ℝ} (hr : 0 < r) (hσ : σ ^ 2 = 1) (hpos : DiscPosOn Q c (2 * r))
    (P : Poly) (hP : P.totalDegree ≤ 2)
    (g : SignalGradientData (coreSheetSignal Q (unitNativeTest p b 1 P) c r σ))
    (positive : Bool) {floor E η offset : ℝ} (hfloor : 0 < floor)
    (hJfloor : ∀ x ∈ closedBall (0 : Base) 1,
      floor ≤ |coreSheetSignal Q (unitNativeTest p b 1 (pderiv (3 : Fin 4) P)) c r σ x|)
    (hJsign : ∀ x ∈ closedBall (0 : Base) 1,
      decide (0 ≤ coreSheetSignal Q (unitNativeTest p b 1 (pderiv (3 : Fin 4) P)) c r σ x) = positive)
    {x₀ : Base} (hx₀ : x₀ ∈ closedBall (0 : Base) 1)
    (hanchor : |coreSheetSignal Q (unitNativeTest p b 1 P) c r σ x₀ - offset| ≤ E)
    (z : Incidence)
    (hzcore : quarterNativePoint p b hframe hκ c r z ∈ closedBall (0 : Base) 1)
    (hnear : |B * point z.1 z.2 3 - B * realCoreSheet Q c r σ
        (quarterNativePoint p b hframe hκ c r z)| ≤ η) :
    |B * point z.1 z.2 3 - B * realRootGraph (P - C offset) positive (Fin.init (point z.1 z.2))| ≤
      η + 2 * B * (E + 6 * g.amplitude) / floor := by
  let Pc := corePolynomial (unitNativeTest p b 1 P) (fun i => c i) (4 * r)
  let ψ := realCoreSheet Q c r σ
  have hPc : Pc.totalDegree ≤ 2 :=
    (corePolynomial_degree _ _ _).trans ((unitNativeTest_degree _ _ _ _).trans hP)
  have heq : sheetSignal Pc ψ = coreSheetSignal Q (unitNativeTest p b 1 P) c r σ := by
    funext x
    change eval (Fin.snoc (fun i => x i) (ψ x)) Pc = _
    rw [eval_corePolynomial]
    rfl
  have hS : (unitNativeTest p b 1 P).totalDegree ≤ 2 := (unitNativeTest_degree _ _ _ _).trans hP
  have hext := (coreSheetSignal_first_extensions Q hQ c hr hσ hpos _ hS 1 one_ne_zero).1
  have hex0 : HasRealExtension 578
      (fun x => coreSheetSignal Q (unitNativeTest p b 1 P) c r σ x / 1) := hext
  have hex : HasRealExtension 578 (sheetSignal Pc ψ) := by
    rw [heq]
    simpa only [div_one] using hex0
  have hf : ∀ x ∈ closedBall (0 : Base) 1, DifferentiableAt ℝ (sheetSignal Pc ψ) x := by
    intro x hx
    have hx4 : x ∈ ball (0 : Base) 4 := closedBall_subset_ball (by norm_num : (1 : ℝ) < 4) hx
    exact (hex.contDiffOn.contDiffAt (isOpen_ball.mem_nhds hx4)).differentiableAt (by simp)
  have hder : ∀ x ∈ closedBall (0 : Base) 1, ‖fderiv ℝ (sheetSignal Pc ψ) x‖ ≤ 3 * g.amplitude := by
    rw [heq]
    exact g.derivative_bound
  have hfl : ∀ x ∈ closedBall (0 : Base) 1,
      floor ≤ |eval (Fin.snoc (fun i => x i) (ψ x)) (pderiv (3 : Fin 4) Pc)| := by
    intro x hx
    rw [show eval (Fin.snoc (fun i => x i) (ψ x)) (pderiv (3 : Fin 4) Pc) = _ from
      core_graph_hidden_signal p b Q c r σ P x]
    exact hJfloor x hx
  have hsg : ∀ x ∈ closedBall (0 : Base) 1,
      decide (0 ≤ eval (Fin.snoc (fun i => x i) (ψ x)) (pderiv (3 : Fin 4) Pc)) = positive := by
    intro x hx
    rw [show eval (Fin.snoc (fun i => x i) (ψ x)) (pderiv (3 : Fin 4) Pc) = _ from
      core_graph_hidden_signal p b Q c r σ P x]
    exact hJsign x hx
  have hanchor' : |sheetSignal Pc ψ x₀ - offset| ≤ E := by rw [heq]; exact hanchor
  have hwindow := class_window_of_native_sheet Pc hPc ψ positive
    (B := B) (b := floor) (E := E) (G := 3 * g.amplitude) (η := η) (c := offset) hB hfloor
    (mul_nonneg (by norm_num) g.amplitude_nonneg) hf hder hfl hsg hx₀ hanchor'
    hzcore (point z.1 z.2 3) hnear
  have hreturn := quarter_intercept_graph_eq_global p b hframe hκ P hP c hr offset z positive
  dsimp only at hreturn
  change realRootGraph (Pc - C offset) positive
    (fun i => (quarterNativePoint p b hframe hκ c r z) i) = _ at hreturn
  rw [hreturn] at hwindow
  convert hwindow using 1 <;> ring

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
