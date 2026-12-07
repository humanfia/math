import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.SignalGradient
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.RootCoordinates

/-!
# Actual whole original references in the common class window

The original counted packet supplies its canonical native sheet and true hidden error.
One pair/core gradient scale and a same-sign class hidden-derivative floor then enclose
EVERY original reference point with that native branch/core mark. Coordinate return gives
one globally fixed class center, shared by every original packet and core of the class.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set MvPolynomial Metric
open Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling
open Submission.Obl.k4_paired_sheet_discrepancy_matching.Pairing
open Submission.Obl.k4_quadratic_atlas_normalization
open Submission.Obl.k4_physical_parent_potential_candidates.Analytic

noncomputable section

/-- The true derivative of the same core class equation is the unchanged native signal
of the global hidden partial. -/
theorem core_class_hidden_signal {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (B : ℝ) (c : Base) (r σ : ℝ) (P : Poly) (x : Base) :
    eval (Fin.snoc (fun i => x i)
      (realCoreSheet (unitNativeTest p b B (p.test b)) c r σ x))
      (pderiv (3 : Fin 4) (corePolynomial (unitNativeTest p b 1 P) (fun i => c i) (4 * r))) =
        quarterNativeSignal p b B σ (pderiv (3 : Fin 4) P) c r x := by
  rw [pderiv_corePolynomial, pderiv_unitNativeTest, eval_corePolynomial]
  rfl

/-- Common-window enclosure from one actual safe core and its manufactured gradient data. -/
theorem native_core_class_window {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (hframe : (p.frame b).det ≠ 0) (hκ : 0 < p.κ) (hQ : (p.test b).totalDegree ≤ 2)
    (B : ℝ) (hB : 0 < B) (c : Base) {r σ : ℝ} (hr : 0 < r) (hσ : σ ^ 2 = 1)
    (hpos : DiscPosOn (unitNativeTest p b B (p.test b)) c (2 * r))
    (P : Poly) (hP : P.totalDegree ≤ 2)
    (g : SignalGradientData (fun x => quarterNativeSignal p b B σ P c r x))
    (positive : Bool) {floor E η offset : ℝ} (hfloor : 0 < floor)
    (hJfloor : ∀ x ∈ closedBall (0 : Base) 1,
      floor ≤ |quarterNativeSignal p b B σ (pderiv (3 : Fin 4) P) c r x|)
    (hJsign : ∀ x ∈ closedBall (0 : Base) 1,
      decide (0 ≤ quarterNativeSignal p b B σ (pderiv (3 : Fin 4) P) c r x) = positive)
    {x₀ : Base} (hx₀ : x₀ ∈ closedBall (0 : Base) 1)
    (hanchor : |quarterNativeSignal p b B σ P c r x₀ - offset| ≤ E)
    (z : Incidence)
    (hzcore : quarterNativePoint p b hframe hκ c r z ∈ closedBall (0 : Base) 1)
    (hnear : |B * point z.1 z.2 3 - B *
      realCoreSheet (unitNativeTest p b B (p.test b)) c r σ
        (quarterNativePoint p b hframe hκ c r z)| ≤ η) :
    |B * point z.1 z.2 3 -
      B * realRootGraph (P - C offset) positive (Fin.init (point z.1 z.2))| ≤
        η + 2 * B * (E + 6 * g.amplitude) / floor := by
  let Pc := corePolynomial (unitNativeTest p b 1 P) (fun i => c i) (4 * r)
  let ψ := realCoreSheet (unitNativeTest p b B (p.test b)) c r σ
  have hPc : Pc.totalDegree ≤ 2 :=
    (corePolynomial_degree _ _ _).trans ((unitNativeTest_degree _ _ _ _).trans hP)
  have heq : sheetSignal Pc ψ = quarterNativeSignal p b B σ P c r := by
    funext x
    change eval (Fin.snoc (fun i => x i) (ψ x)) Pc = _
    rw [eval_corePolynomial]
    rfl
  have hext := (quarterNativeSignal_first_extensions p b hQ B c hr hσ hpos P hP 1 one_ne_zero).1
  have hex0 : HasRealExtension 578 (fun x => quarterNativeSignal p b B σ P c r x / 1) := hext
  have hex : HasRealExtension 578 (quarterNativeSignal p b B σ P c r) := by
    simpa only [div_one] using hex0
  have hf : ∀ x ∈ closedBall (0 : Base) 1, DifferentiableAt ℝ (sheetSignal Pc ψ) x := by
    rw [heq]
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
      core_class_hidden_signal p b B c r σ P x]
    exact hJfloor x hx
  have hsg : ∀ x ∈ closedBall (0 : Base) 1,
      decide (0 ≤ eval (Fin.snoc (fun i => x i) (ψ x)) (pderiv (3 : Fin 4) Pc)) = positive := by
    intro x hx
    rw [show eval (Fin.snoc (fun i => x i) (ψ x)) (pderiv (3 : Fin 4) Pc) = _ from
      core_class_hidden_signal p b B c r σ P x]
    exact hJsign x hx
  have hanchor' : |sheetSignal Pc ψ x₀ - offset| ≤ E := by
    rw [heq]
    exact hanchor
  have hwindow := class_window_of_native_sheet Pc hPc ψ positive
    (B := B) (b := floor) (E := E) (G := 3 * g.amplitude) (η := η) (c := offset) hB hfloor
    (mul_nonneg (by norm_num) g.amplitude_nonneg) hf hder hfl hsg hx₀
    hanchor' hzcore (point z.1 z.2 3) hnear
  have hreturn := quarter_intercept_graph_eq_global p b hframe hκ P hP c hr offset z positive
  dsimp only at hreturn
  change realRootGraph (Pc - C offset) positive
    (fun i => (quarterNativePoint p b hframe hκ c r z) i) = _ at hreturn
  rw [hreturn] at hwindow
  convert hwindow using 1 <;> ring

section Actual

variable {W m Mp Dp : ℕ} {p : OriginalPath W} {Nk L κ₁ δ₀ σp : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 Nk L ω ν E B f κ₁ m s δ₀ Mp Dp σp)

include hp in
/-- EVERY original counted reference point on the marked low-curvature branch is near
that same native core sheet. It need not belong to the touching intercept class. -/
theorem original_reference_near_low_curvature_core (b : Fin p.C)
    (hB : 0 < B (p.world b)) (c : Base) {r σ : ℝ} (hr : 0 < r)
    (z : Incidence) (hz : z ∈ p.counted b)
    (hsign : nativeRootSign (p.test b) (B (p.world b)) (point z.1 z.2) = σ)
    (hsmall : |curvature (p.test b) 3| ≤
      B (p.world b)^2 / (8 * p.κ^3 * delta Nk (p.r (p.lev b)))) :
    let x := quarterNativePoint p b (hp.chart b).1
      (zero_lt_one.trans_le hp.one_le_slack) c r z
    |B (p.world b) * point z.1 z.2 3 - B (p.world b) *
      realCoreSheet (unitNativeTest p b (B (p.world b)) (p.test b)) c r σ x| ≤
        2 * p.κ^2 * delta Nk (p.r (p.lev b)) := by
  let hκ := zero_lt_one.trans_le hp.one_le_slack
  let x := quarterNativePoint p b (hp.chart b).1 hκ c r z
  have hunit : c + (4 * r) • x = unitBasePoint p b (hp.chart b).1 hκ z :=
    nativeCoreCoordinates_inverse c hr.ne' _
  have hsheet := actual_low_curvature_root_sheet hp b hB z hz hsmall
  rw [hsign] at hsheet
  have hψ : realCoreSheet (unitNativeTest p b (B (p.world b)) (p.test b)) c r σ x =
      nativeRootPoint (p.test b) (point z.1 z.2) 3 := by
    unfold realCoreSheet
    rw [hunit]
    exact congrArg Complex.re hsheet
  have hs := hp.counted_support b z hz
  have hwhole := ((hp.chart b).2.2.2.2.2.2.2.2.2.1 z.1 hs.2.1).2.2 z.2 hs.2.2.1
  have hd := native_root_correction (p.test b) (hp.chart b).2.2.2.2.1 (point z.1 z.2)
    hB hκ (Submission.Lib.K4XInterface.gδ_pos _ _) hwhole.2.1 hs.2.2.2 hsmall
  change |B (p.world b) * point z.1 z.2 3 - B (p.world b) *
    realCoreSheet (unitNativeTest p b (B (p.world b)) (p.test b)) c r σ x| ≤ _
  rw [hψ]
  exact hd.2.2

end Actual

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
