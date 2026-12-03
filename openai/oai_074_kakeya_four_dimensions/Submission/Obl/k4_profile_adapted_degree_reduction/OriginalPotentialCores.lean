import Submission.Obl.k4_profile_adapted_degree_reduction.PolynomialSheetJets
import Submission.Obl.k4_profile_adapted_degree_reduction.PolynomialCoreBand
import Submission.Obl.k4_profile_adapted_degree_reduction.MovingPotentialWindow

/-! Actual degree-q potentials on the unchanged original packet cores. The
potential is pulled back only in the three base variables, so its hidden
derivatives vanish and all hidden-floor arguments remain quadratic. -/

namespace Submission.Obl.k4_profile_adapted_degree_reduction.OriginalPotentialCores

open MeasureTheory Set Metric MvPolynomial
open Submission.Lib.K4ChartLifting (totalDegree_bind₁_le_of_le_one eval_bind₁')
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
open Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling
open Submission.Obl.k4_paired_sheet_discrepancy_matching.Pairing
open Submission.Obl.k4_physical_parent_potential_candidates.Analytic (HasRealExtension)
open Submission.Obl.k4_profile_adapted_degree_reduction.PolynomialSheetJets
open Submission.Obl.k4_profile_adapted_degree_reduction.PolynomialCoreBand

noncomputable section
set_option autoImplicit false

def residual (R : Poly) (P : MvPolynomial (Fin 3) ℝ) : Poly := R-rename Fin.castSucc P

def nativePotential {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (P : MvPolynomial (Fin 3) ℝ) : MvPolynomial (Fin 3) ℝ :=
  bind₁ (originalUnitSubstitution p b) P

def baseCorePotential (P : MvPolynomial (Fin 3) ℝ) (c : Base) (h : ℝ) :
    MvPolynomial (Fin 3) ℝ := bind₁ (fun i => C (c i)+C h*X i) P

def corePotential {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (P : MvPolynomial (Fin 3) ℝ) (c : Base) (r : ℝ) : MvPolynomial (Fin 3) ℝ :=
  baseCorePotential (nativePotential p b P) c (4*r)

theorem residual_degree (R : Poly) (P : MvPolynomial (Fin 3) ℝ) :
    (residual R P).totalDegree ≤ max R.totalDegree P.totalDegree :=
  (totalDegree_sub _ _).trans (max_le_max le_rfl (totalDegree_rename_le _ _))

theorem residual_hidden (R : Poly) (P : MvPolynomial (Fin 3) ℝ) :
    pderiv (3 : Fin 4) (residual R P)=pderiv (3 : Fin 4) R := by
  simp only [residual,map_sub,Submission.Lib.K4ContactNormalization.pderiv_rename_base,sub_zero]

theorem nativePotential_degree {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (P : MvPolynomial (Fin 3) ℝ) : (nativePotential p b P).totalDegree ≤ P.totalDegree :=
  totalDegree_bind₁_le_of_le_one _ (originalUnitSubstitution_degree p b) _

theorem baseCorePotential_degree (P : MvPolynomial (Fin 3) ℝ) (c : Base) (h : ℝ) :
    (baseCorePotential P c h).totalDegree ≤ P.totalDegree := by
  apply totalDegree_bind₁_le_of_le_one
  intro i
  exact (totalDegree_add _ _).trans (max_le (by simp)
    ((totalDegree_mul _ _).trans (by simp)))

theorem corePotential_degree {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (P : MvPolynomial (Fin 3) ℝ) (c : Base) (r : ℝ) :
    (corePotential p b P c r).totalDegree ≤ P.totalDegree :=
  (baseCorePotential_degree _ _ _).trans (nativePotential_degree p b P)

theorem eval_baseCorePotential (P : MvPolynomial (Fin 3) ℝ) (c : Base) (h : ℝ)
    (x : Base) : eval (fun i => x i) (baseCorePotential P c h)=
      eval (fun i => (c+h • x) i) P := by
  rw [baseCorePotential,eval_bind₁']
  simp only [map_add,map_mul,eval_C,eval_X,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]

theorem eval_nativePotential {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (P : MvPolynomial (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    eval x (nativePotential p b P)=eval (fun i => eval x (originalUnitSubstitution p b i)) P :=
  eval_bind₁' _ _ _

/-- This is the actual potential residual, not an arbitrary algebraic signal. -/
theorem core_residual_eq {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (Q R : Poly) (P : MvPolynomial (Fin 3) ℝ) (c : Base) (r σ : ℝ) (x : Base) :
    coreSheetSignal Q (unitNativeTest p b 1 (residual R P)) c r σ x =
      coreSheetSignal Q (unitNativeTest p b 1 R) c r σ x-
        eval (fun i => x i) (corePotential p b P c r) := by
  rw [corePotential,eval_baseCorePotential,eval_nativePotential]
  simp only [coreSheetSignal,eval_unitNativeTest,inv_one,one_mul,residual,map_sub,eval_rename,
    Function.comp_def,Fin.snoc_castSucc]

/-- Every actual polynomial atlas residual has the first-jet extension
required by the preclass critical cut, with degree fixed solely by q. -/
theorem core_residual_first_extensions {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (Q R : Poly) (hQ : Q.totalDegree ≤ 2) (hR : R.totalDegree ≤ 2)
    (P : MvPolynomial (Fin 3) ℝ) {q : ℕ} (hP : P.totalDegree ≤ q)
    (c : Base) {r σ : ℝ} (hr : 0 < r) (hσ : σ^2=1) (hpos : DiscPosOn Q c (2*r))
    (lam : ℝ) (hlam : lam ≠ 0) :
    AlgebraicExtension (24*(24+q)+2)
      (fun x => coreSheetSignal Q (unitNativeTest p b 1 (residual R P)) c r σ x/lam) ∧
    ∀ v : Base, AlgebraicExtension (24*(24+q)+2)
      (fun x => iteratedFDeriv ℝ 1
        (fun y => coreSheetSignal Q (unitNativeTest p b 1 (residual R P)) c r σ y/lam)
          x (fun _ => v)) := by
  have hh := core_shift_first_extensions Q (unitNativeTest p b 1 R) hQ
    ((unitNativeTest_degree _ _ _ _).trans hR) c hr hσ hpos (corePotential p b P c r)
    ((corePotential_degree _ _ _ _ _).trans hP) lam hlam
  have heq : (fun x : Base => coreSheetSignal Q (unitNativeTest p b 1 R) c r σ x/lam-
      eval (fun i => x i) (corePotential p b P c r)/lam) =
      (fun x => coreSheetSignal Q (unitNativeTest p b 1 (residual R P)) c r σ x/lam) := by
    funext x
    rw [core_residual_eq,sub_div]
  rw [heq] at hh
  exact hh

/-- The maximal partial depends on the original pair and core before
any intercept code or restored test is selected. -/
theorem exists_core_residual_gradient {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (Q R : Poly) (hQ : Q.totalDegree ≤ 2) (P : MvPolynomial (Fin 3) ℝ)
    (c : Base) {r σ : ℝ} (hr : 0 < r) (hσ : σ^2=1) (hpos : DiscPosOn Q c (2*r)) :
    Nonempty (SignalGradientData
      (coreSheetSignal Q (unitNativeTest p b 1 (residual R P)) c r σ)) :=
  exists_signal_gradient_data _ (core_signal_smooth _ _ hQ c hr hσ hpos)

/-- At the actual quarter-native point, the moving potential is the
unchanged physical polynomial at the actual incidence's visible base. -/
theorem eval_corePotential_at_original {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (hframe : (p.frame b).det ≠ 0) (hκ : 0 < p.κ)
    (P : MvPolynomial (Fin 3) ℝ) (c : Base) {r : ℝ} (hr : 0 < r) (z : Incidence) :
    eval (fun i => quarterNativePoint p b hframe hκ c r z i) (corePotential p b P c r) =
      eval (Fin.init (point z.1 z.2)) P := by
  rw [corePotential,eval_baseCorePotential]
  have hx : c+(4*r) • quarterNativePoint p b hframe hκ c r z = unitBasePoint p b hframe hκ z :=
    nativeCoreCoordinates_inverse c hr.ne' _
  rw [hx,eval_nativePotential,eval_originalUnitSubstitution p b hframe hκ]
  change eval (fun i => (originalUnitBaseEncoding p b hframe hκ).symm
    (originalUnitBaseEncoding p b hframe hκ (basePoint z)) i) P = _
  rw [MeasurableEquiv.symm_apply_apply]
  apply congrArg (fun v : Fin 3 → ℝ => eval v P)
  funext i
  fin_cases i <;> rfl

/-- One contact anchors the ENTIRE original core in a single moving
physical window. The potential may have any base degree. -/
theorem original_core_window {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (hframe : (p.frame b).det ≠ 0) (hκ : 0 < p.κ)
    (Q R : Poly) (hQ : Q.totalDegree ≤ 2) (hR : R.totalDegree ≤ 2)
    (P : MvPolynomial (Fin 3) ℝ) (c : Base) {r σ : ℝ}
    (hr : 0 < r) (hσ : σ^2=1) (hpos : DiscPosOn Q c (2*r))
    (g : SignalGradientData (coreSheetSignal Q (unitNativeTest p b 1 (residual R P)) c r σ))
    (positive : Bool) {B floor E η offset : ℝ} (hB : 0 < B) (hfloor : 0 < floor)
    (hhidden : ∀ x ∈ closedBall (0 : Base) 1,
      floor ≤ |coreSheetSignal Q (unitNativeTest p b 1 (pderiv (3 : Fin 4) R)) c r σ x|)
    (hsign : ∀ x ∈ closedBall (0 : Base) 1,
      decide (0 ≤ coreSheetSignal Q (unitNativeTest p b 1 (pderiv (3 : Fin 4) R)) c r σ x)=positive)
    {anchor : Base} (ha : anchor ∈ closedBall (0 : Base) 1)
    (hafit : |coreSheetSignal Q (unitNativeTest p b 1 (residual R P)) c r σ anchor-offset| ≤ E)
    (z : Incidence)
    (hz : quarterNativePoint p b hframe hκ c r z ∈ closedBall (0 : Base) 1)
    (hnear : |B*point z.1 z.2 3-B*realCoreSheet Q c r σ
      (quarterNativePoint p b hframe hκ c r z)| ≤ η) :
    |B*point z.1 z.2 3-MovingPotentialWindow.windowCenter B R
      (fun u => eval (fun i => u i) P) offset positive (basePoint z)| ≤
        η+2*B*(E+6*g.amplitude)/floor := by
  let Rc := corePolynomial (unitNativeTest p b 1 R) (fun i => c i) (4*r)
  let Pc := corePotential p b P c r
  let ψ := realCoreSheet Q c r σ
  let signal := coreSheetSignal Q (unitNativeTest p b 1 (residual R P)) c r σ
  have heq : (fun y : Base => sheetSignal Rc ψ y-eval (fun i => y i) Pc)=signal := by
    funext y
    dsimp only [signal]
    rw [core_residual_eq]
    change eval (Fin.snoc (fun i => y i) (ψ y)) Rc-eval (fun i => y i) Pc = _
    rw [eval_corePolynomial]
    rfl
  have hf : ∀ x ∈ closedBall (0 : Base) 1, DifferentiableAt ℝ signal x := by
    intro x hx
    exact ((core_signal_smooth Q _ hQ c hr hσ hpos).contDiffAt (isOpen_ball.mem_nhds
      (closedBall_subset_ball (by norm_num : (1 : ℝ)<4) hx))).differentiableAt (by simp)
  have hhd (x : Base) : eval (Fin.snoc (fun i => x i) (ψ x)) (pderiv (3 : Fin 4) Rc) =
      coreSheetSignal Q (unitNativeTest p b 1 (pderiv (3 : Fin 4) R)) c r σ x := by
    rw [pderiv_corePolynomial,pderiv_unitNativeTest,eval_corePolynomial]
    rfl
  have hh := MovingPotentialWindow.window_of_sheet Rc
    ((corePolynomial_degree _ _ _).trans ((unitNativeTest_degree _ _ _ _).trans hR))
    ψ (fun y => eval (fun i => y i) Pc) positive hB hfloor
    (mul_nonneg (by norm_num : (0 : ℝ)≤3) g.amplitude_nonneg)
    (by rw [heq]; exact hf) (by rw [heq]; exact g.derivative_bound)
    (fun x hx => (hhd x).symm ▸ hhidden x hx)
    (fun x hx => by rw [hhd]; exact hsign x hx) ha
    (by change |(sheetSignal Rc ψ anchor-eval (fun i => anchor i) Pc)-offset| ≤ E
        rw [congrFun heq anchor]; exact hafit)
    hz (point z.1 z.2 3) hnear
  let x := quarterNativePoint p b hframe hκ c r z
  have hpval : eval (fun i => x i) Pc=eval (Fin.init (point z.1 z.2)) P :=
    eval_corePotential_at_original p b hframe hκ P c hr z
  have hreturn := quarter_intercept_graph_eq_global p b hframe hκ R hR c hr
    (eval (fun i => x i) Pc+offset) z positive
  change realRootGraph (Rc-C (eval (fun i => x i) Pc+offset)) positive (fun i => x i)=_ at hreturn
  unfold MovingPotentialWindow.windowCenter at hh ⊢
  change |B*point z.1 z.2 3-B*realRootGraph (Rc-C (eval (fun i => x i) Pc+offset)) positive
    (fun i => x i)| ≤ _ at hh
  rw [hreturn,hpval] at hh
  have hbase : (fun i : Fin 3 => basePoint z i)=Fin.init (point z.1 z.2) := by
    funext i
    fin_cases i <;> rfl
  have hPeval : eval (fun i => basePoint z i) P=eval (Fin.init (point z.1 z.2)) P :=
    congrArg (fun v : Fin 3 → ℝ => eval v P) hbase
  dsimp only
  rw [hPeval,hbase]
  convert hh using 1 <;> ring

end
end Submission.Obl.k4_profile_adapted_degree_reduction.OriginalPotentialCores
