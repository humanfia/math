import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.SimpleSheetExtensions
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.QuarterCoreRows

/-!
# First-jet extensions on the actual safe native cores

The original quadratic's simple sheet is translated and scaled in its BASE variables.
Its true polynomial equation, hidden derivative and real restriction manufacture all
regularity and fixed-degree extensions; no branch or rational-presentation oracle remains.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MvPolynomial Set Metric
open Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling
open Submission.Obl.k4_paired_sheet_discrepancy_matching.Pairing

noncomputable section

def complexCoreBase (c : Base) (r : ℝ) (z : ComplexBase) : ComplexBase :=
  emb c + ((4 * r : ℝ) : ℂ) • z

def complexCoreSheet (Q : Poly) (c : Base) (r σ : ℝ) (z : ComplexBase) : ℂ :=
  simpleSheet Q σ (complexCoreBase c r z)

def realCoreSheet (Q : Poly) (c : Base) (r σ : ℝ) (x : Base) : ℝ :=
  (simpleSheet Q σ (emb (c + (4 * r) • x))).re

theorem complexCoreBase_emb (c x : Base) (r : ℝ) :
    complexCoreBase c r (emb x) = emb (c + (4 * r) • x) := by
  ext i
  change (c i : ℂ) + ((4 * r : ℝ) : ℂ) * (x i : ℂ) =
    ((c i + (4 * r) * x i : ℝ) : ℂ)
  push_cast
  rfl

theorem complexCoreBase_mem (c : Base) {r : ℝ} (hr : 0 < r)
    {z : ComplexBase} (hz : z ∈ ball (0 : ComplexBase) 4) :
    complexCoreBase c r z ∈ ball (emb c) (8 * (2 * r)) := by
  have hz' : ‖z‖ < 4 := by simpa only [mem_ball, dist_zero_right] using hz
  rw [mem_ball, dist_eq_norm]
  have heq : complexCoreBase c r z - emb c = ((4 * r : ℝ) : ℂ) • z := by
    unfold complexCoreBase
    abel
  rw [heq, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 4 * r)]
  nlinarith

set_option maxHeartbeats 800000 in
/-- The actual safe complex core supplies a simple polynomial branch of every smooth order. -/
theorem complexCoreSheet_spec (Q : Poly) (hQ : Q.totalDegree ≤ 2)
    (c : Base) {r σ : ℝ} (hr : 0 < r) (hσ : σ ^ 2 = 1)
    (hpos : DiscPosOn Q c (2 * r)) :
    let Qc := (corePolynomial Q (fun i => c i) (4 * r)).map (algebraMap ℝ ℂ)
    ContDiffOn ℂ ⊤ (complexCoreSheet Q c r σ) (ball 0 4) ∧
      ∀ z ∈ ball (0 : ComplexBase) 4,
        eval (Fin.snoc (fun i => z i) (complexCoreSheet Q c r σ z)) Qc = 0 ∧
        eval (Fin.snoc (fun i => z i) (complexCoreSheet Q c r σ z))
          (pderiv (3 : Fin 4) Qc) ≠ 0 := by
  dsimp only
  obtain ⟨hDiff, hRoot, hReal⟩ := simpleSheet_spec Q hQ σ hσ _ hpos
  have hcont : ContinuousOn (complexCoreSheet Q c r σ) (ball 0 4) :=
    hDiff.continuousOn.comp (by unfold complexCoreBase; fun_prop)
      (fun z hz => complexCoreBase_mem c hr hz)
  have hprop (z : ComplexBase) (hz : z ∈ ball (0 : ComplexBase) 4) :
      eval (Fin.snoc (fun i => z i) (complexCoreSheet Q c r σ z))
          ((corePolynomial Q (fun i => c i) (4 * r)).map (algebraMap ℝ ℂ)) = 0 ∧
        eval (Fin.snoc (fun i => z i) (complexCoreSheet Q c r σ z))
          (pderiv (3 : Fin 4)
            ((corePolynomial Q (fun i => c i) (4 * r)).map (algebraMap ℝ ℂ))) ≠ 0 := by
    have hh := hRoot (complexCoreBase c r z) (complexCoreBase_mem c hr hz)
    constructor
    · rw [map_corePolynomial, eval_corePolynomial]
      exact hh.1
    · rw [pderiv_map, pderiv_corePolynomial, map_corePolynomial, eval_corePolynomial]
      exact hh.2
  refine ⟨?_, hprop⟩
  apply Submission.Obl.k4_quadratic_sheet_continuation.contDiffOn_simple_polynomial_root
    isOpen_ball ((corePolynomial Q (fun i => c i) (4 * r)).map (algebraMap ℝ ℂ)) hcont
    (fun z hz => (hprop z hz).1) (fun z hz => (hprop z hz).2)

/-- The safe core's complex branch restricts to its actual original real simple sheet
throughout the full comparison ball of radius four. -/
theorem complexCoreSheet_real (Q : Poly) (hQ : Q.totalDegree ≤ 2)
    (c : Base) {r σ : ℝ} (hr : 0 < r) (hσ : σ ^ 2 = 1)
    (hpos : DiscPosOn Q c (2 * r)) (x : Base) (hx : x ∈ ball (0 : Base) 4) :
    complexCoreSheet Q c r σ (WithLp.toLp 2 (fun i => (x i : ℂ))) =
      (realCoreSheet Q c r σ x : ℂ) := by
  obtain ⟨-, -, hReal⟩ := simpleSheet_spec Q hQ σ hσ _ hpos
  have hxC : emb x ∈ ball (0 : ComplexBase) 4 := by
    simpa only [mem_ball, dist_zero_right, norm_emb] using hx
  have hmem := complexCoreBase_mem c hr hxC
  rw [complexCoreBase_emb] at hmem
  have him := hReal (c + (4 * r) • x) hmem
  change simpleSheet Q σ (complexCoreBase c r (emb x)) = _
  rw [complexCoreBase_emb]
  apply Complex.ext
  · rfl
  · simpa only [Complex.ofReal_im] using him

/-- The ACTUAL native core root itself has an algebraic real extension of degree two. -/
theorem realCoreSheet_extension (Q : Poly) (hQ : Q.totalDegree ≤ 2)
    (c : Base) {r σ : ℝ} (hr : 0 < r) (hσ : σ ^ 2 = 1)
    (hpos : DiscPosOn Q c (2 * r)) : AlgebraicExtension 2 (realCoreSheet Q c r σ) := by
  let Qc := (corePolynomial Q (fun i => c i) (4 * r)).map (algebraMap ℝ ℂ)
  have hs := complexCoreSheet_spec Q hQ c hr hσ hpos
  dsimp only at hs
  have hne : Qc ≠ 0 := by
    intro hzero
    have hsimple := (hs.2 0 (by simp)).2
    change eval (Fin.snoc (fun i => (0 : ComplexBase) i) (complexCoreSheet Q c r σ 0))
      (pderiv (3 : Fin 4) Qc) ≠ 0 at hsimple
    simp [hzero] at hsimple
  have hdeg : Qc.totalDegree ≤ 2 :=
    (Submission.Lib.K4QuadraticSheetsReal.totalDegree_map_le' _ _).trans
      ((corePolynomial_degree _ _ _).trans hQ)
  exact ⟨complexCoreSheet Q c r σ, Qc, hne, hdeg, hs.1,
    fun z hz => (hs.2 z hz).1, fun x hx => complexCoreSheet_real Q hQ c hr hσ hpos x hx⟩

/-- Exact real root and nonzero hidden partial on the full native comparison ball. -/
theorem realCoreSheet_spec (Q : Poly) (hQ : Q.totalDegree ≤ 2)
    (c : Base) {r σ : ℝ} (hr : 0 < r) (hσ : σ ^ 2 = 1)
    (hpos : DiscPosOn Q c (2 * r)) (x : Base) (hx : x ∈ ball (0 : Base) 4) :
    let Qc := corePolynomial Q (fun i => c i) (4 * r)
    let ψ := realCoreSheet Q c r σ
    eval (Fin.snoc (fun i => x i) (ψ x)) Qc = 0 ∧
      eval (Fin.snoc (fun i => x i) (ψ x)) (pderiv (3 : Fin 4) Qc) ≠ 0 := by
  have hxC : emb x ∈ ball (0 : ComplexBase) 4 := by
    simpa only [mem_ball, dist_zero_right, norm_emb] using hx
  have hh := (complexCoreSheet_spec Q hQ c hr hσ hpos).2 (emb x) hxC
  dsimp only at hh
  have hReal : complexCoreSheet Q c r σ (emb x) = (realCoreSheet Q c r σ x : ℂ) :=
    complexCoreSheet_real Q hQ c hr hσ hpos x hx
  rw [hReal] at hh
  have hpoint : Fin.snoc (fun i => (emb x) i) (realCoreSheet Q c r σ x : ℂ) =
      (fun i : Fin 4 => (((Fin.snoc (fun j : Fin 3 => x j)
        (realCoreSheet Q c r σ x) : Fin 4 → ℝ) i) : ℂ)) := by
    ext i
    fin_cases i <;> rfl
  rw [hpoint, pderiv_map] at hh
  simp only [Submission.Lib.K4QuadraticSheetsReal.eval_map_real] at hh
  constructor
  · exact_mod_cast hh.1
  · exact_mod_cast hh.2

def coreSheetSignal (Q S : Poly) (c : Base) (r σ : ℝ) (x : Base) : ℝ :=
  eval (Fin.snoc (fun i => (c + (4 * r) • x) i) (realCoreSheet Q c r σ x)) S

/-- The fixed actual safe sheet and any quadratic test manufacture the value and FIRST-jet
extensions at degree578, including arbitrarily small or zero quadratic hidden coefficient. -/
theorem coreSheetSignal_first_extensions (Q : Poly) (hQ : Q.totalDegree ≤ 2)
    (c : Base) {r σ : ℝ} (hr : 0 < r) (hσ : σ ^ 2 = 1)
    (hpos : DiscPosOn Q c (2 * r)) (S : Poly) (hS : S.totalDegree ≤ 2)
    (lam : ℝ) (hlam : lam ≠ 0) :
    AlgebraicExtension 578 (fun x => coreSheetSignal Q S c r σ x / lam) ∧
      ∀ v : Base, AlgebraicExtension 578 (fun x => iteratedFDeriv ℝ 1
        (fun y => coreSheetSignal Q S c r σ y / lam) x (fun _ => v)) := by
  have hspec := complexCoreSheet_spec Q hQ c hr hσ hpos
  dsimp only at hspec
  have hQc : ((corePolynomial Q (fun i => c i) (4 * r)).map (algebraMap ℝ ℂ)).totalDegree ≤ 2 :=
    (Submission.Lib.K4QuadraticSheetsReal.totalDegree_map_le' _ _).trans
      ((corePolynomial_degree _ _ _).trans hQ)
  have hSc : (corePolynomial S (fun i => c i) (4 * r)).totalDegree ≤ 2 :=
    (corePolynomial_degree _ _ _).trans hS
  have hh := simple_polynomial_sheet_first_extensions
    ((corePolynomial Q (fun i => c i) (4 * r)).map (algebraMap ℝ ℂ)) hQc
    (complexCoreSheet Q c r σ) hspec.1 (fun z hz => (hspec.2 z hz).1)
    (fun z hz => (hspec.2 z hz).2) (realCoreSheet Q c r σ)
    (fun x hx => complexCoreSheet_real Q hQ c hr hσ hpos x hx)
    (corePolynomial S (fun i => c i) (4 * r)) hSc lam hlam
  have heq : (fun x : Base =>
      eval (Fin.snoc (fun i => x i) (realCoreSheet Q c r σ x))
        (corePolynomial S (fun i => c i) (4 * r)) / lam) =
      (fun x => coreSheetSignal Q S c r σ x / lam) := by
    funext x
    rw [eval_corePolynomial]
    rfl
  rw [heq] at hh
  exact hh

/-- The exact `quarterNativeSignal` used by the original prepared sources has the needed
first-jet extension. The safe-core premise is supplied by the actual discriminant menu. -/
theorem quarterNativeSignal_first_extensions {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (hQ : (p.test b).totalDegree ≤ 2) (B : ℝ) (c : Base) {r σ : ℝ}
    (hr : 0 < r) (hσ : σ ^ 2 = 1)
    (hpos : DiscPosOn (unitNativeTest p b B (p.test b)) c (2 * r))
    (S : Poly) (hS : S.totalDegree ≤ 2) (lam : ℝ) (hlam : lam ≠ 0) :
    AlgebraicExtension 578 (fun x => quarterNativeSignal p b B σ S c r x / lam) ∧
      ∀ v : Base, AlgebraicExtension 578 (fun x => iteratedFDeriv ℝ 1
        (fun y => quarterNativeSignal p b B σ S c r y / lam) x (fun _ => v)) := by
  exact coreSheetSignal_first_extensions (unitNativeTest p b B (p.test b))
    ((unitNativeTest_degree _ _ _ _).trans hQ) c hr hσ hpos (unitNativeTest p b 1 S)
    ((unitNativeTest_degree _ _ _ _).trans hS) lam hlam

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
