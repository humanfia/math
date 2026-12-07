import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.NativeCoreJets

/-! A base-polynomial shift of a quadratic sheet signal stays in the same
quadratic function field. Its first-jet relation degree depends only on the
base-polynomial degree, and is fixed before the norming exponent. -/

namespace Submission.Obl.k4_profile_adapted_degree_reduction.PolynomialSheetJets

open MvPolynomial Set Metric
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
open Submission.Obl.k4_physical_parent_potential_candidates.Analytic
  (HasRealExtension presentation_of_simple_quadratic_branch
    quadratic_residual_rational_presentation hasRealExtension_rational_directional_jet)

noncomputable section
set_option autoImplicit false

/-- Polynomial shifts of an actual quadratic residual have uniformly bounded
algebraic extensions for every constant-direction derivative. -/
theorem shifted_quadratic_branch_jet
    (B C₀ : MvPolynomial (Fin 3) ℂ) (hB : B.totalDegree ≤ 2) (hC : C₀.totalDegree ≤ 2)
    (a : ℂ) (F : ComplexBase → ℂ) (hF : ContDiffOn ℂ ⊤ F (ball 0 4))
    (hroot : ∀ z ∈ ball (0 : ComplexBase) 4,
      eval (fun i => z i) C₀+eval (fun i => z i) B*F z+a*(F z)^2=0)
    (hsimple : ∀ z ∈ ball (0 : ComplexBase) 4, eval (fun i => z i) B+2*a*F z ≠ 0)
    (f : Base → ℝ)
    (hreal : ∀ x ∈ ball (0 : Base) 4, F (Submission.Obl.k4_physical_parent_potential_candidates.Analytic.DenseJet.realSlice x) = (f x : ℂ))
    (S : Poly) (hS : S.totalDegree ≤ 2) (P : MvPolynomial (Fin 3) ℝ)
    {q : ℕ} (hP : P.totalDegree ≤ q) (lam : ℝ) (hlam : lam ≠ 0)
    (v : Base) (k : ℕ) :
    HasRealExtension (8*(3^k*(24+q))+2)
      (fun x => iteratedFDeriv ℝ k
        (fun y => eval (Fin.snoc (fun i => y i) (f y)) S/lam-
          eval (fun i => y i) P/lam) x (fun _ => v)) := by
  obtain ⟨Δ,U,V,W,hΔne,hWne,hΔ,hU,hV,hW,hdata⟩ :=
    presentation_of_simple_quadratic_branch 2 B C₀ hB hC a (ball 0 4) (by simp) F hroot hsimple
  let s : ComplexBase → ℂ := fun z => eval (fun i => z i) B+2*a*F z
  have hBsm : ContDiffOn ℂ ⊤ (fun z : ComplexBase => eval (fun i => z i) B) (ball 0 4) := by
    apply Submission.Obl.k4_quadratic_sheet_continuation.contDiffOn_polynomial_eval
    intro i
    fun_prop
  have hs : DifferentiableOn ℂ s (ball 0 4) :=
    (hBsm.add ((contDiffOn_const : ContDiffOn ℂ ⊤ (fun _ : ComplexBase => 2*a)
      (ball 0 4)).mul hF)).differentiableOn (by simp)
  obtain ⟨UQ,VQ,WQ,Q,hUQ,hVQ,hWQ,hWQne,hQ,hQreal,hrepQ,_⟩ :=
    quadratic_residual_rational_presentation 6 (by norm_num) Δ U V W hΔ hU hV hW hWne
      s F hF (fun z hz => (hdata z hz).1) (fun z hz => (hdata z hz).2.1)
      f hreal S hS lam hlam
  let PC := P.map (algebraMap ℝ ℂ)
  let Pn : MvPolynomial (Fin 3) ℂ := C ((lam : ℂ)⁻¹)*PC
  let Qn : ComplexBase → ℂ := fun z => Q z-eval (fun i => z i) Pn
  let Un := UQ-WQ*Pn
  have hPC : PC.totalDegree ≤ q :=
    (Submission.Lib.K4QuadraticSheetsReal.totalDegree_map_le' _ _).trans hP
  have hPn : Pn.totalDegree ≤ q := by
    exact (totalDegree_mul _ _).trans (by simpa only [Pn,totalDegree_C,zero_add] using hPC)
  have hUn : Un.totalDegree ≤ 24+q := by
    apply (totalDegree_sub _ _).trans
    exact max_le (hUQ.trans (by omega))
      ((totalDegree_mul _ _).trans ((add_le_add hWQ hPn).trans (by omega)))
  have hQn : ContDiffOn ℂ ⊤ Qn (ball 0 4) := by
    apply hQ.sub
    apply Submission.Obl.k4_quadratic_sheet_continuation.contDiffOn_polynomial_eval
    intro i
    fun_prop
  have hrep : ∀ z ∈ ball (0 : ComplexBase) 4,
      eval (fun i => z i) WQ*Qn z =
        eval (fun i => z i) Un+eval (fun i => z i) VQ*s z := by
    intro z hz
    simp only [Qn,Un,map_sub,map_mul]
    linear_combination hrepQ z hz
  have hQnreal : ∀ x ∈ ball (0 : Base) 4, Qn (Submission.Obl.k4_physical_parent_potential_candidates.Analytic.DenseJet.realSlice x) =
      ((eval (Fin.snoc (fun i => x i) (f x)) S/lam-eval (fun i => x i) P/lam : ℝ) : ℂ) := by
    intro x hx
    dsimp [Qn,Pn,PC]
    rw [hQreal x hx]
    change ((eval (Fin.snoc (fun i => x i) (f x)) S/lam : ℝ) : ℂ)-
      eval (fun i => (x i : ℂ)) (C ((lam : ℂ)⁻¹)*P.map (algebraMap ℝ ℂ)) = _
    simp only [map_mul,eval_C,Submission.Lib.K4QuadraticSheetsReal.eval_map_real,
      Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_inv,div_eq_mul_inv]
    ring
  exact hasRealExtension_rational_directional_jet (24+q) Δ Un VQ WQ
    (hΔ.trans (by omega)) hUn (hVQ.trans (by omega)) (hWQ.trans (by omega)) hΔne hWQne
    s Qn hs hQn (fun z hz => (hdata z hz).1) hrep _ hQnreal v k

/-- The actual safe native core and a base-polynomial correction supply
all directional jets, including arbitrarily small hidden quadratic coefficient. -/
theorem core_shift_jet (Q S : Poly) (hQ : Q.totalDegree ≤ 2) (hS : S.totalDegree ≤ 2)
    (c : Base) {r σ : ℝ} (hr : 0 < r) (hσ : σ^2=1)
    (hpos : Submission.Obl.k4_paired_sheet_discrepancy_matching.Pairing.DiscPosOn Q c (2*r))
    (P : MvPolynomial (Fin 3) ℝ) {q : ℕ} (hP : P.totalDegree ≤ q)
    (lam : ℝ) (hlam : lam ≠ 0) (v : Base) (k : ℕ) :
    HasRealExtension (8*(3^k*(24+q))+2)
      (fun x => iteratedFDeriv ℝ k
        (fun y => coreSheetSignal Q S c r σ y/lam-eval (fun i => y i) P/lam)
          x (fun _ => v)) := by
  let Qc := (Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling.corePolynomial
    Q (fun i => c i) (4*r)).map (algebraMap ℝ ℂ)
  let Sc := Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling.corePolynomial
    S (fun i => c i) (4*r)
  have hQc : Qc.totalDegree ≤ 2 :=
    (Submission.Lib.K4QuadraticSheetsReal.totalDegree_map_le' _ _).trans
      ((Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling.corePolynomial_degree
        _ _ _).trans hQ)
  have hSc : Sc.totalDegree ≤ 2 :=
    (Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling.corePolynomial_degree
      _ _ _).trans hS
  let B := Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling.zeroHidden (pderiv (3 : Fin 4) Qc)
  let C₀ := Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling.zeroHidden Qc
  have hB : B.totalDegree ≤ 2 :=
    (Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling.zeroHidden_degree _).trans
      ((Submission.Lib.K4QuadraticSheets.totalDegree_pderiv_le' Qc _ (d := 1) hQc).trans
        (by norm_num))
  have hC : C₀.totalDegree ≤ 2 := (Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling.zeroHidden_degree _).trans hQc
  have hs := complexCoreSheet_spec Q hQ c hr hσ hpos
  dsimp only at hs
  have hh := shifted_quadratic_branch_jet B C₀ hB hC (Submission.Lib.K4QuadraticSheets.qc Qc/2)
    (complexCoreSheet Q c r σ) hs.1 ?_ ?_ (realCoreSheet Q c r σ)
    (fun x hx => complexCoreSheet_real Q hQ c hr hσ hpos x hx) Sc hSc P hP lam hlam v k
  · have heq : (fun y : Base => eval (Fin.snoc (fun i => y i) (realCoreSheet Q c r σ y)) Sc/lam-
        eval (fun i => y i) P/lam) =
        (fun y => coreSheetSignal Q S c r σ y/lam-eval (fun i => y i) P/lam) := by
      funext y
      rw [Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling.eval_corePolynomial]
      rfl
    rw [heq] at hh
    exact hh
  · intro z hz
    dsimp only [B,C₀]
    rw [Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling.eval_zeroHidden,Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling.eval_zeroHidden]
    have hv := Submission.Lib.K4QuadraticSheets.eval_snoc_quadratic Qc hQc
      (fun i => z i) (complexCoreSheet Q c r σ z)
    change eval (Fin.snoc (fun i => z i) (complexCoreSheet Q c r σ z)) Qc =
      eval (Fin.snoc (fun i => z i) 0) Qc+
        eval (Fin.snoc (fun i => z i) 0) (pderiv (3 : Fin 4) Qc)*complexCoreSheet Q c r σ z+
          Submission.Lib.K4QuadraticSheets.qc Qc/2*(complexCoreSheet Q c r σ z)^2 at hv
    exact hv.symm.trans (hs.2 z hz).1
  · intro z hz
    dsimp only [B]
    rw [Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling.eval_zeroHidden]
    have hd := Submission.Lib.K4QuadraticSheets.eval_snoc_pderiv Qc hQc
      (fun i => z i) (complexCoreSheet Q c r σ z)
    change eval (Fin.snoc (fun i => z i) (complexCoreSheet Q c r σ z)) (pderiv (3 : Fin 4) Qc) =
      eval (Fin.snoc (fun i => z i) 0) (pderiv (3 : Fin 4) Qc)+
        Submission.Lib.K4QuadraticSheets.qc Qc*complexCoreSheet Q c r σ z at hd
    have he : 2*(Submission.Lib.K4QuadraticSheets.qc Qc/2)=Submission.Lib.K4QuadraticSheets.qc Qc := by ring
    rw [he,← hd]
    exact (hs.2 z hz).2

/-- One relation-degree threshold suffices for the value and all first
partials of a shifted potential, before the norming exponent is chosen. -/
theorem core_shift_first_extensions (Q S : Poly) (hQ : Q.totalDegree ≤ 2) (hS : S.totalDegree ≤ 2)
    (c : Base) {r σ : ℝ} (hr : 0 < r) (hσ : σ^2=1)
    (hpos : Submission.Obl.k4_paired_sheet_discrepancy_matching.Pairing.DiscPosOn Q c (2*r))
    (P : MvPolynomial (Fin 3) ℝ) {q : ℕ} (hP : P.totalDegree ≤ q)
    (lam : ℝ) (hlam : lam ≠ 0) :
    AlgebraicExtension (24*(24+q)+2)
      (fun y => coreSheetSignal Q S c r σ y/lam-eval (fun i => y i) P/lam) ∧
    ∀ v : Base, AlgebraicExtension (24*(24+q)+2)
      (fun x => iteratedFDeriv ℝ 1
        (fun y => coreSheetSignal Q S c r σ y/lam-eval (fun i => y i) P/lam)
          x (fun _ => v)) := by
  constructor
  · change HasRealExtension (24*(24+q)+2)
      (fun y => coreSheetSignal Q S c r σ y/lam-eval (fun i => y i) P/lam)
    have hh := (core_shift_jet Q S hQ hS c hr hσ hpos P hP lam hlam 0 0).mono_degree
      (show 8*(3^0*(24+q))+2 ≤ 24*(24+q)+2 by omega)
    simpa only [iteratedFDeriv_zero_apply] using hh
  · intro v
    change HasRealExtension (24*(24+q)+2) _
    convert core_shift_jet Q S hQ hS c hr hσ hpos P hP lam hlam v 1 using 1 <;> congr 1 <;> omega

end
end Submission.Obl.k4_profile_adapted_degree_reduction.PolynomialSheetJets
