import Submission.Obl.k4_scalar_candidate_original_return.MeshPolicy
import Submission.Obl.k4_scalar_candidate_original_return.CoordinateFormat

set_option autoImplicit false

namespace Submission.Obl.k4_scalar_candidate_original_return

open MeasureTheory Set MvPolynomial
open Submission.Lib.K4MeshListRecovery

noncomputable section

/-- Polynomial base features may use distinct mesh widths; the last tag is
always the original terminal hidden bin. -/
def polynomialObserverTag {m : ℕ} (q : Fin m → MvPolynomial (Fin 2) ℝ)
    (width : Fin m → ℝ) (z : Base × ℤ) : Fin (m + 1) → ℤ :=
  Fin.snoc (fun i => ⌊MvPolynomial.eval z.1 (q i) / width i⌋) z.2

def polynomialObserverCode {m : ℕ} (q : Fin m → MvPolynomial (Fin 2) ℝ)
    (width : Fin m → ℝ) (F : Finset (Fin (m + 1) → ℤ)) (z : Base × ℤ) : Option F :=
  finiteObservedCode F (polynomialObserverTag q width) z

lemma measurable_polynomialObserverTag {m : ℕ}
    (q : Fin m → MvPolynomial (Fin 2) ℝ) (width : Fin m → ℝ) :
    Measurable (polynomialObserverTag q width) := by
  apply Measurable.of_eval
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [polynomialObserverTag, Fin.snoc_last] using measurable_snd
  · simp only [polynomialObserverTag, Fin.snoc_castSucc]
    have hm : Measurable (fun z : Base × ℤ => MvPolynomial.eval z.1 (q j)) :=
      (MvPolynomial.continuous_eval (q j)).measurable.comp measurable_fst
    fun_prop

lemma polynomialObserverCode_fiber {m : ℕ}
    (q : Fin m → MvPolynomial (Fin 2) ℝ) (width : Fin m → ℝ)
    (F : Finset (Fin (m + 1) → ℤ)) (c : Option F) :
    MeasurableSet {z | polynomialObserverCode q width F z = c} :=
  measurableSet_finiteObservedCode F (polynomialObserverTag q width)
    (fun c => (measurableSet_singleton c).preimage
      (measurable_polynomialObserverTag q width)) c

/-- Any set of entries in a finite polynomial observer lookup has uniform
format in the original incidence coordinates. The overflow entry is included. -/
theorem polynomialObserverCode_format {m E : ℕ}
    (q : Fin m → MvPolynomial (Fin 2) ℝ) (hq : ∀ i, (q i).totalDegree ≤ E)
    (width : Fin m → ℝ) (δ : ℝ) (F : Finset (Fin (m + 1) → ℤ))
    (S : Set (Option F)) (z : ℕ) :
    Format 6 (2 * (m + 1 : ℕ) * (F.card : ℝ) + 1) (max (E * 2) 3)
      {w | polynomialObserverCode q width F
        (originalObservation δ ((z, fun e : Fin 5 => w e.castSucc), w 5)) ∈ S} := by
  let base : Fin 2 → MvPolynomial (Fin 6) ℝ :=
    ![k4_scalar_true_atlas_terminal_lists.timePolynomial,
      k4_scalar_true_atlas_terminal_lists.spatialPolynomial]
  have hb (i : Fin 2) : (base i).totalDegree ≤ 2 := by
    fin_cases i
    · exact k4_scalar_true_atlas_terminal_lists.timePolynomial_degree.trans (by omega)
    · exact k4_scalar_true_atlas_terminal_lists.spatialPolynomial_degree
  let P : Fin (m + 1) → MvPolynomial (Fin 6) ℝ :=
    Fin.snoc (fun i => MvPolynomial.aeval base (q i))
      k4_scalar_true_atlas_terminal_lists.hiddenPolynomial
  let widths : Fin (m + 1) → ℝ := Fin.snoc width δ
  have hP (i : Fin (m + 1)) : (P i).totalDegree ≤ max (E * 2) 3 := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [P, Fin.snoc_last] using
        k4_scalar_true_atlas_terminal_lists.hiddenPolynomial_degree.trans (le_max_right _ _)
    · simp only [P, Fin.snoc_castSucc]
      exact (substitution_degree (q j) base hb).trans
        ((Nat.mul_le_mul_right 2 (hq j)).trans (le_max_left _ _))
  have heval (w : Fin 6 → ℝ) : (fun i => MvPolynomial.eval w (base i)) =
      (originalObservation δ ((z, fun e : Fin 5 => w e.castSucc), w 5)).1 := by
    funext i
    fin_cases i <;> simp [base, originalObservation,
      k4_scalar_true_atlas_terminal_lists.timePolynomial,
      k4_scalar_true_atlas_terminal_lists.spatialPolynomial,
      y, k4_scalar_linear_critical_extremizers.Split.y]
  have htag : (fun w i => (⌊MvPolynomial.eval w (P i) / widths i⌋ : ℤ)) =
      fun w => polynomialObserverTag q width
        (originalObservation δ ((z, fun e : Fin 5 => w e.castSucc), w 5)) := by
    funext w i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [P, widths, polynomialObserverTag, originalObservation,
        k4_scalar_true_atlas_terminal_lists.hiddenPolynomial,
        x, k4_scalar_linear_critical_extremizers.Split.x]
    · simp only [P, widths, polynomialObserverTag, Fin.snoc_castSucc,
        k4_eligibility_sign_description.eval_aeval_real, heval]
  obtain ⟨d, hd, Q, hQ, rule, hrule⟩ := polynomial_mixed_mesh_lookup_format P hP widths F S
  have hcount : (d : ℝ) ≤ 2 * (m + 1 : ℕ) * (F.card : ℝ) + 1 := by
    have hd' : (d : ℝ) ≤ (2 * (m + 1) * F.card : ℕ) := hd
    push_cast at hd' ⊢
    linarith
  apply k4_scalar_true_atlas_terminal_lists.Format.of_bool_family
    (by
      have hnonneg : (0 : ℝ) ≤ 2 * (m + 1 : ℕ) * (F.card : ℝ) := by positivity
      linarith) hcount Q hQ rule
  intro w
  have h := hrule w
  rw [htag] at h
  change polynomialObserverCode q width F
    (originalObservation δ ((z, fun e : Fin 5 => w e.castSucc), w 5)) ∈ S ↔ _
  exact h

end

end Submission.Obl.k4_scalar_candidate_original_return
