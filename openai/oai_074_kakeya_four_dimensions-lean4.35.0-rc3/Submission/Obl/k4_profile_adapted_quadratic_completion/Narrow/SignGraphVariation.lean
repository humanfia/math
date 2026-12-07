import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.SignGraphFibers

/-!
Two bounded polynomial heights on one actual sign-controlled graph control
the length of their transverse region. The estimate integrates BOTH height
derivatives; the chosen graph need not be a level set of either height.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow

open MeasureTheory Set MvPolynomial

noncomputable section

/-- A uniform two-height length estimate. In the application the separation
comes from `Q_w R_x - R_w Q_x = Q_w r' - R_w q'`; the arbitrary derivative
of the selected hidden coordinate cancels exactly. -/
theorem uniform_sign_graph_two_height_length (m d D : ℕ) :
    ∃ M : ℕ, 0 < M ∧
      ∀ (P : Fin m → MvPolynomial (Fin 3) ℝ) (B : Set (Fin m → SignType))
        (domain : Set ℝ) (ψ : ℝ → ℝ) (Q R : MvPolynomial (Fin 3) ℝ),
      (∀ i, (P i).totalDegree ≤ d) → Q.totalDegree ≤ D → R.totalDegree ≤ D →
      (∀ z : ThreeSpace,
        (fun i => SignType.sign (eval (fun j => z j) (P i))) ∈ B ↔
          z 2 = 0 ∧ z 0 ∈ domain ∧ z 1 = ψ (z 0)) →
      ∀ (S : Set ℝ), MeasurableSet S → S ⊆ domain →
      (∀ x ∈ S, ContDiffAt ℝ 1 (graphHeight Q ψ) x) →
      (∀ x ∈ S, ContDiffAt ℝ 1 (graphHeight R ψ) x) →
      ∀ (eQ eR U V G : ℝ), 0 ≤ U → 0 ≤ V →
      (∀ x ∈ S, |graphHeight Q ψ x| ≤ eQ) →
      (∀ x ∈ S, |graphHeight R ψ x| ≤ eR) →
      (∀ x ∈ S, G ≤ U * |deriv (graphHeight R ψ) x| +
        V * |deriv (graphHeight Q ψ) x|) →
      ENNReal.ofReal G * volume S ≤
        ENNReal.ofReal U * ((M : ENNReal) * ENNReal.ofReal (2 * eR)) +
        ENNReal.ofReal V * ((M : ENNReal) * ENNReal.ofReal (2 * eQ)) := by
  obtain ⟨M, hM, hbound⟩ := uniform_regular_sign_graph_fibers m d D
  refine ⟨M, hM, ?_⟩
  intro P B domain ψ Q R hP hQ hR hgraph S hS hsub hC1Q hC1R eQ eR U V G hU hV
    hsmallQ hsmallR hsep
  have hdQ (x : ℝ) (hx : x ∈ S) :
      HasDerivAt (graphHeight Q ψ) (deriv (graphHeight Q ψ) x) x :=
    ((hC1Q x hx).differentiableAt (by norm_num)).hasDerivAt
  have hdR (x : ℝ) (hx : x ∈ S) :
      HasDerivAt (graphHeight R ψ) (deriv (graphHeight R ψ) x) x :=
    ((hC1R x hx).differentiableAt (by norm_num)).hasDerivAt
  have hvarQ : (∫⁻ x in S, ENNReal.ofReal |deriv (graphHeight Q ψ) x|) ≤
      (M : ENNReal) * ENNReal.ofReal (2 * eQ) := by
    have h := lintegral_deriv_le_of_regular_fibers S hS (graphHeight Q ψ)
      (deriv (graphHeight Q ψ)) (measurable_deriv _) hdQ hC1Q (-eQ) eQ
      (fun x hx => abs_le.mp (hsmallQ x hx)) M
      (fun y _ => hbound P B domain ψ Q hP hQ hgraph S _ hsub hC1Q hdQ y)
    simpa only [show eQ - -eQ = 2 * eQ by ring] using h
  have hvarR : (∫⁻ x in S, ENNReal.ofReal |deriv (graphHeight R ψ) x|) ≤
      (M : ENNReal) * ENNReal.ofReal (2 * eR) := by
    have h := lintegral_deriv_le_of_regular_fibers S hS (graphHeight R ψ)
      (deriv (graphHeight R ψ)) (measurable_deriv _) hdR hC1R (-eR) eR
      (fun x hx => abs_le.mp (hsmallR x hx)) M
      (fun y _ => hbound P B domain ψ R hP hR hgraph S _ hsub hC1R hdR y)
    simpa only [show eR - -eR = 2 * eR by ring] using h
  calc
    ENNReal.ofReal G * volume S ≤ ∫⁻ x in S,
        ENNReal.ofReal U * ENNReal.ofReal |deriv (graphHeight R ψ) x| +
        ENNReal.ofReal V * ENNReal.ofReal |deriv (graphHeight Q ψ) x| := by
      rw [← setLIntegral_const S]
      apply setLIntegral_mono' hS
      intro x hx
      have h := ENNReal.ofReal_le_ofReal (hsep x hx)
      simpa only [ENNReal.ofReal_add (mul_nonneg hU (abs_nonneg _))
        (mul_nonneg hV (abs_nonneg _)), ENNReal.ofReal_mul hU,
        ENNReal.ofReal_mul hV] using h
    _ = ENNReal.ofReal U * (∫⁻ x in S, ENNReal.ofReal |deriv (graphHeight R ψ) x|) +
        ENNReal.ofReal V * (∫⁻ x in S, ENNReal.ofReal |deriv (graphHeight Q ψ) x|) := by
      rw [lintegral_add_left ((measurable_deriv _).abs.ennreal_ofReal.const_mul _),
        lintegral_const_mul _ (measurable_deriv _).abs.ennreal_ofReal,
        lintegral_const_mul _ (measurable_deriv _).abs.ennreal_ofReal]
    _ ≤ _ := by
      gcongr

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
