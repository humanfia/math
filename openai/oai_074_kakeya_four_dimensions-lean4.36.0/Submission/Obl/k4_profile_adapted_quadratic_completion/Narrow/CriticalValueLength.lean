import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.HeightSignChoice
import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.CriticalChain

/-!
A coefficient-uniform critical VALUE estimate. The region may contain
arbitrary singular components. Reverse height selection and regular-fiber
area control the variation of the two visible coordinates and the second
polynomial height, without a short-path or global curvature assumption.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow

open MeasureTheory Set MvPolynomial

noncomputable section

theorem uniform_critical_value_length (m d D : ℕ) :
    ∃ M : ℕ, 0 < M ∧
      ∀ (P : Fin m → MvPolynomial (Fin 3) ℝ) (B : Set (Fin m → SignType))
        (Q R : MvPolynomial (Fin 3) ℝ),
      (∀ i, (P i).totalDegree ≤ d) → Q.totalDegree ≤ D → R.totalDegree ≤ D →
      ∀ a₀ b₀ a₁ b₁ ε H A : ℝ, 0 ≤ H → 0 ≤ A →
      (∀ z : ThreeSpace,
        (fun i => SignType.sign (eval (fun j => z j) (P i))) ∈ B →
        z 0 ∈ Icc a₀ b₀ ∧ z 1 ∈ Icc a₁ b₁ ∧ |eval (fun j => z j) R| ≤ ε ∧
        eval (fun j => z j) (pderiv 2 R) ≠ 0 ∧
        |eval (fun j => z j) (pderiv 2 Q)| ≤ A * |eval (fun j => z j) (pderiv 2 R)| ∧
        ∀ i : Fin 2,
          |eval (fun j => z j) (pderiv 2 R) * eval (fun j => z j) (pderiv i.castSucc Q) -
            eval (fun j => z j) (pderiv 2 Q) * eval (fun j => z j) (pderiv i.castSucc R)| ≤
              H * |eval (fun j => z j) (pderiv 2 R)|) →
      volume {c : ℝ | ∃ z : ThreeSpace,
        (fun i => SignType.sign (eval (fun j => z j) (P i))) ∈ B ∧ eval (fun j => z j) Q = c} ≤
        ENNReal.ofReal H * ((M : ENNReal) * ENNReal.ofReal (b₀ - a₀) +
          (M : ENNReal) * ENNReal.ofReal (b₁ - a₁)) +
        ENNReal.ofReal A * ((M : ENNReal) * ENNReal.ofReal (2 * ε)) := by
  obtain ⟨C, hC, hchoice⟩ := bounded_height_sign_choice m d D
  obtain ⟨M, hM, hfib⟩ :=
    uniform_parametric_curve_regular_fibers C (max D 1 * C) (max D 1)
  refine ⟨M, hM, ?_⟩
  intro P B Q R hP hQ hR a₀ b₀ a₁ b₁ ε H A hH hA hconditions
  obtain ⟨ψ, S, tests, signs, htests, hS, hsub, hnull, hψ, hparam, hsel, hgraph⟩ :=
    hchoice P B Q hP hQ
  let domain : Set ℝ := {c | ∃ z : ThreeSpace,
    (fun i => SignType.sign (eval (fun j => z j) (P i))) ∈ B ∧ eval (fun j => z j) Q = c}
  have hdata (x : ℝ) (hx : x ∈ S) := hconditions (ψ x) (hsel x (hsub hx))
  have hvar (F : MvPolynomial (Fin 3) ℝ) (hF : F.totalDegree ≤ max D 1)
      (a b : ℝ) (hrange : MapsTo (curveHeight F ψ) S (Icc a b)) :
      (∫⁻ x in S, ENNReal.ofReal |deriv (curveHeight F ψ) x|) ≤
        (M : ENNReal) * ENNReal.ofReal (b - a) := by
    have hC1 (x : ℝ) (hx : x ∈ S) : ContDiffAt ℝ 1 (curveHeight F ψ) x :=
      contDiffAt_curveHeight F ψ x (hψ x hx)
    have hd (x : ℝ) (hx : x ∈ S) :
        HasDerivAt (curveHeight F ψ) (deriv (curveHeight F ψ) x) x :=
      ((hC1 x hx).differentiableAt (by norm_num)).hasDerivAt
    exact lintegral_deriv_le_of_regular_fibers S hS.measurableSet (curveHeight F ψ)
      (deriv (curveHeight F ψ)) (measurable_deriv _) hd hC1 a b hrange M
      (fun target _ => hfib tests signs domain ψ Q F htests hF hparam hgraph S _ hsub hC1 hd target)
  have hvar₀ : (∫⁻ x in S, ENNReal.ofReal |deriv (fun c => ψ c 0) x|) ≤
      (M : ENNReal) * ENNReal.ofReal (b₀ - a₀) := by
    have h := hvar (X 0) (by simp) a₀ b₀
      (fun x hx => by simpa only [curveHeight_X] using (hdata x hx).1)
    simpa only [curveHeight_X] using h
  have hvar₁ : (∫⁻ x in S, ENNReal.ofReal |deriv (fun c => ψ c 1) x|) ≤
      (M : ENNReal) * ENNReal.ofReal (b₁ - a₁) := by
    have h := hvar (X 1) (by simp) a₁ b₁
      (fun x hx => by simpa only [curveHeight_X] using (hdata x hx).2.1)
    simpa only [curveHeight_X] using h
  have hvarR : (∫⁻ x in S, ENNReal.ofReal |deriv (curveHeight R ψ) x|) ≤
      (M : ENNReal) * ENNReal.ofReal (2 * ε) := by
    have h := hvar R (hR.trans (le_max_left _ _)) (-ε) ε
      (fun x hx => abs_le.mp (hdata x hx).2.2.1)
    simpa only [show ε - -ε = 2 * ε by ring] using h
  have hsep (x : ℝ) (hx : x ∈ S) :
      1 ≤ H * (|deriv (fun c => ψ c 0) x| + |deriv (fun c => ψ c 1) x|) +
        A * |deriv (curveHeight R ψ) x| := by
    have hψD := (hψ x hx).differentiableAt (by norm_num)
    have hqD := hasDerivAt_curveHeight Q ψ x hψD
    have hrD := hasDerivAt_curveHeight R ψ x hψD
    have heq : curveHeight Q ψ =ᶠ[nhds x] (fun c : ℝ => c) :=
      Filter.eventually_of_mem (hS.mem_nhds hx) fun c hc => hparam c (hsub hc)
    have hqOne : HasDerivAt (curveHeight Q ψ) 1 x :=
      (hasDerivAt_id x).congr_of_eventuallyEq heq
    exact inverse_height_chain_bound
      (fun i => eval (fun j => ψ x j) (pderiv i Q))
      (fun i => eval (fun j => ψ x j) (pderiv i R))
      (fun i => deriv (fun c => ψ c i) x) (deriv (curveHeight R ψ) x) H A hH hA
      (hqD.unique hqOne) hrD.deriv.symm (hdata x hx).2.2.2.1
      (hdata x hx).2.2.2.2.1 ((hdata x hx).2.2.2.2.2 0) ((hdata x hx).2.2.2.2.2 1)
  have hm₀ : Measurable (fun x => ENNReal.ofReal |deriv (fun c => ψ c 0) x|) :=
    (measurable_deriv _).abs.ennreal_ofReal
  have hm₁ : Measurable (fun x => ENNReal.ofReal |deriv (fun c => ψ c 1) x|) :=
    (measurable_deriv _).abs.ennreal_ofReal
  have hmR : Measurable (fun x => ENNReal.ofReal |deriv (curveHeight R ψ) x|) :=
    (measurable_deriv _).abs.ennreal_ofReal
  have hmAdd : Measurable (fun x => ENNReal.ofReal |deriv (fun c => ψ c 0) x| +
      ENNReal.ofReal |deriv (fun c => ψ c 1) x|) := hm₀.add hm₁
  have hlen : volume S ≤
      ENNReal.ofReal H * ((M : ENNReal) * ENNReal.ofReal (b₀ - a₀) +
        (M : ENNReal) * ENNReal.ofReal (b₁ - a₁)) +
      ENNReal.ofReal A * ((M : ENNReal) * ENNReal.ofReal (2 * ε)) := by
    calc
      volume S = ∫⁻ _ in S, (1 : ENNReal) := by simp
      _ ≤ ∫⁻ x in S, ENNReal.ofReal H *
          (ENNReal.ofReal |deriv (fun c => ψ c 0) x| +
            ENNReal.ofReal |deriv (fun c => ψ c 1) x|) +
          ENNReal.ofReal A * ENNReal.ofReal |deriv (curveHeight R ψ) x| := by
        apply setLIntegral_mono' hS.measurableSet
        intro x hx
        have h := ENNReal.ofReal_le_ofReal (hsep x hx)
        simpa only [ENNReal.ofReal_one,
          ENNReal.ofReal_add (mul_nonneg hH (add_nonneg (abs_nonneg _) (abs_nonneg _)))
            (mul_nonneg hA (abs_nonneg _)), ENNReal.ofReal_mul hH, ENNReal.ofReal_mul hA,
          ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)] using h
      _ = ENNReal.ofReal H * ((∫⁻ x in S, ENNReal.ofReal |deriv (fun c => ψ c 0) x|) +
          ∫⁻ x in S, ENNReal.ofReal |deriv (fun c => ψ c 1) x|) +
          ENNReal.ofReal A * (∫⁻ x in S, ENNReal.ofReal |deriv (curveHeight R ψ) x|) := by
        rw [lintegral_add_right _ (hmR.const_mul _)]
        congr 1
        · rw [lintegral_const_mul _ hmAdd, lintegral_add_left hm₀]
        · exact lintegral_const_mul _ hmR
      _ ≤ _ := by gcongr
  have hvol : volume domain ≤ volume S := by
    calc
      volume domain ≤ volume (S ∪ (domain \ S)) := by
        apply measure_mono
        intro x hx
        by_cases h : x ∈ S
        · exact Or.inl h
        · exact Or.inr ⟨hx, h⟩
      _ ≤ volume S + volume (domain \ S) := measure_union_le _ _
      _ = volume S := by rw [hnull, add_zero]
  exact hvol.trans hlen

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
