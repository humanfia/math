import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.SignGraphFibers

/-!
Regular height fibers on a three-dimensional sign-controlled curve. A fixed
polynomial recovers its parameter, so isolation and multiplicity are counted
in the original THREE coordinates, without adjoining a fourth parameter.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow

open MeasureTheory Set MvPolynomial

noncomputable section

def curveHeight (H : MvPolynomial (Fin 3) ℝ) (ψ : ℝ → ThreeSpace) (x : ℝ) : ℝ :=
  eval (fun i => ψ x i) H

theorem uniform_parametric_curve_regular_fibers (m d D : ℕ) :
    ∃ M : ℕ, 0 < M ∧
      ∀ (P : Fin m → MvPolynomial (Fin 3) ℝ) (B : Set (Fin m → SignType))
        (domain : Set ℝ) (ψ : ℝ → ThreeSpace) (F H : MvPolynomial (Fin 3) ℝ),
      (∀ i, (P i).totalDegree ≤ d) → H.totalDegree ≤ D →
      (∀ x ∈ domain, curveHeight F ψ x = x) →
      (∀ z : ThreeSpace,
        (fun i => SignType.sign (eval (fun j => z j) (P i))) ∈ B ↔
          eval (fun j => z j) F ∈ domain ∧ ψ (eval (fun j => z j) F) = z) →
      ∀ (S : Set ℝ) (dH : ℝ → ℝ), S ⊆ domain →
      (∀ x ∈ S, ContDiffAt ℝ 1 (curveHeight H ψ) x) →
      (∀ x ∈ S, HasDerivAt (curveHeight H ψ) (dH x) x) →
      ∀ target : ℝ,
      {x : ℝ | x ∈ S ∧ curveHeight H ψ x = target ∧ dH x ≠ 0}.Finite ∧
      {x : ℝ | x ∈ S ∧ curveHeight H ψ x = target ∧ dH x ≠ 0}.ncard ≤ M := by
  classical
  obtain ⟨M, hM, hbound⟩ := Submission.k4_sign_set_isolated_bound (m + 1) (max d D)
  refine ⟨M, hM, ?_⟩
  intro P B domain ψ F H hP hH hparam hgraph S dH hS hC1 hderiv target
  let tests : Fin (m + 1) → MvPolynomial (Fin 3) ℝ := Fin.lastCases (H - C target) P
  let signs : Set (Fin (m + 1) → SignType) :=
    {σ | (fun i : Fin m => σ i.castSucc) ∈ B ∧ σ (Fin.last m) = 0}
  let T : Set ThreeSpace :=
    {z | (fun i => SignType.sign (eval (fun j => z j) (P i))) ∈ B ∧
      eval (fun j => z j) H = target}
  have htests (i : Fin (m + 1)) : (tests i).totalDegree ≤ max d D := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [tests, Fin.lastCases_last]
      exact (totalDegree_sub _ _).trans
        (max_le (hH.trans (le_max_right d D)) (by simp))
    · simp only [tests, Fin.lastCases_castSucc]
      exact (hP j).trans (le_max_left d D)
  have hdescription :
      T = {z | (fun i => SignType.sign (eval (fun j => z j) (tests i))) ∈ signs} := by
    ext z
    change (_ ∈ B ∧ eval (fun j => z j) H = target) ↔
      (fun i : Fin m => SignType.sign (eval (fun j => z j) (tests i.castSucc))) ∈ B ∧
        SignType.sign (eval (fun j => z j) (tests (Fin.last m))) = 0
    simp only [tests, Fin.lastCases_castSucc, Fin.lastCases_last, eval_sub, eval_C,
      sign_eq_zero_iff, sub_eq_zero]
  obtain ⟨hfinite, hcard⟩ := hbound tests signs T htests hdescription
  let I : Set ThreeSpace :=
    {z | z ∈ T ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ z' ∈ T, dist z' z < ε → z' = z}
  have hinto : ∀ x ∈ {x : ℝ | x ∈ S ∧ curveHeight H ψ x = target ∧ dH x ≠ 0}, ψ x ∈ I := by
    intro x hx
    have hpF : eval (fun j => ψ x j) F = x := hparam x (hS hx.1)
    have hpx : ψ x ∈ T := by
      refine ⟨(hgraph _).mpr ?_, hx.2.1⟩
      rw [hpF]
      exact ⟨hS hx.1, rfl⟩
    have hdet : (fderiv ℝ (curveHeight H ψ) x).det ≠ 0 := by
      rw [det_real_continuousLinearMap, fderiv_apply_one_eq_deriv, (hderiv x hx.1).deriv]
      exact hx.2.2
    obtain ⟨U, hU, hxU, hinj⟩ :=
      Submission.Obl.k4_bounded_fiber_volume.exists_open_injOn_of_contDiffAt_det_ne_zero
        (curveHeight H ψ) x (hC1 x hx.1) hdet
    have hopen : IsOpen {z : ThreeSpace | eval (fun j => z j) F ∈ U} :=
      hU.preimage (Submission.Obl.k4_prescribed_polynomial_visibility.contDiff_polynomial_eval
        F 0).continuous
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen (ψ x) (by
      change eval (fun j => ψ x j) F ∈ U
      rwa [hpF])
    refine ⟨hpx, ε, hε, ?_⟩
    intro z hz hzx
    have hzgraph := (hgraph z).mp hz.1
    have hzU : eval (fun j => z j) F ∈ U := hball hzx
    have hval : curveHeight H ψ (eval (fun j => z j) F) = curveHeight H ψ x := by
      change eval (fun j => ψ (eval (fun j => z j) F) j) H = _
      rw [hzgraph.2]
      exact hz.2.trans hx.2.1.symm
    have hsame : eval (fun j => z j) F = x := hinj hzU hxU hval
    exact hzgraph.2.symm.trans (congrArg ψ hsame)
  have hinj : InjOn ψ {x : ℝ | x ∈ S ∧ curveHeight H ψ x = target ∧ dH x ≠ 0} := by
    intro x hx y hy heq
    have h := congrArg (fun z : ThreeSpace => eval (fun j => z j) F) heq
    change curveHeight F ψ x = curveHeight F ψ y at h
    rwa [hparam x (hS hx.1), hparam y (hS hy.1)] at h
  have hIfin : I.Finite := hfinite
  have himfin : (ψ '' {x : ℝ | x ∈ S ∧ curveHeight H ψ x = target ∧ dH x ≠ 0}).Finite :=
    hIfin.subset (by rintro _ ⟨x, hx, rfl⟩; exact hinto x hx)
  exact ⟨himfin.of_finite_image hinj,
    (Set.ncard_le_ncard_of_injOn ψ hinto hinj hIfin).trans hcard⟩

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
