import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.PolynomialMapFibers
import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.RegularFiberLength

/-!
A polynomial height restricted to a bounded-sign-description graph has
uniformly finite REGULAR fibers. The proof counts isolated points in the
actual graph-height sign set. Singular fibers may contain entire components.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow

open MeasureTheory Set MvPolynomial

noncomputable section

def graphPoint (ψ : ℝ → ℝ) (x : ℝ) : ThreeSpace :=
  WithLp.toLp 2 ![x, ψ x, 0]

theorem graphPoint_injective (ψ : ℝ → ℝ) : Function.Injective (graphPoint ψ) := by
  intro x y h
  exact congrArg (fun z : ThreeSpace => z 0) h

def graphHeight (H : MvPolynomial (Fin 3) ℝ) (ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  eval (fun i => graphPoint ψ x i) H

/-- The bound precedes the graph, its coefficients, its domain, its height
polynomial, and the target. Only the numbers and degrees of tests enter. -/
theorem uniform_regular_sign_graph_fibers (m d D : ℕ) :
    ∃ M : ℕ, 0 < M ∧
      ∀ (P : Fin m → MvPolynomial (Fin 3) ℝ) (B : Set (Fin m → SignType))
        (domain : Set ℝ) (ψ : ℝ → ℝ) (H : MvPolynomial (Fin 3) ℝ),
      (∀ i, (P i).totalDegree ≤ d) → H.totalDegree ≤ D →
      (∀ z : ThreeSpace,
        (fun i => SignType.sign (eval (fun j => z j) (P i))) ∈ B ↔
          z 2 = 0 ∧ z 0 ∈ domain ∧ z 1 = ψ (z 0)) →
      ∀ (S : Set ℝ) (dH : ℝ → ℝ), S ⊆ domain →
      (∀ x ∈ S, ContDiffAt ℝ 1 (graphHeight H ψ) x) →
      (∀ x ∈ S, HasDerivAt (graphHeight H ψ) (dH x) x) →
      ∀ target : ℝ,
      {x : ℝ | x ∈ S ∧ graphHeight H ψ x = target ∧ dH x ≠ 0}.Finite ∧
      {x : ℝ | x ∈ S ∧ graphHeight H ψ x = target ∧ dH x ≠ 0}.ncard ≤ M := by
  classical
  obtain ⟨M, hM, hbound⟩ := Submission.k4_sign_set_isolated_bound (m + 1) (max d D)
  refine ⟨M, hM, ?_⟩
  intro P B domain ψ H hP hH hgraph S dH hS hC1 hderiv target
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
  have hinto : ∀ x ∈ {x : ℝ | x ∈ S ∧ graphHeight H ψ x = target ∧ dH x ≠ 0},
      graphPoint ψ x ∈ I := by
    intro x hx
    have hpx : graphPoint ψ x ∈ T := by
      refine ⟨(hgraph _).mpr ?_, hx.2.1⟩
      exact ⟨rfl, hS hx.1, rfl⟩
    have hdet : (fderiv ℝ (graphHeight H ψ) x).det ≠ 0 := by
      rw [det_real_continuousLinearMap, fderiv_apply_one_eq_deriv, (hderiv x hx.1).deriv]
      exact hx.2.2
    obtain ⟨U, hU, hxU, hinj⟩ :=
      Submission.Obl.k4_bounded_fiber_volume.exists_open_injOn_of_contDiffAt_det_ne_zero
        (graphHeight H ψ) x (hC1 x hx.1) hdet
    have hproj : Continuous (fun z : ThreeSpace => z 0) := by fun_prop
    have hopen : IsOpen {z : ThreeSpace | z 0 ∈ U} := hU.preimage hproj
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen (graphPoint ψ x) hxU
    refine ⟨hpx, ε, hε, ?_⟩
    intro z hz hzx
    have hzgraph := (hgraph z).mp hz.1
    have hzPoint : z = graphPoint ψ (z 0) := by
      ext i
      fin_cases i
      · rfl
      · exact hzgraph.2.2
      · exact hzgraph.1
    have hzU : z 0 ∈ U := hball hzx
    have hval : graphHeight H ψ (z 0) = graphHeight H ψ x := by
      change eval (fun j => graphPoint ψ (z 0) j) H = eval (fun j => graphPoint ψ x j) H
      rw [← hzPoint]
      exact hz.2.trans hx.2.1.symm
    have hsame : z 0 = x := hinj hzU hxU hval
    rw [hzPoint, hsame]
  have hIfin : I.Finite := hfinite
  have himfin : (graphPoint ψ ''
      {x : ℝ | x ∈ S ∧ graphHeight H ψ x = target ∧ dH x ≠ 0}).Finite :=
    hIfin.subset (by rintro _ ⟨x, hx, rfl⟩; exact hinto x hx)
  exact ⟨himfin.of_finite_image (graphPoint_injective ψ).injOn,
    (Set.ncard_le_ncard_of_injOn (graphPoint ψ) hinto
      (graphPoint_injective ψ).injOn hIfin).trans hcard⟩

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
