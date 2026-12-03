import Submission.Obl.k4_sign_set_isolated_bound
import Submission.Obl.k4_bounded_fiber_volume
import Submission.Obl.k4_prescribed_polynomial_visibility.PolynomialSmooth

/-!
Uniform finite multiplicity at REGULAR points of actual polynomial maps.
Common algebraic components need no separate factorization: invertibility of
the actual derivative isolates a point in the entire polynomial fiber, and
the accepted isolated-sign-set theorem counts those isolated points.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow

open MeasureTheory Set MvPolynomial

noncomputable section

abbrev ThreeSpace := EuclideanSpace ℝ (Fin 3)

def polynomialMap (P : Fin 3 → MvPolynomial (Fin 3) ℝ) (x : ThreeSpace) : ThreeSpace :=
  WithLp.toLp 2 (fun i => eval (fun j => x j) (P i))

theorem contDiff_polynomialMap (P : Fin 3 → MvPolynomial (Fin 3) ℝ)
    (n : WithTop ℕ∞) : ContDiff ℝ n (polynomialMap P) := by
  apply (contDiff_piLp 2).mpr
  intro i
  exact Submission.Obl.k4_prescribed_polynomial_visibility.contDiff_polynomial_eval (P i) n

/-- A regular point of a smooth map is isolated in its FULL fiber, even
when that fiber also contains positive-dimensional singular components. -/
theorem regular_polynomial_point_isolated
    (P : Fin 3 → MvPolynomial (Fin 3) ℝ) (target x : ThreeSpace)
    (hx : polynomialMap P x = target)
    (hdet : (fderiv ℝ (polynomialMap P) x).det ≠ 0) :
    x ∈ {x : ThreeSpace | polynomialMap P x = target ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ z : ThreeSpace,
        polynomialMap P z = target → dist z x < ε → z = x} := by
  obtain ⟨U, hU, hxU, hinj⟩ :=
    Submission.Obl.k4_bounded_fiber_volume.exists_open_injOn_of_contDiffAt_det_ne_zero
      (polynomialMap P) x (contDiff_polynomialMap P 1).contDiffAt hdet
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hxU
  exact ⟨hx, ε, hε, fun z hz hzx => hinj (hball hzx) hxU (hz.trans hx.symm)⟩

/-- The regular fibers of a bounded-degree polynomial map of R3 have a
uniform finite cardinality. The constant precedes every coefficient, target,
domain and derivative cutoff; no coefficient conditioning is required. -/
theorem uniform_regular_polynomial_fibers (D : ℕ) :
    ∃ M : ℕ, 0 < M ∧
      ∀ P : Fin 3 → MvPolynomial (Fin 3) ℝ,
        (∀ i, (P i).totalDegree ≤ D) → ∀ target : ThreeSpace,
      {x : ThreeSpace | polynomialMap P x = target ∧
        (fderiv ℝ (polynomialMap P) x).det ≠ 0}.Finite ∧
      {x : ThreeSpace | polynomialMap P x = target ∧
        (fderiv ℝ (polynomialMap P) x).det ≠ 0}.ncard ≤ M := by
  classical
  obtain ⟨M, hM, hbound⟩ := Submission.k4_sign_set_isolated_bound 3 D
  refine ⟨M, hM, ?_⟩
  intro P hP target
  let p : Fin 3 → MvPolynomial (Fin 3) ℝ := fun i => P i - C (target i)
  let signs : Set (Fin 3 → SignType) := {0}
  let T : Set ThreeSpace := {x | polynomialMap P x = target}
  have hp (i : Fin 3) : (p i).totalDegree ≤ D :=
    (totalDegree_sub _ _).trans (max_le (hP i) (by simp))
  have hdescription (x : ThreeSpace) :
      (fun i => SignType.sign (eval (fun j => x j) (p i))) ∈ signs ↔ x ∈ T := by
    change (fun i => SignType.sign (eval (fun j => x j) (p i))) = 0 ↔
      polynomialMap P x = target
    simp only [funext_iff, p, eval_sub, eval_C, Pi.zero_apply]
    constructor
    · intro hs
      ext i
      simpa only [polynomialMap, WithLp.ofLp_toLp, sub_eq_zero] using
        (sign_eq_zero_iff.mp (hs i))
    · intro hx i
      apply sign_eq_zero_iff.mpr
      have he := congrArg (fun z : ThreeSpace => z i) hx
      exact sub_eq_zero.mpr he
  have hT : T = {x | (fun i => SignType.sign (eval (fun j => x j) (p i))) ∈ signs} := by
    ext x
    exact (hdescription x).symm
  obtain ⟨hfinite, hcard⟩ := hbound p signs T hp hT
  have hsub : {x : ThreeSpace | polynomialMap P x = target ∧
      (fderiv ℝ (polynomialMap P) x).det ≠ 0} ⊆
      {x : ThreeSpace | x ∈ T ∧ ∃ ε : ℝ, 0 < ε ∧
        ∀ z ∈ T, dist z x < ε → z = x} := by
    intro x hx
    exact regular_polynomial_point_isolated P target x hx.1 hx.2
  exact ⟨hfinite.subset hsub, (Set.ncard_le_ncard hsub hfinite).trans hcard⟩

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
