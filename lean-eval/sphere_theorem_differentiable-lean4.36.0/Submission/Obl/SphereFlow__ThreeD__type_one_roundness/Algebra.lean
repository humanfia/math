import Submission.Obl.SphereFlow__Ricci__sectional_full_tensor_bound.Geometry
import Submission.Obl.constant_curvature_sphere.AlgebraicCurvature

/-!
The algebraic last step of Type I roundness. In dimension three, a uniform bound on
`|2 (T-t) Ric(v,v) - 1|` for unit vectors controls the normalized sectional tensor.
The analytic estimate furnishing that Ricci bound is a separate hypothesis here.
-/

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness

open scoped BigOperators

set_option maxSynthPendingDepth 4

section Algebra

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open Submission.Obl.SphereFlow__Ricci__sectional_full_tensor_bound
  (lowerCurvature lowerCurvature_apply)

/-- A unit sectional error bound is also the desired bound for arbitrary vectors. -/
theorem roundness_of_unit_sectional_bound
    (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V)
    (hfirst : ∀ u v w z, inner ℝ (R u v w) z = -inner ℝ (R v u w) z)
    (hlast : ∀ u v w z, inner ℝ (R u v w) z = -inner ℝ (R u v z) w)
    (a ε : ℝ) (hε : 0 ≤ ε)
    (hsec : ∀ u v, inner ℝ u u = 1 → inner ℝ v v = 1 → inner ℝ u v = 0 →
      |a * inner ℝ (R u v v) u - 1| ≤ ε) (u v : V) :
    |a * inner ℝ (R u v v) u -
      (inner ℝ u u * inner ℝ v v - inner ℝ u v ^ 2)| ≤
      ε * (inner ℝ u u * inner ℝ v v) := by
  let A : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ := a • lowerCurvature R -
    Submission.Obl.constant_curvature_sphere.roundCurvatureForm (V := V)
  have hA (u v w z : V) : A u v w z = a * inner ℝ (R u v w) z -
      (inner ℝ v w * inner ℝ u z - inner ℝ u w * inner ℝ v z) := by
    simp [A, lowerCurvature_apply,
      Submission.Obl.constant_curvature_sphere.roundCurvatureForm_apply]
  have hAfirst : ∀ u v w z, A u v w z = -A v u w z := by
    intro u v w z
    simp only [hA]
    rw [hfirst u v w z]
    ring
  have hAlast : ∀ u v w z, A u v w z = -A u v z w := by
    intro u v w z
    simp only [hA]
    rw [hlast u v w z]
    ring
  have hAsec : ∀ u v, inner ℝ u u = 1 → inner ℝ v v = 1 → inner ℝ u v = 0 →
      |A u v v u| ≤ ε := by
    intro u v hu hv huv
    simpa only [hA, hu, hv, huv, zero_mul, mul_one, sub_zero] using hsec u v hu hv huv
  have hb := Submission.Obl.SphereFlow__Ricci__sectional_full_tensor_bound.sectional_numerator_bound
    A hAfirst hAlast ε hε hAsec u v
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq] at hb
  have hvu : inner ℝ v u = inner ℝ u v := real_inner_comm _ _
  simpa only [hA, hvu, pow_two, mul_comm (inner ℝ v v) (inner ℝ u u), mul_assoc] using hb

/-- In an orthonormal three-frame, twice a sectional curvature is the sum of the
Ricci values in its two directions minus the Ricci value in the normal direction. -/
theorem sectional_eq_ricci_three
    (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V)
    (hfirst : ∀ u v w z, inner ℝ (R u v w) z = -inner ℝ (R v u w) z)
    (hlast : ∀ u v w z, inner ℝ (R u v w) z = -inner ℝ (R u v z) w)
    (b : OrthonormalBasis (Fin 3) ℝ V) :
    2 * inner ℝ (R (b 0) (b 1) (b 1)) (b 0) =
      LinearMap.trace ℝ V ((R.flip (b 0)).flip (b 0)) +
      LinearMap.trace ℝ V ((R.flip (b 1)).flip (b 1)) -
      LinearMap.trace ℝ V ((R.flip (b 2)).flip (b 2)) := by
  have hdiag (u : V) : inner ℝ (R u u u) u = 0 := by
    have := hfirst u u u u
    linarith
  have hsym (u v : V) : inner ℝ (R u v v) u = inner ℝ (R v u u) v := by
    have := hfirst u v v u
    have := hlast v u v u
    linarith
  have htrace (i : Fin 3) :
      LinearMap.trace ℝ V ((R.flip (b i)).flip (b i)) =
      ∑ j : Fin 3, inner ℝ (R (b j) (b i) (b i)) (b j) := by
    rw [LinearMap.trace_eq_sum_inner _ b]
    apply Finset.sum_congr rfl
    intro j _
    simp only [LinearMap.flip_apply]
    exact real_inner_comm _ _
  simp only [htrace, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change 2 * inner ℝ (R (b 0) (b 1) (b 1)) (b 0) =
    (inner ℝ (R (b 0) (b 0) (b 0)) (b 0) +
      (inner ℝ (R (b 1) (b 0) (b 0)) (b 1) + inner ℝ (R (b 2) (b 0) (b 0)) (b 2))) +
    (inner ℝ (R (b 0) (b 1) (b 1)) (b 0) +
      (inner ℝ (R (b 1) (b 1) (b 1)) (b 1) + inner ℝ (R (b 2) (b 1) (b 1)) (b 2))) -
    (inner ℝ (R (b 0) (b 2) (b 2)) (b 0) +
      (inner ℝ (R (b 1) (b 2) (b 2)) (b 1) + inner ℝ (R (b 2) (b 2) (b 2)) (b 2)))
  rw [hdiag, hdiag, hdiag, hsym (b 1) (b 0), hsym (b 2) (b 0), hsym (b 2) (b 1)]
  ring

variable [FiniteDimensional ℝ V]

/-- Extend an orthonormal pair to an orthonormal basis in dimension three. -/
theorem extend_orthonormal_pair_three
    (hdim : Module.finrank ℝ V = 3) (u v : V)
    (hu : inner ℝ u u = 1) (hv : inner ℝ v v = 1) (huv : inner ℝ u v = 0) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ V, b 0 = u ∧ b 1 = v := by
  classical
  let e : Fin 3 → V := ![u, v, 0]
  have he : Orthonormal ℝ (({0, 1} : Set (Fin 3)).domRestrict e) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : i.1 = 0 ∨ i.1 = 1 := by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using i.2
    have hj : j.1 = 0 ∨ j.1 = 1 := by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using j.2
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · have hij : i = j := Subtype.ext (hi.trans hj.symm)
      rw [ite_eq_left hij]
      change inner ℝ (e i.1) (e j.1) = 1
      rw [hi, hj]
      exact hu
    · have hij : i ≠ j := by intro hij; have := congrArg Subtype.val hij; simp [hi, hj] at this
      rw [ite_eq_right hij]
      change inner ℝ (e i.1) (e j.1) = 0
      rw [hi, hj]
      exact huv
    · have hij : i ≠ j := by intro hij; have := congrArg Subtype.val hij; simp [hi, hj] at this
      rw [ite_eq_right hij]
      change inner ℝ (e i.1) (e j.1) = 0
      rw [hi, hj]
      exact (real_inner_comm u v).trans huv
    · have hij : i = j := Subtype.ext (hi.trans hj.symm)
      rw [ite_eq_left hij]
      change inner ℝ (e i.1) (e j.1) = 1
      rw [hi, hj]
      exact hv
  obtain ⟨b, hb⟩ := he.exists_orthonormalBasis_extension_of_card_eq (by simpa using hdim)
  exact ⟨b, by simpa [e] using hb 0 (by simp), by simpa [e] using hb 1 (by simp)⟩

/-- An error `ε` in every normalized unit Ricci value gives error `3ε` in the
normalized sectional numerator on every pair of vectors. -/
theorem roundness_of_unit_ricci_bound
    (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V)
    (hdim : Module.finrank ℝ V = 3)
    (hfirst : ∀ u v w z, inner ℝ (R u v w) z = -inner ℝ (R v u w) z)
    (hlast : ∀ u v w z, inner ℝ (R u v w) z = -inner ℝ (R u v z) w)
    (a ε : ℝ) (hε : 0 ≤ ε)
    (hric : ∀ v, inner ℝ v v = 1 →
      |a * LinearMap.trace ℝ V ((R.flip v).flip v) - 1| ≤ ε)
    (u v : V) :
    |(2 * a) * inner ℝ (R u v v) u -
      (inner ℝ u u * inner ℝ v v - inner ℝ u v ^ 2)| ≤
      (3 * ε) * (inner ℝ u u * inner ℝ v v) := by
  apply roundness_of_unit_sectional_bound R hfirst hlast (2 * a) (3 * ε) (by positivity) _ u v
  intro p q hp hq hpq
  obtain ⟨b, hb0, hb1⟩ := extend_orthonormal_pair_three hdim p q hp hq hpq
  have hid := sectional_eq_ricci_three R hfirst hlast b
  rw [hb0, hb1] at hid
  have h0 := (abs_le.mp (hric (b 0) (by simp)))
  have h1 := (abs_le.mp (hric (b 1) (by simp)))
  have h2 := (abs_le.mp (hric (b 2) (by simp)))
  rw [hb0] at h0
  rw [hb1] at h1
  have heq := congrArg (fun r : ℝ => a * r) hid
  apply abs_le.mpr
  constructor <;> nlinarith

end Algebra

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
