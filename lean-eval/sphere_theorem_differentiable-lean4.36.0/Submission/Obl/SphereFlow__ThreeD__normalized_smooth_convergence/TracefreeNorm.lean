import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.TraceAlgebra

/-!
# A squared tracefree norm bound from directional anisotropy

This finite-dimensional conversion supplies the zeroth-order input for a
Bernstein argument applied to the tracefree Ricci tensor.
-/

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Polarization turns a quadratic bound into a bound for mixed pairings. -/
lemma abs_bilinear_le_of_diagonal_bound
    (G B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hB : ∀ v w, B v w = B w v) {D : ℝ}
    (hdiag : ∀ v, |B v v| ≤ D * G v v) (v w : E) :
    |B v w| ≤ D * (G v v + G w w) / 2 := by
  have hpol : B (v + w) (v + w) - B (v - w) (v - w) = 4 * B v w := by
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
    rw [hB w v]
    ring
  have hpar : G (v + w) (v + w) + G (v - w) (v - w) = 2 * (G v v + G w w) := by
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
    ring
  have h := (abs_sub (B (v + w) (v + w)) (B (v - w) (v - w))).trans
    (add_le_add (hdiag (v + w)) (hdiag (v - w)))
  rw [hpol, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), ← mul_add, hpar] at h
  linarith

variable [FiniteDimensional ℝ E]

/-- The squared sum of tracefree components in an orthonormal frame is at most
`n² D²` when the unit directional spread of the original form is at most `D`. -/
theorem tracefree_sq_sum_le_of_anisotropy {n : ℕ}
    (hn : Module.finrank ℝ E = n) (hn0 : 0 < n)
    (b : Module.Basis (Fin n) ℝ E) (G B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hGs : ∀ v w, G v w = G w v) (hGp : ∀ v, v ≠ 0 → 0 < G v v)
    (hBs : ∀ v w, B v w = B w v) {D : ℝ} (hD : 0 ≤ D)
    (haniso : ∀ v w, G v v = 1 → G w w = 1 → |B v v - B w w| ≤ D)
    (e : Fin n → E) (he : ∀ i j, G (e i) (e j) = if i = j then 1 else 0) :
    (∑ i, ∑ j, (B (e i) (e j) -
      (traceForm b (fun v w => G v w) (fun v w => B v w) / n) * G (e i) (e j)) ^ 2) ≤
      (n : ℝ) ^ 2 * D ^ 2 := by
  let s := traceForm b (fun v w => G v w) (fun v w => B v w) / n
  let A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := B - s • G
  have hA (v w : E) : A v w = B v w - s * G v w := rfl
  have hAs : ∀ v w, A v w = A w v := by
    intro v w
    rw [hA, hA, hBs v w, hGs v w]
  have hdiag : ∀ v, |A v v| ≤ D * G v v := by
    intro v
    obtain ⟨hup, hlo⟩ := form_bounds_of_aniso hn hn0 b G B hGs hGp D haniso v
    change B v v ≤ (s + D) * G v v at hup
    change (s - D) * G v v ≤ B v v at hlo
    rw [hA, abs_le]
    constructor <;> nlinarith
  have hentry (i j : Fin n) : |A (e i) (e j)| ≤ D := by
    have h := abs_bilinear_le_of_diagonal_bound G A hAs hdiag (e i) (e j)
    simp only [he, ite_true] at h
    linarith
  have hsquare (i j : Fin n) : A (e i) (e j) ^ 2 ≤ D ^ 2 := by
    have h := (sq_le_sq₀ (abs_nonneg (A (e i) (e j))) hD).mpr (hentry i j)
    simpa only [sq_abs] using h
  calc
    _ = ∑ i, ∑ j, A (e i) (e j) ^ 2 := rfl
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, D ^ 2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hsquare i j
    _ = (n : ℝ) ^ 2 * D ^ 2 := by simp; ring

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
