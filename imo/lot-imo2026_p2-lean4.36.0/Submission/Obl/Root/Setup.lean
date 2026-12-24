import Mathlib
import ChallengeDeps

/-! Setup lemmas: transferring the plane `EuclideanSpace ℝ (Fin 2)` to `ℂ`. -/

namespace Submission.Obl.Root

open EuclideanGeometry

noncomputable def cf (P : Plane) : ℂ := Complex.mk (P 0) (P 1)

@[simp] lemma cf_zero : cf (0 : Plane) = 0 := by
  apply Complex.ext <;> simp [cf]

lemma cf_add (P Q : Plane) : cf (P + Q) = cf P + cf Q := by
  apply Complex.ext <;> simp [cf, add_comm]

lemma cf_sub (P Q : Plane) : cf (P - Q) = cf P - cf Q := by
  apply Complex.ext <;> simp [cf]

lemma cf_smul (c : ℝ) (P : Plane) : cf (c • P) = c • cf P := by
  apply Complex.ext <;> simp [cf]

lemma cf_neg (P : Plane) : cf (-P) = - cf P := by
  simpa using cf_smul (-1 : ℝ) P

lemma cf_norm (P : Plane) : ‖cf P‖ = ‖P‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [cf, Complex.normSq, Complex.norm_def, Real.sqrt_sq_eq_abs, sq_abs]
  -- goal likely sqrt(a^2+b^2) = sqrt(a^2+b^2)
  ring_nf

lemma cf_dist (P Q : Plane) : dist (cf P) (cf Q) = dist P Q := by
  rw [dist_eq_norm, dist_eq_norm, ← cf_sub, cf_norm]

lemma cf_inj : Function.Injective cf := by
  intro P Q h
  have h' : cf (P - Q) = 0 := by rw [cf_sub, h, sub_self]
  have : ‖P - Q‖ = 0 := by rw [← cf_norm, h']; simp
  exact sub_eq_zero.mp (norm_eq_zero.mp this)

noncomputable def cfLI : Plane →ₗᵢ[ℝ] ℂ where
  toFun := cf
  map_add' := cf_add
  map_smul' := cf_smul
  norm_map' := cf_norm

@[simp] lemma cfLI_apply (P : Plane) : cfLI P = cf P := rfl

lemma angle_cf (P Q R : Plane) : ∠ (cf P) (cf Q) (cf R) = ∠ P Q R := by
  simp only [EuclideanGeometry.angle, vsub_eq_sub, ← cf_sub, cfLI_apply]
  exact LinearIsometry.angle_map cfLI _ _

end Submission.Obl.Root
