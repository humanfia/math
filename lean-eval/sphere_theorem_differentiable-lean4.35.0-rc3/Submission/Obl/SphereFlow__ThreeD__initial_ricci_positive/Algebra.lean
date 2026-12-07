import Mathlib

namespace Submission.Obl.SphereFlow__ThreeD__initial_ricci_positive

section Algebra

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- The Ricci trace in a unit direction is the sum of the two sectional curvatures
in an orthonormal basis extending that direction. -/
lemma trace_pos_unit
    (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V)
    (hdim : Module.finrank ℝ V = 3)
    (hdiag : ∀ v, R v v v = 0)
    (hsec : ∀ u v, inner ℝ u u = 1 → inner ℝ v v = 1 → inner ℝ u v = 0 →
      0 < inner ℝ (R u v v) u)
    (v : V) (hv : ‖v‖ = 1) :
    0 < LinearMap.trace ℝ V ((R.flip v).flip v) := by
  classical
  have ho : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict (fun _ ↦ v)) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := Subtype.ext (by simpa using i.property.trans j.property.symm)
    simp [hij, Set.domRestrict, hv]
  obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq
    (by simpa using hdim)
  have hb0 : b 0 = v := hb 0 (by simp)
  have hv' : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  have h0 : inner ℝ (b 0) (R (b 0) v v) = 0 := by rw [hb0, hdiag]; simp
  have hpos (i : Fin 3) (hi : i ≠ 0) : 0 < inner ℝ (b i) (R (b i) v v) := by
    rw [real_inner_comm]
    exact hsec _ _ (by simp) hv'
      (by rw [← hb0]; simp [hi])
  rw [LinearMap.trace_eq_sum_inner _ b]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, LinearMap.flip_apply]
  have h1 := hpos 1 (by decide)
  have h2 := hpos 2 (by decide)
  change 0 < inner ℝ (b 0) (R (b 0) v v) +
    (inner ℝ (b 1) (R (b 1) v v) + inner ℝ (b 2) (R (b 2) v v))
  linarith

/-- Positive sectional curvature gives a strictly positive Ricci trace in every
nonzero direction of a three-dimensional inner product space. -/
lemma trace_pos
    (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V)
    (hdim : Module.finrank ℝ V = 3)
    (hdiag : ∀ v, R v v v = 0)
    (hsec : ∀ u v, inner ℝ u u = 1 → inner ℝ v v = 1 → inner ℝ u v = 0 →
      0 < inner ℝ (R u v v) u)
    (v : V) (hv : v ≠ 0) :
    0 < LinearMap.trace ℝ V ((R.flip v).flip v) := by
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u : V := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := norm_smul_inv_norm hv
  have hvu : v = ‖v‖ • u := by simp [u, smul_smul, ne_of_gt hn]
  have h := trace_pos_unit R hdim hdiag hsec u hu
  have heq : (R.flip v).flip v = (‖v‖ * ‖v‖) • (R.flip u).flip u := by
    ext w
    change R w v v = (‖v‖ * ‖v‖) • R w u u
    conv_lhs => rw [hvu]
    simp only [map_smul, LinearMap.smul_apply, smul_smul]
  rw [heq, map_smul, smul_eq_mul]
  exact mul_pos (mul_pos hn hn) h

end Algebra

end Submission.Obl.SphereFlow__ThreeD__initial_ricci_positive
