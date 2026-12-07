import Mathlib

/-!
The algebraic Ricci-positivity input to the three-dimensional rounding theorem.
Our curvature convention is `R u v w`, with positive sectional numerator
`inner ℝ (R u v v) u`. The Ricci quadratic form is the trace of `u ↦ R u v v`.
-/

namespace Submission.Obl.SphereFlow__connected_three_dimensional_rounding

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- The Jacobi endomorphism associated to a curvature tensor and a vector. -/
def jacobiEndomorphism (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V) (v : V) : V →ₗ[ℝ] V :=
  (R.flip v).flip v

omit [FiniteDimensional ℝ V] in
@[simp] lemma jacobiEndomorphism_apply
    (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V) (v u : V) :
    jacobiEndomorphism R v u = R u v v := rfl

/-- The diagonal Ricci curvature is the trace of the Jacobi endomorphism. -/
noncomputable def ricciQuadratic (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V) (v : V) : ℝ :=
  LinearMap.trace ℝ V (jacobiEndomorphism R v)

omit [FiniteDimensional ℝ V] in
lemma jacobiEndomorphism_smul
    (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V) (c : ℝ) (v : V) :
    jacobiEndomorphism R (c • v) = c ^ 2 • jacobiEndomorphism R v := by
  ext u
  simp [pow_two, smul_smul]

omit [FiniteDimensional ℝ V] in
lemma ricciQuadratic_smul
    (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V) (c : ℝ) (v : V) :
    ricciQuadratic R (c • v) = c ^ 2 * ricciQuadratic R v := by
  simp [ricciQuadratic, jacobiEndomorphism_smul]

/-- In dimension three an orthonormal pair of sectional terms gives Ricci positivity. -/
lemma ricciQuadratic_pos_of_unit
    (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V)
    (hdim : Module.finrank ℝ V = 3)
    (hskew : ∀ u v w, R u v w = -R v u w)
    (hpos : ∀ u v, inner ℝ u u = 1 → inner ℝ v v = 1 → inner ℝ u v = 0 →
      0 < inner ℝ (R u v v) u)
    (v : V) (hv : inner ℝ v v = 1) : 0 < ricciQuadratic R v := by
  classical
  have hon : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict (fun _ : Fin 3 ↦ v)) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : i.val = 0 := i.property
    have hj : j.val = 0 := j.property
    have hij : i = j := Subtype.ext (hi.trans hj.symm)
    simp only [hij, ite_true, Set.domRestrict_apply]
    exact hv
  obtain ⟨b, hb⟩ := hon.exists_orthonormalBasis_extension_of_card_eq (by simpa using hdim)
  have hb0 : b 0 = v := hb 0 (by simp)
  have hdiag : R v v v = 0 := by
    have h := hskew v v v
    have htwo : (2 : ℝ) • R v v v = 0 := by
      rw [two_smul]
      nth_rw 1 [h]
      exact neg_add_cancel _
    exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)
  have hp1 : 0 < inner ℝ (R (b 1) v v) (b 1) := by
    apply hpos
    · exact (orthonormal_iff_ite.mp b.orthonormal 1 1).trans (by simp)
    · exact hv
    · rw [← hb0]
      exact b.orthonormal.inner_eq_zero (by decide)
  have hp2 : 0 < inner ℝ (R (b 2) v v) (b 2) := by
    apply hpos
    · exact (orthonormal_iff_ite.mp b.orthonormal 2 2).trans (by simp)
    · exact hv
    · rw [← hb0]
      exact b.orthonormal.inner_eq_zero (by decide)
  rw [ricciQuadratic, LinearMap.trace_eq_sum_inner _ b, Fin.sum_univ_three]
  simp only [jacobiEndomorphism_apply, hb0, hdiag, inner_zero_right, zero_add]
  rw [real_inner_comm (R (b 1) v v), real_inner_comm (R (b 2) v v)]
  exact add_pos hp1 hp2

/-- Positive sectional curvature implies positive Ricci curvature in dimension three. -/
lemma ricciQuadratic_pos
    (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V)
    (hdim : Module.finrank ℝ V = 3)
    (hskew : ∀ u v w, R u v w = -R v u w)
    (hpos : ∀ u v, inner ℝ u u = 1 → inner ℝ v v = 1 → inner ℝ u v = 0 →
      0 < inner ℝ (R u v v) u)
    (v : V) (hv : v ≠ 0) : 0 < ricciQuadratic R v := by
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hunit : inner ℝ (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) = 1 := by
    rw [real_inner_self_eq_norm_sq]
    simp [norm_smul, ne_of_gt hn]
  have hp := ricciQuadratic_pos_of_unit R hdim hskew hpos (‖v‖⁻¹ • v) hunit
  rw [ricciQuadratic_smul] at hp
  exact (mul_pos_iff_of_pos_left (sq_pos_of_pos (inv_pos.mpr hn))).mp hp

end Submission.Obl.SphereFlow__connected_three_dimensional_rounding
