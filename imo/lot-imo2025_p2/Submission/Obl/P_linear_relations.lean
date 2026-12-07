import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.P_linear_relations`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.P_linear_relations`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/P_linear_relations/`
belong to this obligation.
-/

open scoped InnerProductSpace

namespace Submission.Obl.P_linear_relations

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Squared norm of a scalar multiple. -/
lemma norm_smul_sq (s : ℝ) (x : V) : ‖s • x‖ ^ 2 = s ^ 2 * ‖x‖ ^ 2 := by
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

/-- Perpendicular-bisector computation.  If `p` is equidistant from `-(r/d) • n` and
`((d+R)/d) • n`, where `d = ‖n‖`, and `0 ≤ r < R`, then `⟪p, n⟫ = d (d + R - r) / 2`. -/
lemma inner_eq_of_equidistant {p n : V} {r R : ℝ} (hn : n ≠ 0) (hr : 0 ≤ r) (hRr : r < R)
    (h : ‖p - (-(r / ‖n‖)) • n‖ = ‖p - ((‖n‖ + R) / ‖n‖) • n‖) :
    ⟪p, n⟫_ℝ = ‖n‖ * (‖n‖ + R - r) / 2 := by
  have hd0 : ‖n‖ ≠ 0 := norm_ne_zero_iff.mpr hn
  have hsum : 2 * (‖n‖ + R + r) ≠ 0 := by
    have hd : 0 < ‖n‖ := norm_pos_iff.mpr hn
    have : 0 < ‖n‖ + R + r := by linarith
    positivity
  have hsq : ‖p - (-(r / ‖n‖)) • n‖ ^ 2 = ‖p - ((‖n‖ + R) / ‖n‖) • n‖ ^ 2 := by rw [h]
  have hc_sq : ‖(-(r / ‖n‖)) • n‖ ^ 2 = r ^ 2 := by
    rw [norm_smul_sq]; field_simp
  have he_sq : ‖((‖n‖ + R) / ‖n‖) • n‖ ^ 2 = (‖n‖ + R) ^ 2 := by
    rw [norm_smul_sq]; field_simp
  rw [norm_sub_sq_real, norm_sub_sq_real, hc_sq, he_sq] at hsq
  rw [real_inner_smul_right, real_inner_smul_right] at hsq
  have h2 : (2 * (‖n‖ + R + r)) * ⟪p, n⟫_ℝ
      = (2 * (‖n‖ + R + r)) * (‖n‖ * (‖n‖ + R - r) / 2) := by
    field_simp at hsq
    nlinarith
  exact mul_left_cancel₀ hsum h2

/-- Circumcentre computation for `A` and `C`.  If `p` is equidistant from `a` and
`-(r/d) • n`, with `‖a‖ = r` and `d = ‖n‖`, and `⟪p, n⟫ = d (d + R - r) / 2`, then
`⟪p, a⟫ = - r (d + R - r)/2`. -/
lemma inner_eq_of_equidistant_two {p n a : V} {r R : ℝ} (hn : n ≠ 0)
    (h : ‖p - a‖ = ‖p - (-(r / ‖n‖)) • n‖) (ha : ‖a‖ = r) (hr : 0 ≤ r)
    (hpn : ⟪p, n⟫_ℝ = ‖n‖ * (‖n‖ + R - r) / 2) :
    ⟪p, a⟫_ℝ = -(r * (‖n‖ + R - r) / 2) := by
  have hd0 : ‖n‖ ≠ 0 := norm_ne_zero_iff.mpr hn
  have hsq : ‖p - a‖ ^ 2 = ‖p - (-(r / ‖n‖)) • n‖ ^ 2 := by rw [h]
  have ha2 : ‖a‖ ^ 2 = r ^ 2 := by rw [ha]
  have hc2 : ‖(-(r / ‖n‖)) • n‖ ^ 2 = r ^ 2 := by
    rw [norm_smul_sq]; field_simp
  rw [norm_sub_sq_real, norm_sub_sq_real, ha2, hc2] at hsq
  rw [real_inner_smul_right] at hsq
  have hpa : ⟪p, a⟫_ℝ = -(r / ‖n‖) * ⟪p, n⟫_ℝ := by linarith
  rw [hpa, hpn]
  field_simp

end Submission.Obl.P_linear_relations

theorem Submission.P_linear_relations : ∀ {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt] [NormedAddTorsor V Pt] [Fact (Module.finrank ℝ V = 2)], ∀ {M N A C D P : Pt} {Ω Γ : EuclideanGeometry.Sphere Pt}, Ω.center = M → Γ.center = N → Ω.radius < Γ.radius → A ∈ (Ω ∩ Γ : Set Pt) → M ≠ N → C ∈ (line[ℝ, M, N] ∩ Ω : Set Pt) → D ∈ (line[ℝ, M, N] ∩ Γ : Set Pt) → List.Sbtw ℝ [C, M, N, D] → (hACD : AffineIndependent ℝ ![A, C, D]) → P = Affine.Simplex.circumcenter (⟨![A, C, D], hACD⟩ : Affine.Triangle ℝ Pt) → (C -ᵥ M = (-(Ω.radius / ‖N -ᵥ M‖)) • (N -ᵥ M)) → (D -ᵥ M = ((‖N -ᵥ M‖ + Γ.radius) / ‖N -ᵥ M‖) • (N -ᵥ M)) → inner ℝ (P -ᵥ M) (N -ᵥ M) = ‖N -ᵥ M‖ * (‖N -ᵥ M‖ + Γ.radius - Ω.radius) / 2 ∧ inner ℝ (P -ᵥ M) (A -ᵥ M) = -(Ω.radius * (‖N -ᵥ M‖ + Γ.radius - Ω.radius)) / 2 := by
  intro V Pt _ _ _ _ _ M N A C D P Ω Γ hΩc hΓc hRlt hA hMN hC hD hSbtw hACD hP hCrel hDrel
  have hAΩ : dist A M = Ω.radius := by
    have h := EuclideanGeometry.mem_sphere.mp hA.1
    rwa [hΩc] at h
  have hr : 0 ≤ Ω.radius := EuclideanGeometry.Sphere.radius_nonneg_of_mem hA.1
  have ha_norm : ‖A -ᵥ M‖ = Ω.radius := by
    rw [← dist_eq_norm_vsub V A M]; exact hAΩ
  have hn : N -ᵥ M ≠ 0 := vsub_ne_zero.mpr hMN.symm
  -- `P` is the circumcentre of `ACD`, hence equidistant from the three vertices.
  have hdist0 : dist A P = (⟨![A, C, D], hACD⟩ : Affine.Triangle ℝ Pt).circumradius := by
    simpa [hP] using Affine.Simplex.dist_circumcenter_eq_circumradius (⟨![A, C, D], hACD⟩ : Affine.Triangle ℝ Pt) 0
  have hdist1 : dist C P = (⟨![A, C, D], hACD⟩ : Affine.Triangle ℝ Pt).circumradius := by
    simpa [hP] using Affine.Simplex.dist_circumcenter_eq_circumradius (⟨![A, C, D], hACD⟩ : Affine.Triangle ℝ Pt) 1
  have hdist2 : dist D P = (⟨![A, C, D], hACD⟩ : Affine.Triangle ℝ Pt).circumradius := by
    simpa [hP] using Affine.Simplex.dist_circumcenter_eq_circumradius (⟨![A, C, D], hACD⟩ : Affine.Triangle ℝ Pt) 2
  have hPAC : dist P A = dist P C := by rw [dist_comm P A, dist_comm P C, hdist0, hdist1]
  have hPCD : dist P C = dist P D := by rw [dist_comm P C, dist_comm P D, hdist1, hdist2]
  have hpc : ‖(P -ᵥ M) - (C -ᵥ M)‖ = ‖(P -ᵥ M) - (D -ᵥ M)‖ := by
    rw [vsub_sub_vsub_cancel_right, vsub_sub_vsub_cancel_right,
      ← dist_eq_norm_vsub V P C, ← dist_eq_norm_vsub V P D]
    exact hPCD
  have hpa : ‖(P -ᵥ M) - (A -ᵥ M)‖ = ‖(P -ᵥ M) - (C -ᵥ M)‖ := by
    rw [vsub_sub_vsub_cancel_right, vsub_sub_vsub_cancel_right,
      ← dist_eq_norm_vsub V P A, ← dist_eq_norm_vsub V P C]
    exact hPAC
  rw [hCrel, hDrel] at hpc
  rw [hCrel] at hpa
  have h1 := Submission.Obl.P_linear_relations.inner_eq_of_equidistant hn hr hRlt hpc
  have h2 := Submission.Obl.P_linear_relations.inner_eq_of_equidistant_two hn hpa ha_norm hr h1
  constructor
  · exact h1
  · rw [h2]; ring
