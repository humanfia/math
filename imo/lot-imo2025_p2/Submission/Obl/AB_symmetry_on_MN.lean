import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.AB_symmetry_on_MN`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.AB_symmetry_on_MN`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/AB_symmetry_on_MN/`
belong to this obligation.
-/

open scoped InnerProductSpace

namespace Submission.Obl.AB_symmetry_on_MN

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Two-dimensional symmetry lemma.  If `a` and `b` are distinct vectors with the same norm
and the same distance from a nonzero vector `u`, then `b` is the reflection of `a` in the line
through `0` with direction `u`:
`b = (2 * (⟪a, u⟫ / ‖u‖ ^ 2)) • u - a`. -/
lemma key [Fact (Module.finrank ℝ V = 2)] {a b u : V} (hu : u ≠ 0) (hab : a ≠ b)
    (h1 : ‖a‖ = ‖b‖) (h2 : ‖a - u‖ = ‖b - u‖) :
    b = (2 * (inner ℝ a u / ‖u‖ ^ 2)) • u - a := by
  -- `a - b` is nonzero
  have hd : a - b ≠ 0 := sub_ne_zero.mpr hab
  -- Equal norms give `⟪a + b, a - b⟫ = 0`
  have hsum : ⟪a + b, a - b⟫_ℝ = 0 := (real_inner_add_sub_eq_zero_iff a b).mpr h1
  -- Equal distances from `u` give `⟪a + b - 2 u, a - b⟫ = 0`
  have hdiff : ⟪a + b - (2 : ℝ) • u, a - b⟫_ℝ = 0 := by
    have h := (real_inner_add_sub_eq_zero_iff (a - u) (b - u)).mpr h2
    have hone : (a - u) + (b - u) = a + b - (2 : ℝ) • u := by
      rw [two_smul]; abel
    have htwo : (a - u) - (b - u) = a - b := by abel
    rwa [hone, htwo] at h
  -- hence `u` is orthogonal to `a - b`
  have h2u : ⟪(2 : ℝ) • u, a - b⟫_ℝ = 0 := by
    have h := hdiff
    rw [inner_sub_left] at h
    linarith [hsum]
  have hdu : ⟪u, a - b⟫_ℝ = 0 := by
    have h := h2u
    rw [real_inner_smul_left] at h
    linarith
  -- in dimension two, `a + b` therefore lies in the span of `u`
  have hspan : a + b ∈ Submodule.span ℝ {u} := by
    refine Submodule.mem_span_singleton_of_inner_eq_zero_of_inner_eq_zero
      (u := a + b) (v := a - b) (w := u) hd hu ?_ ?_
    · rw [real_inner_comm]; exact hsum
    · rw [real_inner_comm]; exact hdu
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hspan
  -- the coefficient is determined by the inner product with `u`
  have hinner_s : ⟪a + b, u⟫_ℝ = c * ‖u‖ ^ 2 := by
    rw [← hc, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hba : ⟪b, u⟫_ℝ = ⟪a, u⟫_ℝ := by
    have h := hdu
    rw [real_inner_comm] at h
    rw [inner_sub_left] at h
    linarith
  have hinner_a : ⟪a + b, u⟫_ℝ = 2 * ⟪a, u⟫_ℝ := by
    rw [inner_add_left]
    linarith
  have hc_eq : c = 2 * (⟪a, u⟫_ℝ / ‖u‖ ^ 2) := by
    have h3 : c * ‖u‖ ^ 2 = 2 * ⟪a, u⟫_ℝ := by rw [← hinner_s, hinner_a]
    have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
    rw [show (2 : ℝ) * (⟪a, u⟫_ℝ / ‖u‖ ^ 2) = 2 * ⟪a, u⟫_ℝ / ‖u‖ ^ 2 by ring]
    rw [eq_div_iff hu2]
    linarith
  have hb : b = c • u - a := by
    rw [hc]
    abel
  rw [hb, hc_eq]

end Submission.Obl.AB_symmetry_on_MN

theorem Submission.AB_symmetry_on_MN : ∀ {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt] [NormedAddTorsor V Pt] [Fact (Module.finrank ℝ V = 2)], ∀ {M N A B : Pt} {Ω Γ : EuclideanGeometry.Sphere Pt}, Ω.center = M → Γ.center = N → A ∈ (Ω ∩ Γ : Set Pt) → B ∈ (Ω ∩ Γ : Set Pt) → A ≠ B → M ≠ N → B -ᵥ M = (2 * (inner ℝ (A -ᵥ M) (N -ᵥ M) / ‖N -ᵥ M‖ ^ 2)) • (N -ᵥ M) - (A -ᵥ M) := by
  intro V Pt _ _ _ _ _ M N A B Ω Γ hΩc hΓc hA hB hAB hMN
  have hAΩ : dist A M = Ω.radius := by
    have h := EuclideanGeometry.mem_sphere.mp hA.1
    rwa [hΩc] at h
  have hBΩ : dist B M = Ω.radius := by
    have h := EuclideanGeometry.mem_sphere.mp hB.1
    rwa [hΩc] at h
  have hAΓ : dist A N = Γ.radius := by
    have h := EuclideanGeometry.mem_sphere.mp hA.2
    rwa [hΓc] at h
  have hBΓ : dist B N = Γ.radius := by
    have h := EuclideanGeometry.mem_sphere.mp hB.2
    rwa [hΓc] at h
  have h1 : ‖A -ᵥ M‖ = ‖B -ᵥ M‖ := by
    simpa [dist_eq_norm_vsub V] using hAΩ.trans hBΩ.symm
  have h2 : ‖(A -ᵥ M) - (N -ᵥ M)‖ = ‖(B -ᵥ M) - (N -ᵥ M)‖ := by
    rw [vsub_sub_vsub_cancel_right, vsub_sub_vsub_cancel_right]
    simpa [dist_eq_norm_vsub V] using hAΓ.trans hBΓ.symm
  have hu : N -ᵥ M ≠ 0 := fun h => hMN (vsub_eq_zero_iff_eq.mp h).symm
  have hab : A -ᵥ M ≠ B -ᵥ M := fun h => hAB (vsub_left_cancel h)
  exact Submission.Obl.AB_symmetry_on_MN.key hu hab h1 h2
