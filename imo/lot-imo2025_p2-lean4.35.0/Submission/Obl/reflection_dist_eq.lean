import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.reflection_dist_eq`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.reflection_dist_eq`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/reflection_dist_eq/`
belong to this obligation.
-/

namespace Submission.Obl.reflection_dist_eq

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Two-dimensional linear algebra: if `a` and `b` have the same norm and the same inner
product against a nonzero vector `u`, then `a + b` lies on the line spanned by `u`.

This is the only place where the dimension hypothesis is used: `a - b` is a nonzero vector
orthogonal to both `u` and `a + b`, so both lie in a one-dimensional space. -/
lemma add_eq_smul_of_norm_eq [Fact (Module.finrank ℝ V = 2)] {a b u : V}
    (hu : u ≠ 0) (hab : a - b ≠ 0) (h1 : ‖a‖ = ‖b‖) (h2 : inner ℝ a u = inner ℝ b u) :
    ∃ c : ℝ, a + b = c • u := by
  have hdu : inner ℝ (a - b) u = 0 := by
    rw [inner_sub_left, h2, sub_self]
  have hdw : inner ℝ (a - b) (a + b) = 0 := by
    have h1' : inner ℝ a a = inner ℝ b b := by
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, h1]
    have hexp : inner ℝ (a - b) (a + b) = inner ℝ a a - inner ℝ b b := by
      simp only [inner_add_right, inner_sub_left]
      rw [← real_inner_comm b a]
      ring
    rw [hexp, h1', sub_self]
  have hmem : a + b ∈ Submodule.span ℝ {u} :=
    Submodule.mem_span_singleton_of_inner_eq_zero_of_inner_eq_zero
      (v := a - b) (w := u) (u := a + b) hab hu hdw hdu
  rw [Submodule.mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hmem
  exact ⟨c, hc.symm⟩

/-- Algebraic core of the reflection-distance computation.

If `a + b = c • u` (so that `b` is the reflection of `a` in the line spanned by `u`) and
`2 * ⟪q, u⟫ = ‖u‖ ^ 2` (so that `q` is equidistant from `0` and `u`), then `q` is as far
from `u - a` as from `b`.

The identity behind it is
`‖q - (u - a)‖ ^ 2 - ‖q - b‖ ^ 2 = (c - 1) * (2 * ⟪q, u⟫ - ‖u‖ ^ 2)
  + (c - 1) * (2 * ⟪u, a⟫ - c * ‖u‖ ^ 2)`,
and `2 * ⟪u, a⟫ = c * ‖u‖ ^ 2` follows from `⟪a, u⟫ = ⟪b, u⟫` and `a + b = c • u`. -/
lemma norm_sub_eq_norm_sub_of_smul {a b q u : V} {c : ℝ}
    (hw : a + b = c • u) (hau : inner ℝ a u = inner ℝ b u)
    (hqu : 2 * inner ℝ q u = ‖u‖ ^ 2) :
    ‖q - (u - a)‖ = ‖q - b‖ := by
  have hb : b = c • u - a := by
    rw [← hw]
    abel
  have hc : 2 * inner ℝ u a = c * ‖u‖ ^ 2 := by
    have h := hau
    rw [hb] at h
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at h
    have h' : inner ℝ a u = inner ℝ u a := real_inner_comm u a
    linarith
  have e1 : ‖q - (u - a)‖ ^ 2 =
      ‖q‖ ^ 2 - 2 * inner ℝ q u + 2 * inner ℝ q a + ‖u‖ ^ 2 - 2 * inner ℝ u a
        + ‖a‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real, inner_sub_right]
    ring
  have e2 : ‖q - (c • u - a)‖ ^ 2 =
      ‖q‖ ^ 2 - 2 * (c * inner ℝ q u) + 2 * inner ℝ q a + c ^ 2 * ‖u‖ ^ 2
        - 2 * c * inner ℝ u a + ‖a‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real, inner_sub_right, inner_smul_right,
      real_inner_smul_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hgoal : ‖q - (u - a)‖ ^ 2 = ‖q - b‖ ^ 2 := by
    rw [hb, e1, e2]
    linear_combination (c - 1) * hqu + (c - 1) * hc
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hgoal

end Submission.Obl.reflection_dist_eq

open Submission.Obl.reflection_dist_eq

theorem Submission.reflection_dist_eq : ∀ {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt] [NormedAddTorsor V Pt] [Fact (Module.finrank ℝ V = 2)], ∀ {M N A B Q : Pt}, dist A M = dist B M → dist A N = dist B N → A ≠ B → M ≠ N → dist Q M = dist Q N → dist Q ((N -ᵥ A) +ᵥ M) = dist Q B := by
  intro V Pt hV hIp hPt hTors hFin M N A B Q hAM hAN hAB hMN hQM
  set a : V := A -ᵥ M with ha
  set b : V := B -ᵥ M with hb
  set q : V := Q -ᵥ M with hq
  set u : V := N -ᵥ M with hu_def
  have hu : u ≠ 0 := by
    rw [hu_def]
    intro h
    exact hMN (vsub_eq_zero_iff_eq.mp h).symm
  have hab : a - b ≠ 0 := by
    rw [ha, hb, vsub_sub_vsub_cancel_right]
    intro h
    exact hAB (vsub_eq_zero_iff_eq.mp h)
  have hAm : a = A -ᵥ M := ha
  have hBm : b = B -ᵥ M := hb
  have hQm : q = Q -ᵥ M := hq
  have hNm : u = N -ᵥ M := hu_def
  have h1 : ‖a‖ = ‖b‖ := by
    rw [hAm, hBm, ← dist_eq_norm_vsub V A M, ← dist_eq_norm_vsub V B M]
    exact hAM
  have hAn : a - u = A -ᵥ N := by
    rw [hAm, hNm, vsub_sub_vsub_cancel_right]
  have hBn : b - u = B -ᵥ N := by
    rw [hBm, hNm, vsub_sub_vsub_cancel_right]
  have h2 : ‖a - u‖ = ‖b - u‖ := by
    rw [hAn, hBn, ← dist_eq_norm_vsub V A N, ← dist_eq_norm_vsub V B N]
    exact hAN
  have hQn : q - u = Q -ᵥ N := by
    rw [hQm, hNm, vsub_sub_vsub_cancel_right]
  have h3 : ‖q‖ = ‖q - u‖ := by
    rw [hQm, hQn, ← dist_eq_norm_vsub V Q M, ← dist_eq_norm_vsub V Q N]
    exact hQM
  have h2' : inner ℝ a u = inner ℝ b u := by
    have e1 := norm_sub_sq_real a u
    have e2 := norm_sub_sq_real b u
    have hsq : ‖a - u‖ ^ 2 = ‖b - u‖ ^ 2 := by rw [h2]
    have h1sq : ‖a‖ ^ 2 = ‖b‖ ^ 2 := by rw [h1]
    nlinarith [e1, e2, hsq, h1sq]
  have hqu : 2 * inner ℝ q u = ‖u‖ ^ 2 := by
    have e := norm_sub_sq_real q u
    have hsq : ‖q‖ ^ 2 = ‖q - u‖ ^ 2 := by rw [h3]
    nlinarith [e, hsq]
  obtain ⟨c, hw⟩ := add_eq_smul_of_norm_eq hu hab h1 h2'
  rw [dist_eq_norm_vsub V, dist_eq_norm_vsub V]
  have hT : ((N -ᵥ A) +ᵥ M) -ᵥ M = u - a := by
    rw [vadd_vsub, ← vsub_sub_vsub_cancel_right N A M, hNm, hAm]
  have hQB : Q -ᵥ B = q - b := by
    rw [← vsub_sub_vsub_cancel_right Q B M, hQm, hBm]
  have hQT : Q -ᵥ ((N -ᵥ A) +ᵥ M) = q - (u - a) := by
    rw [← vsub_sub_vsub_cancel_right Q ((N -ᵥ A) +ᵥ M) M, hQm, hT]
  rw [hQT, hQB]
  exact norm_sub_eq_norm_sub_of_smul hw h2' hqu
