import Mathlib

/-!
The last part of Lemma 8.1 in the supplied paper. A directed quadratic
comparison, with forward and backward equality points at every length,
forces an affine function. This part does not use the viscosity equation.
-/

open Filter Topology

namespace Submission.Obl.iharm_liouville

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The gap in the convexity of the kinetic cost. -/
theorem kinetic_cost_gap (p q : E) (l r : ℝ) (h : l + r ≠ 0) :
    l * ‖p‖ ^ 2 / 2 + r * ‖q‖ ^ 2 / 2 -
        ‖l • p + r • q‖ ^ 2 / (2 * (l + r)) =
      l * r / (2 * (l + r)) * ‖p - q‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm q p]
  field_simp
  ring

/-- Equality in the kinetic-cost comparison identifies the two velocities. -/
theorem eq_of_kinetic_cost_le (p q : E) {l r : ℝ} (hl : 0 < l) (hr : 0 < r)
    (h : l * ‖p‖ ^ 2 / 2 + r * ‖q‖ ^ 2 / 2 ≤
      ‖l • p + r • q‖ ^ 2 / (2 * (l + r))) : p = q := by
  have hsum : l + r ≠ 0 := ne_of_gt (add_pos hl hr)
  have hgap := kinetic_cost_gap p q l r hsum
  have hc : 0 < l * r / (2 * (l + r)) := by positivity
  have hmul : l * r / (2 * (l + r)) * ‖p - q‖ ^ 2 ≤ 0 := by
    linarith only [h, hgap]
  have hsq : ‖p - q‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hmul hc
  have hnorm : ‖p - q‖ = 0 := by nlinarith [sq_nonneg ‖p - q‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

/-- The global directed comparison in (8.4). -/
def DirectedComparison (v : E × ℝ → ℝ) (B : ℝ) : Prop :=
  ∀ (x y : E) (t l : ℝ), 0 < l →
    v (y, t + l) - v (x, t) ≤ B * l + ‖y - x‖ ^ 2 / (2 * l)

/-- A forward equality velocity agrees with a backward equality velocity. -/
theorem equality_velocities_eq {v : E × ℝ → ℝ} {B : ℝ}
    (hc : DirectedComparison v B) (p q : E) {l r : ℝ}
    (hl : 0 < l) (hr : 0 < r)
    (hp : v (l • p, l) = v (0, 0) + B * l + l * ‖p‖ ^ 2 / 2)
    (hq : v ((-r) • q, -r) = v (0, 0) - B * r - r * ‖q‖ ^ 2 / 2) : p = q := by
  have hd := hc ((-r) • q) (l • p) (-r) (l + r) (add_pos hl hr)
  rw [show -r + (l + r) = l by ring, hp, hq] at hd
  simp only [neg_smul, sub_neg_eq_add] at hd
  apply eq_of_kinetic_cost_le p q hl hr
  linarith only [hd]

/-- Equality points at all lengths lie on one line in space-time. -/
theorem exists_equality_line {v : E × ℝ → ℝ} {B : ℝ}
    (hc : DirectedComparison v B)
    (hp : ∀ l : ℝ, 0 < l → ∃ p : E,
      v (l • p, l) = v (0, 0) + B * l + l * ‖p‖ ^ 2 / 2)
    (hm : ∀ r : ℝ, 0 < r → ∃ q : E,
      v ((-r) • q, -r) = v (0, 0) - B * r - r * ‖q‖ ^ 2 / 2) :
    ∃ q : E, ∀ s : ℝ, v (s • q, s) = v (0, 0) + (B + ‖q‖ ^ 2 / 2) * s := by
  obtain ⟨q, hq⟩ := hm 1 zero_lt_one
  have hforward : ∀ l : ℝ, 0 < l →
      v (l • q, l) = v (0, 0) + (B + ‖q‖ ^ 2 / 2) * l := by
    intro l hl
    obtain ⟨p, hp'⟩ := hp l hl
    have heq := equality_velocities_eq hc p q hl zero_lt_one hp' hq
    subst p
    linarith only [hp']
  have hbackward : ∀ r : ℝ, 0 < r →
      v ((-r) • q, -r) = v (0, 0) + (B + ‖q‖ ^ 2 / 2) * (-r) := by
    intro r hr
    obtain ⟨p, hm'⟩ := hm r hr
    have h1 := hforward 1 zero_lt_one
    have h1' : v ((1 : ℝ) • q, 1) = v (0, 0) + B * 1 + 1 * ‖q‖ ^ 2 / 2 := by
      linarith only [h1]
    have heq := equality_velocities_eq hc q p zero_lt_one hr h1' hm'
    subst p
    linarith only [hm']
  refine ⟨q, fun s => ?_⟩
  rcases lt_trichotomy 0 s with hs | hs | hs
  · exact hforward s hs
  · subst s
    simp
  · simpa using hbackward (-s) (neg_pos.mpr hs)

/-- Completing the square at a point on a past equality line. -/
theorem past_line_cost (x q : E) (B t l : ℝ) (hl : l ≠ 0) :
    (B + ‖q‖ ^ 2 / 2) * (t - l) + B * l +
        ‖x - (t - l) • q‖ ^ 2 / (2 * l) =
      inner ℝ q x + (B - ‖q‖ ^ 2 / 2) * t + ‖x - t • q‖ ^ 2 / (2 * l) := by
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm x q]
  field_simp
  ring

/-- Completing the square at a point on a future equality line. -/
theorem future_line_cost (x q : E) (B t l : ℝ) (hl : l ≠ 0) :
    (B + ‖q‖ ^ 2 / 2) * (t + l) - B * l -
        ‖(t + l) • q - x‖ ^ 2 / (2 * l) =
      inner ℝ q x + (B - ‖q‖ ^ 2 / 2) * t - ‖x - t • q‖ ^ 2 / (2 * l) := by
  rw [norm_sub_rev ((t + l) • q) x]
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm x q]
  field_simp
  ring

/-- A directed comparison and an equality line identify the function everywhere. -/
theorem eq_affine_of_equality_line {v : E × ℝ → ℝ} {B : ℝ}
    (hc : DirectedComparison v B) (q : E)
    (hq : ∀ s : ℝ, v (s • q, s) = v (0, 0) + (B + ‖q‖ ^ 2 / 2) * s) :
    ∀ (x : E) (t : ℝ),
      v (x, t) = inner ℝ q x + (B - ‖q‖ ^ 2 / 2) * t + v (0, 0) := by
  intro x t
  let A := inner ℝ q x + (B - ‖q‖ ^ 2 / 2) * t + v (0, 0)
  have hupper : ∀ l : ℝ, 0 < l → v (x, t) ≤ A + ‖x - t • q‖ ^ 2 / (2 * l) := by
    intro l hl
    have hd := hc ((t - l) • q) x (t - l) l hl
    rw [sub_add_cancel, hq] at hd
    have hi := past_line_cost x q B t l (ne_of_gt hl)
    dsimp [A]
    linarith only [hd, hi]
  have hlower : ∀ l : ℝ, 0 < l → A - ‖x - t • q‖ ^ 2 / (2 * l) ≤ v (x, t) := by
    intro l hl
    have hd := hc x ((t + l) • q) t l hl
    rw [hq] at hd
    have hi := future_line_cost x q B t l (ne_of_gt hl)
    dsimp [A]
    linarith only [hd, hi]
  have hlim : Filter.Tendsto (fun l : ℝ => ‖x - t • q‖ ^ 2 / (2 * l))
      Filter.atTop (nhds 0) := by
    simpa [div_mul_eq_div_div] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => ‖x - t • q‖ ^ 2 / 2)
        atTop (nhds (‖x - t • q‖ ^ 2 / 2))).div_atTop tendsto_id
  have hu : Tendsto (fun l : ℝ => A + ‖x - t • q‖ ^ 2 / (2 * l)) atTop (nhds A) := by
    simpa using (tendsto_const_nhds : Tendsto (fun _ : ℝ => A) atTop (nhds A)).add hlim
  have hm : Tendsto (fun l : ℝ => A - ‖x - t • q‖ ^ 2 / (2 * l)) atTop (nhds A) := by
    simpa using (tendsto_const_nhds : Tendsto (fun _ : ℝ => A) atTop (nhds A)).sub hlim
  change v (x, t) = A
  apply le_antisymm
  · exact le_of_tendsto_of_tendsto tendsto_const_nhds hu
      (Filter.eventually_atTop.2 ⟨1, fun l hl => hupper l (by linarith)⟩)
  · exact le_of_tendsto_of_tendsto hm tendsto_const_nhds
      (Filter.eventually_atTop.2 ⟨1, fun l hl => hlower l (by linarith)⟩)

/-- Directed comparison and attained equalities in both directions imply affinity. -/
theorem affine_of_directed_comparison {v : E × ℝ → ℝ} {B : ℝ}
    (hc : DirectedComparison v B)
    (hp : ∀ l : ℝ, 0 < l → ∃ y : E,
      v (y, l) = v (0, 0) + B * l + ‖y‖ ^ 2 / (2 * l))
    (hm : ∀ r : ℝ, 0 < r → ∃ y : E,
      v (y, -r) = v (0, 0) - B * r - ‖y‖ ^ 2 / (2 * r)) :
    ∃ q : E, ∀ (x : E) (t : ℝ),
      v (x, t) = inner ℝ q x + (B - ‖q‖ ^ 2 / 2) * t + v (0, 0) := by
  have hscale : ∀ (y : E) (l : ℝ), 0 < l →
      l * ‖l⁻¹ • y‖ ^ 2 / 2 = ‖y‖ ^ 2 / (2 * l) := by
    intro y l hl
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hl]
    field_simp
  have hp' : ∀ l : ℝ, 0 < l → ∃ p : E,
      v (l • p, l) = v (0, 0) + B * l + l * ‖p‖ ^ 2 / 2 := by
    intro l hl
    obtain ⟨y, hy⟩ := hp l hl
    refine ⟨l⁻¹ • y, ?_⟩
    simpa [smul_smul, ne_of_gt hl, hscale y l hl] using hy
  have hm' : ∀ r : ℝ, 0 < r → ∃ p : E,
      v ((-r) • p, -r) = v (0, 0) - B * r - r * ‖p‖ ^ 2 / 2 := by
    intro r hr
    obtain ⟨y, hy⟩ := hm r hr
    refine ⟨-(r⁻¹ • y), ?_⟩
    simpa [smul_smul, ne_of_gt hr, hscale y r hr] using hy
  obtain ⟨q, hq⟩ := exists_equality_line hc hp' hm'
  exact ⟨q, eq_affine_of_equality_line hc q hq⟩

end Submission.Obl.iharm_liouville
