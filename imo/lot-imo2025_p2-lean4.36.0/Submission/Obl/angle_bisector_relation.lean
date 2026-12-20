import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.angle_bisector_relation`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.angle_bisector_relation`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/angle_bisector_relation/`
belong to this obligation.
-/

namespace Submission.Obl.angle_bisector_relation

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Reflection of `v` in the line spanned by `u`:
`σ(v) = (2 * (⟪v, u⟫ / ‖u‖ ^ 2)) • u - v`. -/
noncomputable def sigma (u v : V) : V := (2 * (inner ℝ v u / ‖u‖ ^ 2)) • u - v

/-- The reflection of `v` has the same scalar product with `u` as `v`. -/
lemma sigma_inner (u v : V) (hu : u ≠ 0) : inner ℝ (sigma u v) u = inner ℝ v u := by
  have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  simp only [sigma, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  field_simp
  ring

/-- The reflection is additive. -/
lemma sigma_add (u x y : V) : sigma u (x + y) = sigma u x + sigma u y := by
  simp only [sigma, inner_add_left, add_div]
  rw [mul_add, add_smul]
  abel

/-- The reflection commutes with negation. -/
lemma sigma_neg (u x : V) : sigma u (-x) = -sigma u x := by
  simp only [sigma, inner_neg_left, neg_div, mul_neg, neg_smul]
  abel

/-- The reflection is additive for differences. -/
lemma sigma_sub (u x y : V) : sigma u (x - y) = sigma u x - sigma u y := by
  rw [sub_eq_add_neg, sigma_add, sigma_neg, sub_eq_add_neg]

/-- The reflection is an involution. -/
lemma sigma_sigma (u v : V) (hu : u ≠ 0) : sigma u (sigma u v) = v := by
  have h : inner ℝ (sigma u v) u = inner ℝ v u := sigma_inner u v hu
  change (2 * (inner ℝ (sigma u v) u / ‖u‖ ^ 2)) • u - sigma u v = v
  rw [h]
  change (2 * (inner ℝ v u / ‖u‖ ^ 2)) • u - ((2 * (inner ℝ v u / ‖u‖ ^ 2)) • u - v) = v
  abel

end Submission.Obl.angle_bisector_relation

open Submission.Obl.angle_bisector_relation

theorem Submission.angle_bisector_relation : ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V], ∀ {r R : ℝ} {u a b e f : V}, u ≠ 0 → r ≠ 0 → R ≠ 0 → b = (2 * (inner ℝ a u / ‖u‖ ^ 2)) • u - a → r • (f - a) = R • (e - a) → e - ((2 * (inner ℝ e u / ‖u‖ ^ 2)) • u - e) = -(r / R) • (a - ((2 * (inner ℝ a u / ‖u‖ ^ 2)) • u - a)) → (2 * (inner ℝ (e - b) u / ‖u‖ ^ 2)) • u - (e - b) = (r / R) • (f - b) := by
  intro V _inst1 _inst2 r R u a b e f hu hr hR hb h4 h5
  -- `b = σ u a`
  have hb' : b = sigma u a := hb
  -- `h5` in terms of `σ`
  have h5' : e - sigma u e = -(r / R) • (a - sigma u a) := h5
  -- hence `σ u e = e + (r / R) • (a - b)`
  have h5e : sigma u e = e + (r / R) • (a - b) := by
    calc sigma u e = e - (e - sigma u e) := by abel
      _ = e - (-(r / R) • (a - sigma u a)) := by rw [h5']
      _ = e - (-(r / R) • (a - b)) := by rw [← hb']
      _ = e + (r / R) • (a - b) := by rw [neg_smul, sub_neg_eq_add]
  -- and `e - a = (r / R) • (f - a)`
  have h4' : e - a = (r / R) • (f - a) := by
    have h := congrArg (fun x : V => R⁻¹ • x) h4
    simp only [smul_smul] at h
    rw [inv_mul_cancel₀ hR, one_smul] at h
    rw [← h, div_eq_mul_inv, mul_comm r R⁻¹]
  -- `σ b = a`
  have hσb : sigma u b = a := by
    rw [hb', sigma_sigma u a hu]
  calc
    (2 * (inner ℝ (e - b) u / ‖u‖ ^ 2)) • u - (e - b)
        = sigma u (e - b) := rfl
    _ = sigma u e - sigma u b := sigma_sub u e b
    _ = sigma u e - a := by rw [hσb]
    _ = (e + (r / R) • (a - b)) - a := by rw [h5e]
    _ = (e - a) + (r / R) • (a - b) := by abel
    _ = (r / R) • (f - a) + (r / R) • (a - b) := by rw [h4']
    _ = (r / R) • (f - b) := by
          rw [← smul_add, show (f - a) + (a - b) = f - b by abel]
