-- Adapted from session x0233's o103 helper `SphereFlow__Rounding__near_round_metric/Algebra.lean`
-- (o103 branch x0233, commit ae0dd02; shared in its 2026-10-12T00:32Z post), namespace renamed.
import Submission.Obl.SphereFlow__Ricci__sectional_full_tensor_bound.Algebra

namespace Submission.Obl.SphereFlow__NearRound__round_metric_of_precompact_family

open Submission.Obl.SphereFlow__Ricci__sectional_full_tensor_bound

section Algebra

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

local instance : AddCommGroup (V →ₗ[ℝ] ℝ) := LinearMap.addCommGroup
local instance : AddCommGroup (V →ₗ[ℝ] V →ₗ[ℝ] ℝ) := LinearMap.addCommGroup
local instance : AddCommGroup (V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) := LinearMap.addCommGroup

/-- The curvature form of sectional curvature one, with the connection convention. -/
noncomputable def roundForm :
    V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun a b =>
    LinearMap.mk₂ ℝ (fun c d => inner ℝ b c * inner ℝ a d - inner ℝ a c * inner ℝ b d)
      (fun c c' d => by simp [inner_add_right]; ring)
      (fun t c d => by simp [inner_smul_right]; ring)
      (fun c d d' => by simp [inner_add_right]; ring)
      (fun t c d => by simp [inner_smul_right]; ring))
    (fun a a' b => by ext c d; simp [inner_add_left]; ring)
    (fun t a b => by ext c d; simp [inner_smul_left]; ring)
    (fun a b b' => by ext c d; simp [inner_add_left]; ring)
    (fun t a b => by ext c d; simp [inner_smul_left]; ring)

lemma roundForm_apply (a b c d : V) :
    roundForm a b c d = inner ℝ b c * inner ℝ a d - inner ℝ a c * inner ℝ b d := rfl

lemma roundForm_first (a b c d : V) :
    roundForm a b c d = -roundForm b a c d := by
  simp only [roundForm_apply]
  ring

lemma roundForm_last (a b c d : V) :
    roundForm a b c d = -roundForm a b d c := by
  simp only [roundForm_apply]
  ring

lemma roundForm_cyclic (a b c d : V) :
    roundForm a b c d + roundForm b c a d + roundForm c a b d = 0 := by
  simp only [roundForm_apply]
  rw [real_inner_comm b a, real_inner_comm c a, real_inner_comm c b]
  ring

variable (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
  (hfirst : ∀ a b c d, R a b c d = -R b a c d)
  (hlast : ∀ a b c d, R a b c d = -R a b d c)

include hfirst hlast

/-- Sectional closeness controls the curvature numerator of an arbitrary pair.
The bound uses the original vectors and hence is suitable for limits of metrics. -/
lemma sectional_defect_bound (κ η : ℝ) (hη : 0 ≤ η)
    (hsec : ∀ a b : V, inner ℝ a a = 1 → inner ℝ b b = 1 →
      inner ℝ a b = 0 → |R a b b a - κ| ≤ η) (a b : V) :
    |R a b b a - κ * (inner ℝ a a * inner ℝ b b - inner ℝ a b ^ 2)| ≤
      η * inner ℝ a a * inner ℝ b b := by
  let S : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ := R - κ • roundForm (V := V)
  have hf : ∀ a b c d, S a b c d = -S b a c d := by
    intro a b c d
    simp only [S, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hfirst a b c d, roundForm_first a b c d]
    ring
  have hl : ∀ a b c d, S a b c d = -S a b d c := by
    intro a b c d
    simp only [S, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hlast a b c d, roundForm_last a b c d]
    ring
  have hs : ∀ a b : V, inner ℝ a a = 1 → inner ℝ b b = 1 →
      inner ℝ a b = 0 → |S a b b a| ≤ η := by
    intro a b ha hb hab
    simpa only [S, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, roundForm_apply, ha, hb, hab, one_mul,
      zero_mul, sub_zero, mul_one] using hsec a b ha hb hab
  have h := sectional_numerator_bound S hf hl η hη hs a b
  simp only [← real_inner_self_eq_norm_sq] at h
  simpa only [S, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, roundForm_apply, real_inner_comm b a,
    mul_comm (inner ℝ b b) (inner ℝ a a), sq] using h

/-- Polarization controls the full difference from the unit round tensor. -/
lemma tensor_defect_bound
    (hcyc : ∀ a b c d, R a b c d + R b c a d + R c a b d = 0)
    (κ η : ℝ) (hη : 0 ≤ η)
    (hsec : ∀ a b : V, inner ℝ a a = 1 → inner ℝ b b = 1 →
      inner ℝ a b = 0 → |R a b b a - κ| ≤ η) (a b c d : V) :
    |R a b c d - κ * roundForm a b c d| ≤ (8 * η) * ‖a‖ * ‖b‖ * ‖c‖ * ‖d‖ := by
  let S : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ := R - κ • roundForm (V := V)
  change |S a b c d| ≤ _
  apply full_curvature_bound S (K := η)
  · intro a b c d
    simp only [S, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hfirst a b c d, roundForm_first a b c d]
    ring
  · intro a b c d
    simp only [S, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hlast a b c d, roundForm_last a b c d]
    ring
  · intro a b c d
    simp only [S, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    linear_combination hcyc a b c d - κ * roundForm_cyclic a b c d
  · exact hη
  · intro a b ha hb hab
    simpa only [S, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, roundForm_apply, ha, hb, hab, one_mul,
      zero_mul, sub_zero, mul_one] using hsec a b ha hb hab

end Algebra

end Submission.Obl.SphereFlow__NearRound__round_metric_of_precompact_family
