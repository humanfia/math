import Submission.Port.RealIrreducible
import Submission.Obl.normalized_fatou_coordinates_five.Abstract

/-!
# Asymptotics of the normalized Fatou coordinate

On top of o012's construction (`Good`, `phi`), we prove:
* `‖phi u - psi u‖ ≤ 16 K / (2 rho u - 1)` on the petal (`Good.norm_phi_sub_psi_le_rho`), so the
  Fatou coordinate is `psi + o(1)` far out;
* every value `η` far out is taken by `phi` within `r` of `η` as soon as `2 ‖η - phi η‖ ≤ r`
  and the ball of radius `2 r` around `η` lies in the good region (`Good.exists_phi_eq_near`).
-/

open Complex Metric Set Filter Topology
open scoped ComplexConjugate

namespace Submission.Obl.transit_repelling_asymptotics

open Submission.Obl.normalized_fatou_coordinates_five

/-- `1 / x² ≤ 1 / (x - 1) - 1 / x` for `x > 1`. -/
theorem inv_sq_le_telescope {x : ℝ} (hx : 1 < x) : 1 / x ^ 2 ≤ 1 / (x - 1) - 1 / x := by
  have h1 : 0 < x - 1 := by linarith
  have h2 : 0 < x := by linarith
  rw [div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Partial sums of `1 / (A + n)²` are at most `1 / (A - 1)`. -/
theorem sum_range_inv_sq_le {A : ℝ} (hA : 1 < A) (N : ℕ) :
    ∑ n ∈ Finset.range N, 1 / (A + n) ^ 2 ≤ 1 / (A - 1) := by
  have key : ∀ N : ℕ,
      ∑ n ∈ Finset.range N, 1 / (A + n) ^ 2 ≤ 1 / (A - 1) - 1 / (A + N - 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have h1 : 1 < A + N := by
        have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
        linarith
      have h2 := inv_sq_le_telescope h1
      push_cast
      have h3 : A + N - 1 = A + (N : ℝ) - 1 := rfl
      have h4 : A + ((N : ℝ) + 1) - 1 = A + N := by ring
      rw [h4]
      linarith
  have hpos : 0 < 1 / (A + N - 1) := by
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    apply div_pos one_pos
    linarith
  linarith [key N]

theorem summable_inv_sq {A : ℝ} (hA : 1 < A) : Summable (fun n : ℕ => 1 / (A + n) ^ 2) := by
  apply summable_of_sum_range_le (c := 1 / (A - 1))
  · intro n
    positivity
  · exact sum_range_inv_sq_le hA

theorem tsum_inv_sq_le {A : ℝ} (hA : 1 < A) : ∑' n : ℕ, 1 / (A + n) ^ 2 ≤ 1 / (A - 1) := by
  apply Real.tsum_le_of_sum_range_le
  · intro n
    positivity
  · exact sum_range_inv_sq_le hA

section

variable {G : ℂ → ℂ} {e : ℂ} {R1 R K : ℝ}

/-- The Fatou coordinate is `psi + O(1 / rho)` on the petal. -/
theorem good_norm_phi_sub_psi_le_rho (h : Good G e R1 R K) {u : ℂ} (hu : u ∈ petal R) :
    ‖phi G e u - psi e u‖ ≤ 16 * K / (2 * rho u - 1) := by
  have hR := h.eight_le
  have hK := h.K_nonneg
  have hrho : R < rho u := hu
  have hA : 1 < 2 * rho u := by linarith
  have hb : ∀ n : ℕ, ‖dterm G e n u‖ ≤ 16 * K * (1 / (2 * rho u + n) ^ 2) := by
    intro n
    have hv := h.iterate_mem hu n
    have h1 : dterm G e n u =
        psi e (G (G ((Fmap G)^[n] u))) - psi e ((Fmap G)^[n] u) - 1 := by
      rw [dterm, Function.iterate_succ_apply']
      rfl
    rw [h1]
    refine (h.delta _ hv).trans ?_
    have h2 := h.iterate_rho hu n
    have h3 := rho_le_two_mul_norm ((Fmap G)^[n] u)
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h4 : (2 * rho u + n) / 4 ≤ ‖(Fmap G)^[n] u‖ := by linarith
    have h5 : 0 < (2 * rho u + n) / 4 := by linarith
    calc K / ‖(Fmap G)^[n] u‖ ^ 2 ≤ K / ((2 * rho u + n) / 4) ^ 2 := by
          apply div_le_div_of_nonneg_left hK (by positivity)
          exact pow_le_pow_left₀ h5.le h4 2
      _ = 16 * K * (1 / (2 * rho u + n) ^ 2) := by
          field_simp
          ring
  have hs : HasSum (fun n : ℕ => 16 * K * (1 / (2 * rho u + n) ^ 2))
      (∑' n : ℕ, 16 * K * (1 / (2 * rho u + n) ^ 2)) :=
    ((summable_inv_sq hA).mul_left (16 * K)).hasSum
  have h1 : phi G e u - psi e u = ∑' n : ℕ, dterm G e n u := by
    rw [phi]
    ring
  rw [h1]
  refine (tsum_of_norm_bounded hs hb).trans ?_
  rw [tsum_mul_left]
  calc 16 * K * ∑' n : ℕ, 1 / (2 * rho u + n) ^ 2 ≤ 16 * K * (1 / (2 * rho u - 1)) :=
        mul_le_mul_of_nonneg_left (tsum_inv_sq_le hA) (by positivity)
    _ = 16 * K / (2 * rho u - 1) := by ring

/-- Every value `η` is taken near `η`, if the ball of radius `2 r` around `η` lies in the good
region and `2 ‖η - phi η‖ ≤ r`. -/
theorem good_exists_phi_eq_near (h : Good G e R1 R K) :
    ∃ R' : ℝ, 2 * R + 1 ≤ R' ∧ ∀ (η : ℂ) (r : ℝ), 0 < r → R' + 2 * r ≤ rho η →
      2 * ‖η - phi G e η‖ ≤ r → ∃ u ∈ petal R, phi G e u = η ∧ ‖u - η‖ ≤ r := by
  obtain ⟨R', hR', hgood⟩ := h.exists_good_region
  have hR := h.eight_le
  refine ⟨R', hR', fun η r hr hrho hclose => ?_⟩
  have hballgood : ∀ v ∈ closedBall η r, R' ≤ rho v := by
    intro v hv
    rw [mem_closedBall, dist_eq_norm] at hv
    have h1 := (abs_le.mp (abs_rho_sub_le v η)).1
    linarith
  obtain ⟨u, hu, hphi⟩ := exists_eq_of_deriv hr (fun v hv => hgood v (hballgood v hv))
    (by linarith : ‖η - phi G e η‖ ≤ r / 2)
  refine ⟨u, ?_, hphi, ?_⟩
  · rw [mem_petal]
    have := hballgood u hu
    linarith
  · rw [mem_closedBall, dist_eq_norm] at hu
    exact hu

end

end Submission.Obl.transit_repelling_asymptotics
