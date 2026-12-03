/- Adapted from: here:o163
Original code by x0596, motivated by x0597's coarse-excess observation. -/

import Submission.Lib.BR3Incidence

/-! Interpolating a packing bound and a fan Frostman bound gives a power of
the coarse fan excess, using the accepted truncated-energy and Cauchy bounds. -/

namespace Submission.Lib.BR3CloudSelection

open Finset
open Submission.Lib.BR3Incidence

theorem pair_bound_interpolation {z A B θ : ℝ} (hz : 0 ≤ z)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hA : z ≤ A) (hB : z ≤ B) :
    z ≤ A^θ*B^(1-θ) := by
  by_cases hz0 : z = 0
  · rw [hz0]
    exact mul_nonneg (Real.rpow_nonneg (hz.trans hA) _) (Real.rpow_nonneg (hz.trans hB) _)
  have hzp : 0 < z := lt_of_le_of_ne hz (Ne.symm hz0)
  calc
    z = z^(θ+(1-θ)) := by rw [show θ+(1-θ) = 1 by ring, Real.rpow_one]
    _ = z^θ*z^(1-θ) := Real.rpow_add hzp _ _
    _ ≤ A^θ*B^(1-θ) := mul_le_mul
      (Real.rpow_le_rpow hz hA hθ) (Real.rpow_le_rpow hz hB (by linarith))
      (Real.rpow_nonneg hz _) (Real.rpow_nonneg (hz.trans hA) _)

/-- The two collision estimates interpolate to a strictly larger distance
exponent than the fan exponent `s`, while keeping their population factors. -/
theorem distance_pair_interpolation {z A B θ s r : ℝ}
    (hz : 0 ≤ z) (hA : 0 ≤ A) (hB : 0 ≤ B) (hr : 0 < r)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hlinear : z ≤ A*r^(-1 : ℝ)) (hfan : z ≤ B*r^(-s)) :
    z ≤ (A^θ*B^(1-θ))*r^(-(θ+s*(1-θ))) := by
  have hh := pair_bound_interpolation hz hθ hθ1 hlinear hfan
  have hp : (r^(-1 : ℝ))^θ*(r^(-s))^(1-θ) = r^(-(θ+s*(1-θ))) := by
    rw [← Real.rpow_mul hr.le, ← Real.rpow_mul hr.le, ← Real.rpow_add hr]
    congr 1
    ring
  calc
    z ≤ (A*r^(-1 : ℝ))^θ*(B*r^(-s))^(1-θ) := hh
    _ = (A^θ*B^(1-θ))*((r^(-1 : ℝ))^θ*(r^(-s))^(1-θ)) := by
      rw [Real.mul_rpow hA (Real.rpow_nonneg hr.le _),
        Real.mul_rpow hB (Real.rpow_nonneg hr.le _)]
      ring
    _ = _ := by rw [hp]

/-- A conditional coarse-excess gain for an arbitrary finite family. The two
geometric pair bounds are hypotheses; all energy summation and cancellation is
proved here. With `A=O(1)` and `B=O(K*Delta^s)`, the union lower bound gains a
power `θ` of `K*Delta^s`. The point dimension need only exceed
`θ+s*(1-θ)`, so `θ=(d-s)/(2*(1-s))` is available for `s<d<1`. -/
theorem interpolated_union_bound {E L : Type*} [PseudoMetricSpace E] [DecidableEq L]
    (P : Finset E) (T : E → Finset L) (hP : P.Nonempty)
    {ρ d C θ s A B M : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hC : 1 ≤ C) (hNC : Nonconcentrated ρ d C P)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (ht : 0 ≤ θ+s*(1-θ)) (htd : θ+s*(1-θ) < d)
    (hmass : ∀ x ∈ P, M ≤ ((T x).card : ℝ))
    (hlinear : ∀ x ∈ P, ∀ y ∈ P, (((T x) ∩ (T y)).card : ℝ) ≤
      A*(clippedDistance ρ x y)^(-1 : ℝ))
    (hfan : ∀ x ∈ P, ∀ y ∈ P, (((T x) ∩ (T y)).card : ℝ) ≤
      B*(clippedDistance ρ x y)^(-s)) :
    M^2 ≤ (A^θ*B^(1-θ))*C*energyConstant d (θ+s*(1-θ)) * (P.biUnion T).card := by
  classical
  let Z := A^θ*B^(1-θ)
  let t := θ+s*(1-θ)
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hrow (x : E) (hx : x ∈ P) :
      (∑ y ∈ P, (((T x) ∩ (T y)).card : ℝ)) ≤ Z*(C*P.card*energyConstant d t) := by
    have he : (∑ y ∈ P, (clippedDistance ρ x y)^(-t)) ≤ C*P.card*energyConstant d t := by
      rw [← sum_coe_sort P (fun y => (clippedDistance ρ x y)^(-t))]
      exact hNC.clipped_energy hρ hρ1 hC ht htd x
    calc
      _ ≤ ∑ y ∈ P, Z*(clippedDistance ρ x y)^(-t) := by
        apply sum_le_sum
        intro y hy
        exact distance_pair_interpolation (Nat.cast_nonneg _) hA hB
          (hρ.trans_le (clippedDistance_bounds hρ1 x y).1) hθ hθ1
          (hlinear x hx y hy) (hfan x hx y hy)
      _ = Z*∑ y ∈ P, (clippedDistance ρ x y)^(-t) := (mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left he hZ
  have htotal : (∑ x ∈ P, ∑ y ∈ P, (((T x) ∩ (T y)).card : ℝ)) ≤
      Z*C*energyConstant d t*(P.card : ℝ)^2 := by
    calc
      _ ≤ ∑ _x ∈ P, Z*(C*P.card*energyConstant d t) := sum_le_sum hrow
      _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring
  have hm : M*(P.card : ℝ) ≤ ∑ x ∈ P, ((T x).card : ℝ) := by
    calc
      _ = ∑ _x ∈ P, M := by simp [mul_comm]
      _ ≤ _ := sum_le_sum hmass
  have hh : M^2*(P.card : ℝ)^2 ≤
      (Z*C*energyConstant d t*(P.biUnion T).card)*(P.card : ℝ)^2 := by
    calc
      _ = (M*(P.card : ℝ))^2 := by ring
      _ ≤ (∑ x ∈ P, ((T x).card : ℝ))^2 :=
        pow_le_pow_left₀ (by positivity) hm 2
      _ ≤ ((P.biUnion T).card : ℝ)*∑ x ∈ P, ∑ y ∈ P,
        (((T x) ∩ (T y)).card : ℝ) := incidence_cauchy P T
      _ ≤ ((P.biUnion T).card : ℝ)*(Z*C*energyConstant d t*(P.card : ℝ)^2) :=
        mul_le_mul_of_nonneg_left htotal (Nat.cast_nonneg _)
      _ = _ := by ring
  exact (mul_le_mul_iff_of_pos_right (sq_pos_of_pos (Nat.cast_pos.mpr hP.card_pos))).mp hh

/-- The explicit coarse-fan excess power. Interpolation uses half the endpoint
gain, which avoids a separate crossover-scale summation. -/
theorem coarse_excess_gain {E L : Type*} [PseudoMetricSpace E] [DecidableEq L]
    (P : Finset E) (T : E → Finset L) (hP : P.Nonempty)
    {ρ Δ d C s H K : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hΔ : 0 < Δ)
    (hs : 0 < s) (hsd : s < d) (hd : d < 1)
    (hC : 1 ≤ C) (hNC : Nonconcentrated ρ d C P) (hH : 0 < H) (hK : 0 < K)
    (hmass : ∀ x ∈ P, K ≤ ((T x).card : ℝ))
    (hlinear : ∀ x ∈ P, ∀ y ∈ P, (((T x) ∩ (T y)).card : ℝ) ≤
      H*(clippedDistance ρ x y)^(-1 : ℝ))
    (hfan : ∀ x ∈ P, ∀ y ∈ P, (((T x) ∩ (T y)).card : ℝ) ≤
      (H*K*Δ^s)*(clippedDistance ρ x y)^(-s)) :
    K*Δ^(-s)*(K*Δ^s)^((d-s)/(2*(1-s))) ≤
      H*C*energyConstant d ((s+d)/2)*(P.biUnion T).card := by
  let θ := (d-s)/(2*(1-s))
  have hs1 : s < 1 := hsd.trans hd
  have hden : 0 < 2*(1-s) := by linarith
  have hθ : 0 < θ := div_pos (sub_pos.mpr hsd) hden
  have hθ1 : θ ≤ 1 := by
    dsimp [θ]
    apply (div_le_iff₀ hden).mpr
    linarith
  have ht : θ+s*(1-θ) = (s+d)/2 := by
    dsimp [θ]
    field_simp [show 1-s ≠ 0 by linarith]
    ring
  have hX : 0 < K*Δ^s := mul_pos hK (Real.rpow_pos_of_pos hΔ _)
  have hpref : H^θ*(H*K*Δ^s)^(1-θ) = H*(K*Δ^s)^(1-θ) := by
    rw [show H*K*Δ^s = H*(K*Δ^s) by ring,
      Real.mul_rpow hH.le hX.le, ← mul_assoc, ← Real.rpow_add hH,
      show θ+(1-θ) = 1 by ring, Real.rpow_one]
  have hh := interpolated_union_bound P T hP hρ hρ1 hC hNC hθ.le hθ1 hH.le
    (show 0 ≤ H*K*Δ^s by positivity) hK.le
    (show 0 ≤ θ+s*(1-θ) by rw [ht]; linarith)
    (show θ+s*(1-θ) < d by rw [ht]; linarith)
    hmass hlinear hfan
  rw [ht, hpref] at hh
  have hfactor : (K*Δ^(-s)*(K*Δ^s)^θ)*(K*Δ^s)^(1-θ) = K^2 := by
    calc
      _ = K*Δ^(-s)*((K*Δ^s)^θ*(K*Δ^s)^(1-θ)) := by ring
      _ = K*Δ^(-s)*(K*Δ^s) := by
        rw [← Real.rpow_add hX, show θ+(1-θ) = 1 by ring, Real.rpow_one]
      _ = K^2*(Δ^(-s)*Δ^s) := by ring
      _ = K^2 := by rw [← Real.rpow_add hΔ, neg_add_cancel, Real.rpow_zero, mul_one]
  apply (mul_le_mul_iff_of_pos_right (Real.rpow_pos_of_pos hX (1-θ))).mp
  calc
    _ = K^2 := hfactor
    _ ≤ H*(K*Δ^s)^(1-θ)*C*energyConstant d ((s+d)/2)*(P.biUnion T).card := hh
    _ = _ := by ring

end Submission.Lib.BR3CloudSelection
