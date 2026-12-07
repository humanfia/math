import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.IMO2026P2.antiparallel_R3`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.IMO2026P2__antiparallel_R3`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/IMO2026P2__antiparallel_R3/`
belong to this obligation.

Two independent facts, one per conjunct.

**Sign.** Let `cr u v := u 0 * v 1 - u 1 * v 0` and `cr0 := cr (A - B) (C - B)`.
From `hABC` we get `cr0 ≠ 0`. Write `K = α • B + β • M + γ • C` with
`α, β, γ > 0` and `α + β + γ = 1` (strict barycentric coordinates from `hK`),
and use `hLangle`, which reads `L - C = s • (A - C) + t • (K - C)` with
`s, t > 0`. With `M - B = (1/2) • (A - B)` and the midpoint identities:

- `K - M = α • (B - M) + γ • (C - M)` and `cr (B - M) (C - M) = -(1/2) * cr0`,
  so `cr (B - M) (K - M) = -(γ / 2) * cr0`;
- `K - C = α • (B - C) + β • (M - C)` and, since `cr (B - C) (A - C) = cr0` and
  `cr (M - C) (A - C) = cr0 / 2`, we get `cr (K - C) (A - C) = cr0 * (α + β / 2)`;
  using `L - C = s • (A - C) + t • (K - C)` then gives
  `cr (K - C) (L - C) = s * cr0 * (α + β / 2)`.

Their product is `-s * (α + β / 2) * (γ / 2) * cr0 ^ 2 < 0` because
`s, α + β / 2, γ / 2 > 0` and `cr0 ^ 2 > 0` (from `cr0 ≠ 0`).

**Cosine.** By `EuclideanGeometry.angle`'s definition, `h3` is
`angle (L - C) (K - C) = angle (B - M) (K - M)`. From
`cos_angle_mul_norm_mul_norm`,
`inner (K - C) (L - C) = cos θ * ‖L - C‖ * ‖K - C‖` and
`inner (B - M) (K - M) = cos θ * ‖B - M‖ * ‖K - M‖` with
`θ = angle (L - C) (K - C) = angle (B - M) (K - M)`, so both sides of the
required equality equal `cos θ * ‖L - C‖ * ‖K - C‖ * ‖B - M‖ * ‖K - M‖`
(up to commutativity/associativity of multiplication).
-/

namespace Submission.Obl.IMO2026P2__antiparallel_R3

abbrev Plane := IMO2026P2.Plane

/-- The 2-D cross product (determinant) `u₀ v₁ - u₁ v₀`. -/
abbrev cr (u v : Plane) : ℝ := u 0 * v 1 - u 1 * v 0

/-- Basic algebra of `cr`: additivity and homogeneity in each slot. -/
lemma cr_add_left (u v w : Plane) : cr (u + v) w = cr u w + cr v w := by
  simp [cr]; ring
lemma cr_add_right (u v w : Plane) : cr u (v + w) = cr u v + cr u w := by
  simp [cr]; ring
lemma cr_smul_left (r : ℝ) (u v : Plane) : cr (r • u) v = r * cr u v := by
  simp [cr]; ring
lemma cr_smul_right (r : ℝ) (u v : Plane) : cr u (r • v) = r * cr u v := by
  simp [cr]; ring
lemma cr_neg_left (u v : Plane) : cr (-u) v = -cr u v := by
  simp [cr]; ring
lemma cr_neg_right (u v : Plane) : cr u (-v) = -cr u v := by
  simp [cr]; ring
lemma cr_sub_left (u v w : Plane) : cr (u - v) w = cr u w - cr v w := by
  simp [cr]; ring
lemma cr_sub_right (u v w : Plane) : cr u (v - w) = cr u v - cr u w := by
  simp [cr]; ring
lemma cr_self (u : Plane) : cr u u = 0 := by
  simp [cr]; ring
lemma cr_antisym (u v : Plane) : cr v u = -cr u v := by
  simp [cr]; ring

end Submission.Obl.IMO2026P2__antiparallel_R3

open Submission.Obl.IMO2026P2__antiparallel_R3

/- Private proof helpers. -/

/-- A `Fin 2` index is either `0` or `1`. -/
private lemma fin2_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  by_cases hv : i.val = 0
  · left
    rw [Fin.ext_iff]
    simp [hv]
  · right
    have hv1 : i.val = 1 := by
      have : i.val < 2 := i.isLt
      omega
    rw [Fin.ext_iff]
    simp [hv1]

/-- In the plane, if `cr u v = 0` and `u ≠ 0`, then `v` is a scalar multiple of `u`. -/
private lemma dep_of_cr0 (u v : Plane) (hu : u ≠ 0) (hcr : cr u v = 0) : ∃ r : ℝ, v = r • u := by
  have hcr' : u 0 * v 1 = u 1 * v 0 := by
    have h : u 0 * v 1 - u 1 * v 0 = 0 := by simpa [cr] using hcr
    exact sub_eq_zero.mp h
  by_cases hu0 : u 0 = 0
  · -- u 0 = 0, so u 1 ≠ 0 (since u ≠ 0)
    have hu1 : u 1 ≠ 0 := by
      by_contra h
      have h1 : u 1 = 0 := by simpa using h
      have h0 : u = 0 := by ext i; fin_cases i <;> simp [hu0, h1]
      exact hu h0
    have hv0 : v 0 = 0 := by
      have h : u 1 * v 0 = 0 := by
        calc
          u 1 * v 0 = u 0 * v 1 := by rw [← hcr']
          _ = 0 := by rw [hu0, zero_mul]
      have h' : u 1 * v 0 = u 1 * 0 := by rw [h, mul_zero]
      exact mul_left_cancel₀ hu1 h'
    use v 1 / u 1
    ext i
    rcases fin2_eq_zero_or_one i with (hi | hi1)
    · subst hi
      simp [PiLp.smul_apply, smul_eq_mul, hu0, hv0]
    · subst hi1
      simp only [PiLp.smul_apply, smul_eq_mul]
      field_simp [hu1]
  · -- u 0 ≠ 0
    use v 0 / u 0
    ext i
    rcases fin2_eq_zero_or_one i with (hi | hi1)
    · subst hi
      simp only [PiLp.smul_apply, smul_eq_mul]
      field_simp [hu0]
    · subst hi1
      simp only [PiLp.smul_apply, smul_eq_mul]
      field_simp [hu0]
      rw [mul_comm (v 1) (u 0), mul_comm (v 0) (u 1)]
      exact hcr'

/-- `A, B, C` not collinear implies `cr (A - B) (C - B) ≠ 0`. -/
private lemma cr0ne0 (A B C : Plane) (hABC : ¬ Collinear ℝ ({A, B, C} : Set Plane)) :
    cr (A - B) (C - B) ≠ 0 := by
  intro h0
  apply hABC
  rw [collinear_iff_of_mem (show B ∈ ({A, B, C} : Set Plane) by simp)]
  by_cases hab : A = B
  · use C - B
    intro p hp
    rcases hp with (hA | hB | hC)
    · -- p = A = B
      use 0
      rw [hA, vadd_eq_add]
      simp [hab]
    · -- p = B
      use 0
      rw [hB, vadd_eq_add]
      simp
    · -- p = C
      use 1
      rw [hC, vadd_eq_add, one_smul]
      exact (sub_add_cancel C B).symm
  · use A - B
    have huAB : A - B ≠ 0 := by
      intro h
      apply hab
      rw [← sub_eq_zero, h]
    have hdep : ∃ r : ℝ, C - B = r • (A - B) := dep_of_cr0 (A - B) (C - B) huAB h0
    rcases hdep with ⟨r, hr⟩
    intro p hp
    rcases hp with (hA | hB | hC)
    · -- p = A
      use 1
      rw [hA, vadd_eq_add, one_smul]
      exact (sub_add_cancel A B).symm
    · -- p = B
      use 0
      rw [hB, vadd_eq_add]
      simp
    · -- p = C
      use r
      rw [hC, vadd_eq_add, ← hr]
      exact (sub_add_cancel C B).symm

theorem Submission.IMO2026P2.antiparallel_R3 : ∀ (A B C K L M N : IMO2026P2.Plane) (hABC : ¬ Collinear ℝ ({A, B, C} : Set IMO2026P2.Plane)) (hM : M = midpoint ℝ A B) (hN : N = midpoint ℝ A C) (hK : IMO2026P2.InsideTriangle B M C K) (hL : IMO2026P2.InsideTriangle B N C L) (hKangle : IMO2026P2.InsideAngle L B A K) (hLangle : IMO2026P2.InsideAngle A C K L) (h1 : EuclideanGeometry.angle K B A = EuclideanGeometry.angle A C L) (h2 : EuclideanGeometry.angle L B K = EuclideanGeometry.angle L N C) (h3 : EuclideanGeometry.angle L C K = EuclideanGeometry.angle B M K), ((K - C) 0 * (L - C) 1 - (K - C) 1 * (L - C) 0) * ((B - M) 0 * (K - M) 1 - (B - M) 1 * (K - M) 0) < 0 ∧ inner ℝ (K - C) (L - C) * ‖B - M‖ * ‖K - M‖ = inner ℝ (B - M) (K - M) * ‖K - C‖ * ‖L - C‖ := by
  intro A B C K L M N hABC hM hN hK hL hKangle hLangle h1 h2 h3
  -- K's strict barycentric coordinates in the triangle B M C.
  rcases hK with ⟨α, β, γ, hα, hβ, hγ, hsumK, hKp⟩
  -- hLangle: L - C = s • (A - C) + t • (K - C), s, t > 0.
  rcases hLangle with ⟨s, t, hs, ht, hLp⟩
  constructor
  · -- sign: cr (K - C) (L - C) * cr (B - M) (K - M) < 0
    change cr (K - C) (L - C) * cr (B - M) (K - M) < 0
    set cr0 : ℝ := cr (A - B) (C - B) with hcr0def
    have hcr0ne0 : cr0 ≠ 0 := cr0ne0 A B C hABC
    -- midpoint half-vector facts
    have hBM : B - M = -(1 / 2 : ℝ) • (A - B) := by
      have h1 : M - B = (1 / 2 : ℝ) • (A - B) := by
        rw [hM, midpoint_sub_right, show (⅟2 : ℝ) = (1 / 2 : ℝ) from by norm_num]
      rw [show B - M = -(M - B) from by abel, h1]
      simp [neg_smul]
    have hCM : C - M = (C - B) - (1 / 2 : ℝ) • (A - B) := by
      rw [hM, midpoint_eq_smul_add, show (⅟2 : ℝ) = (1 / 2 : ℝ) from by norm_num]
      ext i
      simp [PiLp.smul_apply, smul_eq_mul]
      ring
    have hMC : M - C = (1 / 2 : ℝ) • (A - B) - (C - B) := by
      rw [hM, midpoint_eq_smul_add, show (⅟2 : ℝ) = (1 / 2 : ℝ) from by norm_num]
      ext i
      simp [PiLp.smul_apply, smul_eq_mul]
      ring
    -- barycentric differences of K
    have hKM : K - M = α • (B - M) + γ • (C - M) := by
      have hM' : M = (α + β + γ) • M := by rw [hsumK, one_smul]
      rw [sub_eq_iff_eq_add, hKp,
          congrArg (fun Z : Plane => α • (B - M) + γ • (C - M) + Z) hM',
          show α • (B - M) = α • B - α • M from by rw [smul_sub],
          show γ • (C - M) = γ • C - γ • M from by rw [smul_sub],
          add_smul, add_smul]
      abel
    have hKC : K - C = α • (B - C) + β • (M - C) := by
      have hC : C = (α + β + γ) • C := by rw [hsumK, one_smul]
      rw [sub_eq_iff_eq_add, hKp,
          congrArg (fun Z : Plane => α • (B - C) + β • (M - C) + Z) hC,
          show α • (B - C) = α • B - α • C from by rw [smul_sub],
          show β • (M - C) = β • M - β • C from by rw [smul_sub],
          add_smul, add_smul]
      abel
    -- cr identities
    have hcrBCAC : cr (B - C) (A - C) = cr0 := by
      have hBC : B - C = (B - A) + (A - C) := by abel
      have hBA : B - A = -(A - B) := by abel
      have hAC : A - C = (A - B) - (C - B) := by abel
      rw [hBC, hBA, cr_add_left (-(A - B)) (A - C) (A - C), cr_self (A - C),
          cr_neg_left (A - B) (A - C), hAC,
          cr_sub_right (A - B) (A - B) (C - B), cr_self (A - B), ← hcr0def]
      ring
    have hcrBMCM : cr (B - M) (C - M) = -(1 / 2 : ℝ) * cr0 := by
      rw [hBM, hCM,
          cr_smul_left (-(1 / 2 : ℝ)) (A - B) ((C - B) - (1 / 2 : ℝ) • (A - B)),
          cr_sub_right (A - B) (C - B) ((1 / 2 : ℝ) • (A - B)),
          cr_smul_right (1 / 2 : ℝ) (A - B) (A - B), cr_self (A - B), ← hcr0def]
      ring
    have hcrBMKM : cr (B - M) (K - M) = -(γ / 2) * cr0 := by
      rw [hKM, cr_add_right (B - M) (α • (B - M)) (γ • (C - M)),
          cr_smul_right α (B - M) (B - M), cr_smul_right γ (B - M) (C - M),
          cr_self (B - M)]
      rw [hcrBMCM]
      ring
    have hcrMCAC : cr (M - C) (A - C) = cr0 / 2 := by
      have hAC : A - C = (A - B) - (C - B) := by abel
      rw [hMC, hAC,
          cr_sub_left ((1 / 2 : ℝ) • (A - B)) (C - B) ((A - B) - (C - B)),
          cr_smul_left (1 / 2 : ℝ) (A - B) ((A - B) - (C - B)),
          cr_sub_right (A - B) (A - B) (C - B), cr_self (A - B),
          cr_sub_right (C - B) (A - B) (C - B), cr_self (C - B),
          cr_antisym (A - B) (C - B), ← hcr0def]
      ring
    have hcrKCAC : cr (K - C) (A - C) = cr0 * (α + β / 2) := by
      rw [hKC, cr_add_left (α • (B - C)) (β • (M - C)) (A - C),
          cr_smul_left α (B - C) (A - C), cr_smul_left β (M - C) (A - C),
          hcrBCAC, hcrMCAC]
      ring
    have hcrKCLC : cr (K - C) (L - C) = s * cr0 * (α + β / 2) := by
      rw [hLp, cr_add_right (K - C) (s • (A - C)) (t • (K - C)),
          cr_smul_right s (K - C) (A - C), cr_smul_right t (K - C) (K - C),
          cr_self (K - C), hcrKCAC]
      ring
    -- combine: the product is a negative multiple of cr0 ^ 2
    have hprod : cr (K - C) (L - C) * cr (B - M) (K - M) =
        -(s * (α + β / 2) * (γ / 2) * cr0 ^ 2) := by
      rw [hcrKCLC, hcrBMKM]
      ring
    have hsq : 0 < cr0 ^ 2 := by
      rw [sq_pos_iff]
      exact hcr0ne0
    have hpos : 0 < s * (α + β / 2) * (γ / 2) * cr0 ^ 2 := by
      have h1 : 0 < α + β / 2 := add_pos hα (div_pos hβ (by norm_num))
      have h2 : 0 < γ / 2 := div_pos hγ (by norm_num)
      have h3 : 0 < s * (α + β / 2) := mul_pos hs h1
      have h4 : 0 < s * (α + β / 2) * (γ / 2) := mul_pos h3 h2
      exact mul_pos h4 hsq
    rw [hprod]
    linarith [hpos]
  · -- cosine: both sides equal cos θ * ‖L - C‖ * ‖K - C‖ * ‖B - M‖ * ‖K - M‖
    have hLCK : InnerProductGeometry.angle (L - C) (K - C) = EuclideanGeometry.angle L C K := by
      simp only [EuclideanGeometry.angle, vsub_eq_sub]
    have hBMK : InnerProductGeometry.angle (B - M) (K - M) = EuclideanGeometry.angle B M K := by
      simp only [EuclideanGeometry.angle, vsub_eq_sub]
    have h3' : InnerProductGeometry.angle (L - C) (K - C) =
        InnerProductGeometry.angle (B - M) (K - M) :=
      hLCK.symm.trans (h3.trans hBMK)
    have hL1 : inner ℝ (K - C) (L - C) =
        Real.cos (InnerProductGeometry.angle (L - C) (K - C)) * ‖L - C‖ * ‖K - C‖ := by
      have : inner ℝ (K - C) (L - C) = inner ℝ (L - C) (K - C) := by
        rw [real_inner_comm]
      rw [this, ← InnerProductGeometry.cos_angle_mul_norm_mul_norm (L - C) (K - C)]
      ring
    have hL2 : inner ℝ (B - M) (K - M) =
        Real.cos (InnerProductGeometry.angle (B - M) (K - M)) * ‖B - M‖ * ‖K - M‖ := by
      rw [← InnerProductGeometry.cos_angle_mul_norm_mul_norm (B - M) (K - M)]
      ring
    rw [hL1, hL2, h3']
    ring
