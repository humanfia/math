import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.IMO2026P2.antiparallel_R1`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.IMO2026P2__antiparallel_R1`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/IMO2026P2__antiparallel_R1/`
belong to this obligation.

Two independent facts, one per conjunct.

**Sign.** Let `cr u v := u 0 * v 1 - u 1 * v 0` and `cr0 := cr (A - B) (C - B)`.
From `hABC` we get `cr0 ≠ 0` (if `cr (A - B) (C - B) = 0` then `C - B` is a
multiple of `A - B` when `A ≠ B`, and everything degenerates when `A = B`, so
`A, B, C` are collinear). Write `K = α • B + β • M + γ • C` and
`L = α' • B + β' • N + γ' • C` (strict barycentric coordinates from `hK`, `hL`).
Since `M - B = (1/2) • (A - B)` and `N - C = (1/2) • (A - C)`:

- `K - B = β • (M - B) + γ • (C - B)`, hence
  `cr (A - B) (K - B) = γ * cr0`;
- `L - C = α' • (B - C) + β' • (N - C)` and
  `cr (A - C) (B - C) = -cr0`, hence
  `cr (A - C) (L - C) = -α' * cr0`.

By antisymmetry, `cr (K - B) (A - B) = -γ * cr0` and
`cr (L - C) (A - C) = α' * cr0`, so their product is
`-γ * α' * cr0 ^ 2 < 0` because `γ, α' > 0` and `cr0 ≠ 0`.

**Cosine.** By `EuclideanGeometry.angle`'s definition, `h1` is
`angle (K - B) (A - B) = angle (A - C) (L - C)`. From
`cos_angle_mul_norm_mul_norm`, both sides of the required equality equal
`cos θ * ‖K - B‖ * ‖A - B‖ * ‖L - C‖ * ‖A - C‖` with
`θ = angle (K - B) (A - B)` (using symmetry of the inner product for the
second side), so it closes by commutativity/associativity of multiplication.
-/

namespace Submission.Obl.IMO2026P2__antiparallel_R1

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

end Submission.Obl.IMO2026P2__antiparallel_R1

open Submission.Obl.IMO2026P2__antiparallel_R1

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

theorem Submission.IMO2026P2.antiparallel_R1 : ∀ (A B C K L M N : IMO2026P2.Plane) (hABC : ¬ Collinear ℝ ({A, B, C} : Set IMO2026P2.Plane)) (hM : M = midpoint ℝ A B) (hN : N = midpoint ℝ A C) (hK : IMO2026P2.InsideTriangle B M C K) (hL : IMO2026P2.InsideTriangle B N C L) (hKangle : IMO2026P2.InsideAngle L B A K) (hLangle : IMO2026P2.InsideAngle A C K L) (h1 : EuclideanGeometry.angle K B A = EuclideanGeometry.angle A C L) (h2 : EuclideanGeometry.angle L B K = EuclideanGeometry.angle L N C) (h3 : EuclideanGeometry.angle L C K = EuclideanGeometry.angle B M K), ((K - B) 0 * (A - B) 1 - (K - B) 1 * (A - B) 0) * ((L - C) 0 * (A - C) 1 - (L - C) 1 * (A - C) 0) < 0 ∧ inner ℝ (K - B) (A - B) * ‖L - C‖ * ‖A - C‖ = inner ℝ (L - C) (A - C) * ‖K - B‖ * ‖A - B‖ := by
  intro A B C K L M N hABC hM hN hK hL hKangle hLangle h1 h2 h3
  rcases hK with ⟨α, β, γ, hα, hβ, hγ, hsumK, hKp⟩
  rcases hL with ⟨α', β', γ', hα', hβ', hγ', hsumL, hLp⟩
  -- midpoints as half-vectors
  have hMB : M - B = (1 / 2 : ℝ) • (A - B) := by
    rw [hM, midpoint_sub_right, show (⅟2 : ℝ) = (1 / 2 : ℝ) from by norm_num]
  have hNC : N - C = (1 / 2 : ℝ) • (A - C) := by
    rw [hN, midpoint_sub_right, show (⅟2 : ℝ) = (1 / 2 : ℝ) from by norm_num]
  -- barycentric differences
  have hKB : K - B = β • (M - B) + γ • (C - B) := by
    have hB : B = (α + β + γ) • B := by rw [hsumK, one_smul]
    rw [sub_eq_iff_eq_add, hKp,
        congrArg (fun Z : Plane => β • (M - B) + γ • (C - B) + Z) hB,
        show β • (M - B) = β • M - β • B from by rw [smul_sub],
        show γ • (C - B) = γ • C - γ • B from by rw [smul_sub],
        add_smul, add_smul]
    abel
  have hLB : L - C = α' • (B - C) + β' • (N - C) := by
    have hC : C = (α' + β' + γ') • C := by rw [hsumL, one_smul]
    rw [sub_eq_iff_eq_add, hLp,
        congrArg (fun Z : Plane => α' • (B - C) + β' • (N - C) + Z) hC,
        show α' • (B - C) = α' • B - α' • C from by rw [smul_sub],
        show β' • (N - C) = β' • N - β' • C from by rw [smul_sub],
        add_smul, add_smul]
    abel
  -- cr identities (cr0 := cr (A - B) (C - B))
  have hcrKB : cr (A - B) (K - B) = γ * cr (A - B) (C - B) := by
    rw [hKB, cr_add_right (A - B) (β • (M - B)) (γ • (C - B)),
        cr_smul_right β (A - B) (M - B), cr_smul_right γ (A - B) (C - B)]
    have h1 : cr (A - B) (M - B) = 0 := by
      rw [hMB, cr_smul_right (1 / 2 : ℝ) (A - B) (A - B), cr_self (A - B)]
      simp
    rw [h1]
    ring
  have hcrABC : cr (A - C) (B - C) = -cr (A - B) (C - B) := by
    have hAC : A - C = (A - B) - (C - B) := by abel
    have hBC : B - C = -(C - B) := by abel
    rw [hAC, hBC, cr_sub_left (A - B) (C - B) (-(C - B)),
        cr_neg_right (A - B) (C - B), cr_neg_right (C - B) (C - B),
        cr_self (C - B)]
    ring
  have hcrLC : cr (A - C) (L - C) = -α' * cr (A - B) (C - B) := by
    rw [hLB, cr_add_right (A - C) (α' • (B - C)) (β' • (N - C)),
        cr_smul_right α' (A - C) (B - C), cr_smul_right β' (A - C) (N - C)]
    have h1 : cr (A - C) (N - C) = 0 := by
      rw [hNC, cr_smul_right (1 / 2 : ℝ) (A - C) (A - C), cr_self (A - C)]
      simp
    rw [h1, hcrABC]
    ring
  -- the two cross products in the goal, by antisymmetry
  have hkba : cr (K - B) (A - B) = -γ * cr (A - B) (C - B) := by
    rw [cr_antisym (A - B) (K - B), hcrKB]
    ring
  have hlca : cr (L - C) (A - C) = α' * cr (A - B) (C - B) := by
    rw [cr_antisym (A - C) (L - C), hcrLC]
    ring
  have hprod : cr (K - B) (A - B) * cr (L - C) (A - C) =
      -γ * α' * cr (A - B) (C - B) ^ 2 := by
    rw [hkba, hlca]
    ring
  constructor
  · -- sign: -γ * α' * cr0 ^ 2 < 0
    change cr (K - B) (A - B) * cr (L - C) (A - C) < 0
    have hcr0ne0 : cr (A - B) (C - B) ≠ 0 := cr0ne0 A B C hABC
    have hsq : 0 < cr (A - B) (C - B) ^ 2 := by
      rw [sq_pos_iff]
      exact hcr0ne0
    have hpos : 0 < γ * α' * cr (A - B) (C - B) ^ 2 :=
      mul_pos (mul_pos hγ hα') hsq
    have hneg : -γ * α' * cr (A - B) (C - B) ^ 2 < 0 := by
      rw [show -γ * α' * cr (A - B) (C - B) ^ 2 =
              -(γ * α' * cr (A - B) (C - B) ^ 2) from by ring,
          neg_lt_zero]
      exact hpos
    rwa [hprod]
  · -- cosine: both sides equal cos θ * ‖K - B‖ * ‖A - B‖ * ‖L - C‖ * ‖A - C‖
    have hKBA : InnerProductGeometry.angle (K - B) (A - B) =
        EuclideanGeometry.angle K B A := by
      simp only [EuclideanGeometry.angle, vsub_eq_sub]
    have hACL : InnerProductGeometry.angle (A - C) (L - C) =
        EuclideanGeometry.angle A C L := by
      simp only [EuclideanGeometry.angle, vsub_eq_sub]
    have h1' : InnerProductGeometry.angle (K - B) (A - B) =
        InnerProductGeometry.angle (A - C) (L - C) :=
      hKBA.trans (h1.trans hACL.symm)
    have hcosKBA : inner ℝ (K - B) (A - B) =
        Real.cos (InnerProductGeometry.angle (K - B) (A - B)) * ‖K - B‖ * ‖A - B‖ := by
      rw [← InnerProductGeometry.cos_angle_mul_norm_mul_norm (K - B) (A - B)]
      ring
    have hcosACL : inner ℝ (L - C) (A - C) =
        Real.cos (InnerProductGeometry.angle (A - C) (L - C)) * ‖L - C‖ * ‖A - C‖ := by
      rw [real_inner_comm (A - C) (L - C),
          ← InnerProductGeometry.cos_angle_mul_norm_mul_norm (A - C) (L - C)]
      ring
    rw [hcosKBA, hcosACL, h1']
    ring
