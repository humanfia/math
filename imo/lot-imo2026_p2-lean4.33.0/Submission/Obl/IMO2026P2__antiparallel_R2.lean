import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-
# `Submission.IMO2026P2.antiparallel_R2`

Prove the theorem at the end of this file and keep its statement exactly as it is.

Strategy.
- **Sign fact.** Write `K - B` and `L - B` in the basis `(A - B, C - B)` using the angle
  hypothesis `K - B = s • (L - B) + t • (A - B)` and `L`'s barycentric coordinates on
  `B, N, C` (with `N = (A + C) / 2`). A determinant computation gives
  `cr(K - B, L - B) = t * (bL / 2 + cL) * cr(A - B, C - B)` and
  `cr(L - N, C - N) = -(1 / 2 * aL) * cr(A - B, C - B)`. Their product is
  `- t * (1 / 2 * aL) * (bL / 2 + cL) * cr(A - B, C - B)^2 < 0` because `t, aL, bL, cL > 0`
  and `cr(A - B, C - B) ≠ 0` (non-collinearity of `A, B, C`).
- **Cosine fact.** From `∠LBK = ∠LNC` the (undirected) vector angles `(L - B, K - B)` and
  `(L - N, C - N)` have equal cosines. Using `cos (angle x y) * ‖x‖ * ‖y‖ = inner x y`
  on both and rearranging gives the conclusion.
-/

namespace Submission.Obl.IMO2026P2__antiparallel_R2

open IMO2026P2

/-- The 2-dimensional cross product (determinant) of two vectors. -/
def cr (u v : Plane) : ℝ := (u 0) * (v 1) - (u 1) * (v 0)

/-- Bilinearity plus alternation: the cross product of two vectors written in the basis
`(A - B, C - B)` equals `(p q' - q p') * cr (A - B) (C - B)`. -/
theorem cr_basis (A B C : Plane) (p q p' q' : ℝ) :
    cr (p • (A - B) + q • (C - B)) (p' • (A - B) + q' • (C - B)) =
      (p * q' - q * p') * cr (A - B) (C - B) := by
  unfold cr
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]
  ring

/-- If `C - B = r • (A - B)`, then `A, B, C` are collinear. -/
theorem collinear_of_C_on_line_AB (A B C : Plane) (r : ℝ) (h : C - B = r • (A - B)) :
    Collinear ℝ ({A, B, C} : Set Plane) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  use B, A - B
  intro p hp
  rcases hp with rfl | rfl | rfl
  · use 1
    ext i
    simp
  · use 0
    ext i
    simp
  · use r
    have hp : p = r • (A - B) + B := by
      calc
        p = (p - B) + B := by rw [sub_add_cancel]
        _ = r • (A - B) + B := by rw [h]
    rw [hp]
    ext i
    simp

/-- In the plane, `cr u v = 0` with `u ≠ 0` forces `v` to be a scalar multiple of `u`. -/
theorem dep_of_cr_zero (u v : Plane) (hcr : cr u v = 0) (hu : u ≠ 0) : ∃ r : ℝ, v = r • u := by
  by_cases h0 : u 0 = 0
  · have hu1 : u 1 ≠ 0 := by
      by_contra h
      have : u = 0 := by
        ext i
        fin_cases i <;> simp [h0, h]
      exact hu this
    use v 1 / (u 1)
    ext i
    fin_cases i
    · have hv0 : v 0 = 0 := by
        unfold cr at hcr
        rw [h0, zero_mul] at hcr
        have : (u 1) * (v 0) = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left hu1
      simp [h0, hv0]
    · simp
      field_simp [hu1]
  · use v 0 / (u 0)
    ext i
    fin_cases i
    · simp
      field_simp [h0]
    · have hcrcalc : (u 0) * (v 1) = (u 1) * (v 0) := by
        unfold cr at hcr
        linarith
      simp
      field_simp [h0, hcrcalc]
      nlinarith [hcrcalc]

/-- Non-collinear `A, B, C` give a nonzero `cr (A - B) (C - B)`. -/
theorem cr0ne_of_hABC (A B C : Plane) (hABC : ¬ Collinear ℝ ({A, B, C} : Set Plane)) :
    cr (A - B) (C - B) ≠ 0 := by
  by_contra hcr
  by_cases hAB : A = B
  · have hsub : ({A, B, C} : Set Plane) ⊆ {A, C} := by
      simp [hAB]
    exact hABC (Collinear.subset hsub (collinear_pair ℝ A C))
  · have hABv : A - B ≠ 0 := by
      intro h
      exact hAB (sub_eq_zero.mp h)
    obtain ⟨r, hr⟩ := dep_of_cr_zero (A - B) (C - B) hcr hABv
    exact hABC (collinear_of_C_on_line_AB A B C r hr)

end Submission.Obl.IMO2026P2__antiparallel_R2

open Submission.Obl.IMO2026P2__antiparallel_R2

theorem Submission.IMO2026P2.antiparallel_R2 : ∀ (A B C K L M N : IMO2026P2.Plane) (hABC : ¬ Collinear ℝ ({A, B, C} : Set IMO2026P2.Plane)) (hM : M = midpoint ℝ A B) (hN : N = midpoint ℝ A C) (hK : IMO2026P2.InsideTriangle B M C K) (hL : IMO2026P2.InsideTriangle B N C L) (hKangle : IMO2026P2.InsideAngle L B A K) (hLangle : IMO2026P2.InsideAngle A C K L) (h1 : EuclideanGeometry.angle K B A = EuclideanGeometry.angle A C L) (h2 : EuclideanGeometry.angle L B K = EuclideanGeometry.angle L N C) (h3 : EuclideanGeometry.angle L C K = EuclideanGeometry.angle B M K), ((K - B) 0 * (L - B) 1 - (K - B) 1 * (L - B) 0) * ((L - N) 0 * (C - N) 1 - (L - N) 1 * (C - N) 0) < 0 ∧ inner ℝ (K - B) (L - B) * ‖L - N‖ * ‖C - N‖ = inner ℝ (L - N) (C - N) * ‖K - B‖ * ‖L - B‖ := by
  intro A B C K L M N hABC hM hN hK hL hKangle hLangle h1 h2 h3
  -- Barycentric data: `L = aL • B + bL • N + cL • C` and `K - B = s • (L - B) + t • (A - B)`.
  obtain ⟨aL, bL, cL, haL, hbL, hcL, hsumL, hLexpr⟩ := hL
  obtain ⟨s, t, hs, ht, hKang⟩ := hKangle
  -- Nonzero reference cross product.
  let cr0 : ℝ := cr (A - B) (C - B)
  have hcr0ne : cr0 ≠ 0 := cr0ne_of_hABC A B C hABC

  -- Midpoint expansion for `N`, in the basis `(A - B, C - B)`, and the related differences.
  have hNexp : N = (⅟2 : ℝ) • A + (⅟2 : ℝ) • C := by
    rw [hN, midpoint_eq_smul_add, smul_add]
  have hNsub : N - B = (1 / 2 : ℝ) • (A - B) + (1 / 2 : ℝ) • (C - B) := by
    rw [hNexp]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]
    rw [show (⅟2 : ℝ) = 1 / 2 from by norm_num]
    ring
  have hCN : C - N = (-(1 / 2 : ℝ)) • (A - B) + (1 / 2 : ℝ) • (C - B) := by
    rw [hNexp]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]
    rw [show (⅟2 : ℝ) = 1 / 2 from by norm_num]
    ring

  -- `L - B` in the basis `(A - B, C - B)`.
  have hLB : L - B = (bL / 2) • (A - B) + (bL / 2 + cL) • (C - B) := by
    rw [hLexpr, hNexp]
    have haL : aL = 1 - bL - cL := by linarith [hsumL]
    rw [haL]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]
    rw [show (⅟2 : ℝ) = 1 / 2 from by norm_num]
    ring
  -- `K - B` in the basis `(A - B, C - B)`.
  have hKB : K - B = (t + s * (bL / 2)) • (A - B) + (s * (bL / 2 + cL)) • (C - B) := by
    rw [hKang, hLB]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]
    ring
  -- `L - N` in the basis `(A - B, C - B)`.
  have hLN : L - N = (bL / 2 - 1 / 2) • (A - B) + (bL / 2 + cL - 1 / 2) • (C - B) := by
    calc
      L - N = (L - B) - (N - B) := by
        ext i
        simp only [PiLp.sub_apply]
        ring
      _ = ((bL / 2) • (A - B) + (bL / 2 + cL) • (C - B)) -
          ((1 / 2 : ℝ) • (A - B) + (1 / 2 : ℝ) • (C - B)) := by rw [hLB, hNsub]
      _ = (bL / 2 - 1 / 2) • (A - B) + (bL / 2 + cL - 1 / 2) • (C - B) := by
        ext i
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]
        ring

  -- The two cross products, as multiples of `cr0`.
  have hcr1 : cr (K - B) (L - B) = t * (bL / 2 + cL) * cr0 := by
    rw [hKB, hLB]
    rw [cr_basis A B C (t + s * (bL / 2)) (s * (bL / 2 + cL)) (bL / 2) (bL / 2 + cL)]
    ring
  have hcr2 : cr (L - N) (C - N) = (-(1 / 2) * aL) * cr0 := by
    rw [hLN, hCN]
    rw [cr_basis A B C (bL / 2 - 1 / 2) (bL / 2 + cL - 1 / 2) (-(1 / 2)) (1 / 2)]
    have hcoef : (bL / 2 - 1 / 2) * (1 / 2) - (bL / 2 + cL - 1 / 2) * (-(1 / 2)) =
        (1 / 2) * (bL + cL - 1) := by ring
    rw [hcoef]
    rw [show bL + cL - 1 = -aL from by linarith [hsumL]]
    ring

  -- Sign fact: `cr(K - B, L - B) * cr(L - N, C - N) < 0`.
  have hsign : cr (K - B) (L - B) * cr (L - N) (C - N) < 0 := by
    rw [hcr1, hcr2]
    have hXpos : 0 < t * ((1 / 2) * aL) * (bL / 2 + cL) * cr0 ^ 2 := by
      positivity
    have hneg : t * (bL / 2 + cL) * cr0 * (-(1 / 2) * aL * cr0) =
        -(t * ((1 / 2) * aL) * (bL / 2 + cL) * cr0 ^ 2) := by ring
    rw [hneg]
    exact neg_lt_zero.mpr hXpos

  -- Cosine fact.
  have h2v : InnerProductGeometry.angle (L - B) (K - B) =
      InnerProductGeometry.angle (L - N) (C - N) := by
    have := h2
    unfold EuclideanGeometry.angle at this
    simpa [vsub_eq_sub] using this
  have hcos : Real.cos (InnerProductGeometry.angle (L - B) (K - B)) =
      Real.cos (InnerProductGeometry.angle (L - N) (C - N)) := by rw [h2v]
  have h1c : Real.cos (InnerProductGeometry.angle (L - B) (K - B)) *
      (‖L - B‖ * ‖K - B‖) = inner ℝ (L - B) (K - B) :=
    InnerProductGeometry.cos_angle_mul_norm_mul_norm (L - B) (K - B)
  have h2c : Real.cos (InnerProductGeometry.angle (L - N) (C - N)) *
      (‖L - N‖ * ‖C - N‖) = inner ℝ (L - N) (C - N) :=
    InnerProductGeometry.cos_angle_mul_norm_mul_norm (L - N) (C - N)
  have hc1 : inner ℝ (K - B) (L - B) * ‖L - N‖ * ‖C - N‖ =
      Real.cos (InnerProductGeometry.angle (L - B) (K - B)) * ‖L - B‖ * ‖K - B‖ *
      ‖L - N‖ * ‖C - N‖ := by
    rw [← real_inner_comm, ← h1c]
    ring
  have hc2 : inner ℝ (L - N) (C - N) * ‖K - B‖ * ‖L - B‖ =
      Real.cos (InnerProductGeometry.angle (L - N) (C - N)) * ‖L - N‖ * ‖C - N‖ *
      ‖K - B‖ * ‖L - B‖ := by
    rw [← h2c]
    ring
  have hcos2 : inner ℝ (K - B) (L - B) * ‖L - N‖ * ‖C - N‖ =
      inner ℝ (L - N) (C - N) * ‖K - B‖ * ‖L - B‖ := by
    calc
      _ = Real.cos (InnerProductGeometry.angle (L - B) (K - B)) * ‖L - B‖ * ‖K - B‖ *
          ‖L - N‖ * ‖C - N‖ := hc1
      _ = Real.cos (InnerProductGeometry.angle (L - N) (C - N)) * ‖L - B‖ * ‖K - B‖ *
          ‖L - N‖ * ‖C - N‖ := by rw [hcos]
      _ = Real.cos (InnerProductGeometry.angle (L - N) (C - N)) * ‖L - N‖ * ‖C - N‖ *
          ‖K - B‖ * ‖L - B‖ := by ring
      _ = inner ℝ (L - N) (C - N) * ‖K - B‖ * ‖L - B‖ := by rw [← hc2]

  exact ⟨hsign, hcos2⟩
