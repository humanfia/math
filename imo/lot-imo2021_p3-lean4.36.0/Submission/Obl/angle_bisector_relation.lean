import Mathlib
import ChallengeDeps
import Submission.Obl.circumcenter_coordinates
set_option linter.unusedVariables false

/-!
# `Submission.angle_bisector_relation`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.angle_bisector_relation`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/angle_bisector_relation/`
belong to this obligation.
-/

open scoped EuclideanGeometry RealInnerProductSpace
open Affine Module

namespace Submission.Obl.angle_bisector_relation

/-- The inner product of two vectors in a two-dimensional orthonormal frame is the sum of
the products of their coordinates. -/
lemma inner_eq_inner_mul_inner_add {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (b : OrthonormalBasis (Fin 2) ℝ V) (x y : V) :
    inner ℝ x y = inner ℝ (b 0) x * inner ℝ (b 0) y + inner ℝ (b 1) x * inner ℝ (b 1) y := by
  have h := b.sum_inner_mul_inner x y
  rw [Fin.sum_univ_two] at h
  rw [← real_inner_comm x (b 0), ← real_inner_comm x (b 1)] at h
  exact h.symm

end Submission.Obl.angle_bisector_relation

open Submission.Obl.angle_bisector_relation
open Submission.Obl.circumcenter_coordinates

theorem Submission.angle_bisector_relation : ∀ {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)] (A B C D E F X O₁ O₂ : P) (affineIndependent_ABC : AffineIndependent ℝ ![A, B, C]) (acuteAngled_ABC : (⟨_, affineIndependent_ABC⟩ : Affine.Triangle ℝ P).AcuteAngled) (AC_lt_AB : dist A C < dist A B) (D_mem_interior_ABC : D ∈ (⟨_, affineIndependent_ABC⟩ : Affine.Triangle ℝ P).interior) (angle_DAB_eq_angle_CAD : EuclideanGeometry.angle D A B = EuclideanGeometry.angle C A D) (wbtw_A_E_C : Wbtw ℝ A E C) (angle_ADE_eq_angle_BCD : EuclideanGeometry.angle A D E = EuclideanGeometry.angle B C D) (wbtw_A_F_B : Wbtw ℝ A F B) (angle_FDA_eq_angle_DBC : EuclideanGeometry.angle F D A = EuclideanGeometry.angle D B C) (X_mem_AC : X ∈ line[ℝ, A, C]) (CX_eq_BX : dist C X = dist B X) (affineIndependent_ADC : AffineIndependent ℝ ![A, D, C]) (O₁_eq_circumcenter_ADC : O₁ = (⟨_, affineIndependent_ADC⟩ : Affine.Triangle ℝ P).circumcenter) (affineIndependent_EXD : AffineIndependent ℝ ![E, X, D]) (O₂_eq_circumcenter_EXD : O₂ = (⟨_, affineIndependent_EXD⟩ : Affine.Triangle ℝ P).circumcenter) (b : OrthonormalBasis (Fin 2) ℝ V) (bb kk dd hh : ℝ), inner ℝ (b 0) (C -ᵥ A) = dist A C ∧ inner ℝ (b 1) (C -ᵥ A) = 0 ∧ inner ℝ (b 0) (B -ᵥ A) = dist A C * bb ∧ inner ℝ (b 1) (B -ᵥ A) = dist A C * kk ∧ inner ℝ (b 0) (D -ᵥ A) = dist A C * dd ∧ inner ℝ (b 1) (D -ᵥ A) = dist A C * hh → (kk * (dd ^ 2 - hh ^ 2) - 2 * bb * dd * hh = 0) := by
  intro V P _ _ _ _ _ A B C D E F X O₁ O₂
    hABC hAcute hAClt hDint hang hAEC hADE hAFB hFDA hXAC hCX hADC hO₁ hEXD hO₂
    b bb kk dd hh hcoord
  obtain ⟨hC0, hC1, hB0, hB1, hD0, hD1⟩ := hcoord
  -- `A ≠ C` from affine independence, so `L = dist A C` is non-zero.
  have hACne : A ≠ C := by
    intro h
    have hm : (![A, B, C] : Fin 3 → P) 0 = ![A, B, C] 2 := by
      simpa using h
    exact absurd (hABC.injective hm) (by decide)
  set L : ℝ := dist A C with hLdef
  have hL : L ≠ 0 := by
    rw [hLdef]
    exact (dist_pos.mpr hACne).ne'
  -- The coordinate hypotheses, phrased with `L`.
  have hC0' : inner ℝ (b 0) (C -ᵥ A) = L := by rw [hLdef]; exact hC0
  have hC1' : inner ℝ (b 1) (C -ᵥ A) = 0 := hC1
  have hB0' : inner ℝ (b 0) (B -ᵥ A) = L * bb := by rw [hLdef]; exact hB0
  have hB1' : inner ℝ (b 1) (B -ᵥ A) = L * kk := by rw [hLdef]; exact hB1
  have hD0' : inner ℝ (b 0) (D -ᵥ A) = L * dd := by rw [hLdef]; exact hD0
  have hD1' : inner ℝ (b 1) (D -ᵥ A) = L * hh := by rw [hLdef]; exact hD1
  -- Vector forms of the coordinate data.
  have hCvec : C -ᵥ A = L • b 0 := by
    rw [eq_inner_smul_add b (C -ᵥ A), hC0', hC1']
    simp
  have hBvec : B -ᵥ A = (L * bb) • b 0 + (L * kk) • b 1 := by
    rw [eq_inner_smul_add b (B -ᵥ A), hB0', hB1']
  have hDvec : D -ᵥ A = (L * dd) • b 0 + (L * hh) • b 1 := by
    rw [eq_inner_smul_add b (D -ᵥ A), hD0', hD1']
  -- `B - A` and `C - A` are linearly independent, since `A, B, C` are affinely independent.
  have hli : LinearIndependent ℝ ![B -ᵥ A, C -ᵥ A] := by
    have hsub := (affineIndependent_iff_linearIndependent_vsub (k := ℝ)
      (p := ![A, B, C]) (0 : Fin 3)).mp hABC
    let g : Fin 2 → {x : Fin 3 // x ≠ 0} := fun i => ⟨i.succ, Fin.succ_ne_zero i⟩
    have hg : Function.Injective g := by
      intro i j hij
      exact Fin.succ_injective 2 (Subtype.ext_iff.mp hij)
    have h2 := hsub.comp g hg
    convert h2 using 1
    ext i
    fin_cases i <;> simp [g]
  -- `kk ≠ 0`, because otherwise `B - A` would be a multiple of `C - A`.
  have hkk : kk ≠ 0 := by
    intro hk
    have hBA : B -ᵥ A = bb • (C -ᵥ A) := by
      rw [hBvec, hCvec, hk, mul_zero, zero_smul, add_zero, smul_smul, mul_comm bb L]
    have hrel : (1 : ℝ) • (B -ᵥ A) + (-bb) • (C -ᵥ A) = 0 := by
      rw [one_smul, hBA, ← add_smul]
      simp
    have hp := LinearIndependent.pair_iff.mp hli (1 : ℝ) (-bb) hrel
    exact one_ne_zero hp.1
  -- Equality of angles, and hence of cosines.
  have hang : InnerProductGeometry.angle (D -ᵥ A) (B -ᵥ A)
      = InnerProductGeometry.angle (C -ᵥ A) (D -ᵥ A) := by
    simpa [EuclideanGeometry.angle] using hang
  have hcos : Real.cos (InnerProductGeometry.angle (D -ᵥ A) (B -ᵥ A))
      = Real.cos (InnerProductGeometry.angle (C -ᵥ A) (D -ᵥ A)) := by rw [hang]
  have hcos1 := InnerProductGeometry.cos_angle_mul_norm_mul_norm (D -ᵥ A) (B -ᵥ A)
  have hcos2 := InnerProductGeometry.cos_angle_mul_norm_mul_norm (C -ᵥ A) (D -ᵥ A)
  -- Multiply the cosine equality by the norms: no division is needed.
  have hE : inner ℝ (D -ᵥ A) (B -ᵥ A) * ‖C -ᵥ A‖
      = inner ℝ (C -ᵥ A) (D -ᵥ A) * ‖B -ᵥ A‖ := by
    calc
      inner ℝ (D -ᵥ A) (B -ᵥ A) * ‖C -ᵥ A‖
          = (Real.cos (InnerProductGeometry.angle (D -ᵥ A) (B -ᵥ A))
              * (‖D -ᵥ A‖ * ‖B -ᵥ A‖)) * ‖C -ᵥ A‖ := by rw [← hcos1]
      _ = (Real.cos (InnerProductGeometry.angle (C -ᵥ A) (D -ᵥ A))
              * (‖C -ᵥ A‖ * ‖D -ᵥ A‖)) * ‖B -ᵥ A‖ := by rw [hcos]; ring
      _ = inner ℝ (C -ᵥ A) (D -ᵥ A) * ‖B -ᵥ A‖ := by rw [← hcos2]
  -- Squaring removes the square roots.
  have hE2 : inner ℝ (D -ᵥ A) (B -ᵥ A) ^ 2 * ‖C -ᵥ A‖ ^ 2
      = inner ℝ (C -ᵥ A) (D -ᵥ A) ^ 2 * ‖B -ᵥ A‖ ^ 2 := by
    calc
      inner ℝ (D -ᵥ A) (B -ᵥ A) ^ 2 * ‖C -ᵥ A‖ ^ 2
          = (inner ℝ (D -ᵥ A) (B -ᵥ A) * ‖C -ᵥ A‖) ^ 2 := by ring
      _ = (inner ℝ (C -ᵥ A) (D -ᵥ A) * ‖B -ᵥ A‖) ^ 2 := by rw [hE]
      _ = inner ℝ (C -ᵥ A) (D -ᵥ A) ^ 2 * ‖B -ᵥ A‖ ^ 2 := by ring
  -- Evaluate the inner products and squared norms in the frame.
  have hDB : inner ℝ (D -ᵥ A) (B -ᵥ A) = L ^ 2 * (dd * bb + hh * kk) := by
    rw [inner_eq_inner_mul_inner_add b (D -ᵥ A) (B -ᵥ A), hD0', hB0', hD1', hB1']
    ring
  have hCD : inner ℝ (C -ᵥ A) (D -ᵥ A) = L ^ 2 * dd := by
    rw [inner_eq_inner_mul_inner_add b (C -ᵥ A) (D -ᵥ A), hC0', hD0', hC1', hD1']
    ring
  have hCsq : ‖C -ᵥ A‖ ^ 2 = L ^ 2 := by
    rw [hCvec]
    exact norm_sq_smul b L
  have hBsq : ‖B -ᵥ A‖ ^ 2 = L ^ 2 * (bb ^ 2 + kk ^ 2) := by
    rw [hBvec, norm_sq_pair b (L * bb) (L * kk)]
    ring
  have hmain : L ^ 6 * (dd * bb + hh * kk) ^ 2
      = L ^ 6 * (dd ^ 2 * (bb ^ 2 + kk ^ 2)) := by
    have h := hE2
    rw [hDB, hCD, hCsq, hBsq] at h
    linear_combination h
  have hX2 : (dd * bb + hh * kk) ^ 2 = dd ^ 2 * (bb ^ 2 + kk ^ 2) :=
    mul_left_cancel₀ (pow_ne_zero 6 hL) hmain
  have hG : kk * (kk * (dd ^ 2 - hh ^ 2) - 2 * bb * dd * hh) = 0 := by
    linear_combination (-1 : ℝ) * hX2
  exact (mul_eq_zero.mp hG).resolve_left hkk
