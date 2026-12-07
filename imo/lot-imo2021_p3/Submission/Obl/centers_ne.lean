import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.centers_ne`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.centers_ne`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/centers_ne/`
belong to this obligation.
-/

open scoped EuclideanGeometry RealInnerProductSpace
open Affine Module

namespace Submission.Obl.centers_ne

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

theorem dist_vertex_circumcenter_eq {A B C : P} (h : AffineIndependent ℝ ![A, B, C])
    (i j : Fin 3) :
    dist ((⟨![A, B, C], h⟩ : Affine.Triangle ℝ P).points i)
        (⟨![A, B, C], h⟩ : Affine.Triangle ℝ P).circumcenter
      = dist ((⟨![A, B, C], h⟩ : Affine.Triangle ℝ P).points j)
        (⟨![A, B, C], h⟩ : Affine.Triangle ℝ P).circumcenter := by
  rw [Affine.Simplex.dist_circumcenter_eq_circumradius,
    Affine.Simplex.dist_circumcenter_eq_circumradius]

theorem false_of_dist_eq_of_mem_line {A X C O : P} (hAX : A ≠ X) (hXC : X ≠ C) (hAC : A ≠ C)
    (hX : X ∈ line[ℝ, A, C]) (h1 : dist O A = dist O X) (h2 : dist O A = dist O C) :
    False := by
  classical
  obtain ⟨t, ht⟩ := (vadd_left_mem_affineSpan_pair (k := ℝ) (p₁ := A) (p₂ := C)
    (v := X -ᵥ A)).mp (by simpa using hX)
  have hu : C -ᵥ A ≠ 0 := by
    rw [vsub_ne_zero]
    exact hAC.symm
  have hXA : X -ᵥ A ≠ 0 := by
    rw [vsub_ne_zero]
    exact hAX.symm
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [zero_smul] at ht
    exact hXA ht.symm
  set u : V := C -ᵥ A with hueq
  set v : V := O -ᵥ A with hveq
  have hXu : X -ᵥ A = t • u := ht.symm
  have hOC : O -ᵥ C = v - u := by
    rw [hveq, hueq, vsub_sub_vsub_cancel_right]
  have hOX : O -ᵥ X = v - t • u := by
    rw [hveq, ← hXu, vsub_sub_vsub_cancel_right]
  have h2s : ‖v‖ ^ 2 = ‖v - u‖ ^ 2 := by
    have h := congrArg (fun r : ℝ => r ^ 2) h2
    rw [dist_eq_norm_vsub, dist_eq_norm_vsub] at h
    rw [hOC] at h
    simpa [hveq] using h
  have h1s : ‖v‖ ^ 2 = ‖v - t • u‖ ^ 2 := by
    have h := congrArg (fun r : ℝ => r ^ 2) h1
    rw [dist_eq_norm_vsub, dist_eq_norm_vsub] at h
    rw [hOX] at h
    simpa [hveq] using h
  rw [norm_sub_sq_real] at h2s
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs] at h1s
  have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  have e2 : 2 * inner ℝ v u = ‖u‖ ^ 2 := by linarith
  have e1 : 2 * (t * inner ℝ v u) = t ^ 2 * ‖u‖ ^ 2 := by linarith
  have e2t : 2 * (t * inner ℝ v u) = t * ‖u‖ ^ 2 := by linear_combination t * e2
  have hfac2 : t * ‖u‖ ^ 2 = t ^ 2 * ‖u‖ ^ 2 := by linarith
  have hfac : (t - t ^ 2) * ‖u‖ ^ 2 = 0 := by linear_combination hfac2
  have hz : t - t ^ 2 = 0 := by
    rcases mul_eq_zero.mp hfac with h | h
    · exact h
    · exact absurd h hu2
  have ht1 : t = 1 := by
    have h : t * (1 - t) = 0 := by linear_combination hz
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h ht0
    · linarith
  apply hXC
  have h : X -ᵥ A = C -ᵥ A := by rw [hXu, ht1, one_smul]
  exact vsub_left_cancel h

/-- `O₁` and `O₂`, the circumcentres of `ADC` and `EXD`, are distinct. -/
theorem centers_ne_aux (A B C D E F X O₁ O₂ : P)
    (hABC : AffineIndependent ℝ ![A, B, C])
    (hAClt : dist A C < dist A B)
    (hXmem : X ∈ line[ℝ, A, C])
    (hCX : dist C X = dist B X)
    (hADC : AffineIndependent ℝ ![A, D, C])
    (hO1 : O₁ = (⟨![A, D, C], hADC⟩ : Affine.Triangle ℝ P).circumcenter)
    (hEXD : AffineIndependent ℝ ![E, X, D])
    (hO2 : O₂ = (⟨![E, X, D], hEXD⟩ : Affine.Triangle ℝ P).circumcenter) :
    O₁ ≠ O₂ := by
  intro hEq
  have hinj : Function.Injective ![A, B, C] := hABC.injective
  have hAC : A ≠ C := by
    intro h
    have h02 : (0 : Fin 3) = 2 := hinj (by simp [h])
    exact absurd h02 (by decide)
  have hAX : A ≠ X := by
    intro h
    rw [← h, dist_comm C A, dist_comm B A] at hCX
    linarith
  have hXC : X ≠ C := by
    intro h
    rw [h, dist_self] at hCX
    have hBC : B = C := dist_eq_zero.mp hCX.symm
    have h12 : (1 : Fin 3) = 2 := hinj (by simp [hBC])
    exact absurd h12 (by decide)
  have hA_D : dist O₁ A = dist O₁ D := by
    rw [hO1]
    rw [dist_comm (⟨![A, D, C], hADC⟩ : Affine.Triangle ℝ P).circumcenter A,
      dist_comm (⟨![A, D, C], hADC⟩ : Affine.Triangle ℝ P).circumcenter D]
    simpa using dist_vertex_circumcenter_eq hADC 0 1
  have hA_C : dist O₁ A = dist O₁ C := by
    rw [hO1]
    rw [dist_comm (⟨![A, D, C], hADC⟩ : Affine.Triangle ℝ P).circumcenter A,
      dist_comm (⟨![A, D, C], hADC⟩ : Affine.Triangle ℝ P).circumcenter C]
    simpa using dist_vertex_circumcenter_eq hADC 0 2
  have hX_D : dist O₂ X = dist O₂ D := by
    rw [hO2]
    rw [dist_comm (⟨![E, X, D], hEXD⟩ : Affine.Triangle ℝ P).circumcenter X,
      dist_comm (⟨![E, X, D], hEXD⟩ : Affine.Triangle ℝ P).circumcenter D]
    simpa using dist_vertex_circumcenter_eq hEXD 1 2
  have h1 : dist O₁ A = dist O₁ X := by
    calc dist O₁ A = dist O₁ D := hA_D
      _ = dist O₂ D := by rw [hEq]
      _ = dist O₂ X := hX_D.symm
      _ = dist O₁ X := by rw [hEq]
  exact false_of_dist_eq_of_mem_line hAX hXC hAC hXmem h1 hA_C

end Submission.Obl.centers_ne

theorem Submission.centers_ne : ∀ {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)] (A B C D E F X O₁ O₂ : P) (affineIndependent_ABC : AffineIndependent ℝ ![A, B, C]) (acuteAngled_ABC : (⟨_, affineIndependent_ABC⟩ : Affine.Triangle ℝ P).AcuteAngled) (AC_lt_AB : dist A C < dist A B) (D_mem_interior_ABC : D ∈ (⟨_, affineIndependent_ABC⟩ : Affine.Triangle ℝ P).interior) (angle_DAB_eq_angle_CAD : EuclideanGeometry.angle D A B = EuclideanGeometry.angle C A D) (wbtw_A_E_C : Wbtw ℝ A E C) (angle_ADE_eq_angle_BCD : EuclideanGeometry.angle A D E = EuclideanGeometry.angle B C D) (wbtw_A_F_B : Wbtw ℝ A F B) (angle_FDA_eq_angle_DBC : EuclideanGeometry.angle F D A = EuclideanGeometry.angle D B C) (X_mem_AC : X ∈ line[ℝ, A, C]) (CX_eq_BX : dist C X = dist B X) (affineIndependent_ADC : AffineIndependent ℝ ![A, D, C]) (O₁_eq_circumcenter_ADC : O₁ = (⟨_, affineIndependent_ADC⟩ : Affine.Triangle ℝ P).circumcenter) (affineIndependent_EXD : AffineIndependent ℝ ![E, X, D]) (O₂_eq_circumcenter_EXD : O₂ = (⟨_, affineIndependent_EXD⟩ : Affine.Triangle ℝ P).circumcenter), O₁ ≠ O₂ := by
  intro V P i1 i2 i3 i4 i5 A B C D E F X O₁ O₂ hABC hAcute hAClt hDint hAng1 hAE hAng2 hAF hAng3 hXmem hCX hADC hO1 hEXD hO2
  exact Submission.Obl.centers_ne.centers_ne_aux A B C D E F X O₁ O₂ hABC hAClt hXmem hCX hADC hO1 hEXD hO2
