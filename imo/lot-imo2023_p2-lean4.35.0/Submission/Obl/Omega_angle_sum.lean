import Mathlib
import ChallengeDeps

open scoped EuclideanGeometry Real RealInnerProductSpace
set_option linter.unusedVariables false

/-!
# `Submission.Omega_angle_sum`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.Omega_angle_sum`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/Omega_angle_sum/`
belong to this obligation.
-/

theorem Submission.Omega_angle_sum : ∀ (V : Type*) (Pt : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt] [NormedAddTorsor V Pt] [Fact (Module.finrank ℝ V = 2)] [Module.Oriented ℝ V (Fin 2)] (A B C D E L S P : Pt) (Ω ω : EuclideanGeometry.Sphere Pt) (perp_A_BC prll_D_BC : AffineSubspace ℝ Pt) (h_ABC : AffineIndependent ℝ ![A, B, C]) (h_acute_ABC : (⟨![A, B, C], h_ABC⟩ : Affine.Triangle ℝ Pt).AcuteAngled) (h_AB_lt_BC : dist A B < dist A C) (h_Ω : {A, B, C} ⊆ (Ω : Set Pt)) (h_S_Ω : dist S C = dist S B ∧ S ∈ (Ω : Set Pt)) (h_S_A : (EuclideanGeometry.oangle C B S).sign = (EuclideanGeometry.oangle C B A).sign) (h_perp_A_BC : perp_A_BC.direction ⟂ line[ℝ, B, C].direction ∧ A ∈ perp_A_BC) (h_D : D ∈ (perp_A_BC : Set Pt) ∩ line[ℝ, B, S]) (h_E : E ∈ (perp_A_BC : Set Pt) ∩ (Ω : Set Pt)) (h_E_ne_A : E ≠ A) (h_prll_D_BC : D ∈ prll_D_BC ∧ AffineSubspace.Parallel prll_D_BC line[ℝ, B, C]) (h_L : L ∈ (prll_D_BC : Set Pt) ∩ line[ℝ, B, E]) (h_ω : {B, D, L} ⊆ (ω : Set Pt)) (h_P : P ∈ (ω : Set Pt) ∩ (Ω : Set Pt)) (h_P_ne_B : P ≠ B), (2 : ℤ) • EuclideanGeometry.oangle E B C + (2 : ℤ) • EuclideanGeometry.oangle A C B = Real.pi := by
  intro V Pt _ _ _ _ _ _ A B C D E L S P Ω ω perp_A_BC prll_D_BC h_ABC h_acute_ABC h_AB_lt_BC h_Ω h_S_Ω h_S_A h_perp_A_BC h_D h_E h_E_ne_A h_prll_D_BC h_L h_ω h_P h_P_ne_B
  have hAΩ : A ∈ (Ω : Set Pt) := h_Ω (by simp)
  have hBΩ : B ∈ (Ω : Set Pt) := h_Ω (by simp)
  have hCΩ : C ∈ (Ω : Set Pt) := h_Ω (by simp)
  have hEΩ : E ∈ (Ω : Set Pt) := h_E.2
  have hAB : A ≠ B := by simpa using h_ABC.injective.ne (by decide : (0 : Fin 3) ≠ 1)
  have hAC : A ≠ C := by simpa using h_ABC.injective.ne (by decide : (0 : Fin 3) ≠ 2)
  have hBC : B ≠ C := by simpa using h_ABC.injective.ne (by decide : (1 : Fin 3) ≠ 2)
  have hinnerEA : ⟪E -ᵥ A, B -ᵥ C⟫ = 0 := by
    have hmem : E -ᵥ A ∈ perp_A_BC.direction := AffineSubspace.vsub_mem_direction h_E.1 h_perp_A_BC.2
    have hmem2 : B -ᵥ C ∈ line[ℝ, B, C].direction :=
      AffineSubspace.vsub_mem_direction (left_mem_affineSpan_pair ℝ B C) (right_mem_affineSpan_pair ℝ B C)
    exact h_perp_A_BC.1.inner_eq hmem hmem2
  rw [Affine.Triangle.acuteAngled_iff_angle_lt] at h_acute_ABC
  obtain ⟨hac_ABC, hac_BCA, hac_CAB⟩ := h_acute_ABC
  have hac_ABC' : EuclideanGeometry.angle A B C < π / 2 := by simpa using hac_ABC
  have hac_BCA' : EuclideanGeometry.angle B C A < π / 2 := by simpa using hac_BCA
  have hEB : E ≠ B := by
    intro hEq
    have hEp : B ∈ (perp_A_BC : Set Pt) := by rw [← hEq]; exact h_E.1
    have hmem : B -ᵥ A ∈ perp_A_BC.direction := AffineSubspace.vsub_mem_direction hEp h_perp_A_BC.2
    have hmem2 : B -ᵥ C ∈ line[ℝ, B, C].direction :=
      AffineSubspace.vsub_mem_direction (left_mem_affineSpan_pair ℝ B C) (right_mem_affineSpan_pair ℝ B C)
    have h0 : ⟪B -ᵥ A, B -ᵥ C⟫ = 0 := h_perp_A_BC.1.inner_eq hmem hmem2
    have h0' : ⟪A -ᵥ B, C -ᵥ B⟫ = 0 := by
      have ha : A -ᵥ B = -(B -ᵥ A) := by rw [← neg_vsub_eq_vsub_rev B A]
      have hc : C -ᵥ B = -(B -ᵥ C) := by rw [← neg_vsub_eq_vsub_rev B C]
      rw [ha, hc, inner_neg_neg, h0]
    have hangle : EuclideanGeometry.angle A B C = π / 2 :=
      (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two (A -ᵥ B) (C -ᵥ B)).mp h0'
    linarith
  have hEC : E ≠ C := by
    intro hEq
    have hEp : C ∈ (perp_A_BC : Set Pt) := by rw [← hEq]; exact h_E.1
    have hmem : C -ᵥ A ∈ perp_A_BC.direction := AffineSubspace.vsub_mem_direction hEp h_perp_A_BC.2
    have hmem2 : B -ᵥ C ∈ line[ℝ, B, C].direction :=
      AffineSubspace.vsub_mem_direction (left_mem_affineSpan_pair ℝ B C) (right_mem_affineSpan_pair ℝ B C)
    have h0 : ⟪C -ᵥ A, B -ᵥ C⟫ = 0 := h_perp_A_BC.1.inner_eq hmem hmem2
    have h0' : ⟪A -ᵥ C, B -ᵥ C⟫ = 0 := by
      rw [← neg_vsub_eq_vsub_rev C A, inner_neg_left, h0, neg_zero]
    have hangle : EuclideanGeometry.angle A C B = π / 2 :=
      (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two (A -ᵥ C) (B -ᵥ C)).mp h0'
    rw [EuclideanGeometry.angle_comm A C B] at hangle
    linarith
  have hu : E -ᵥ A ≠ 0 := by rw [vsub_ne_zero]; exact h_E_ne_A
  have hv : C -ᵥ A ≠ 0 := by rw [vsub_ne_zero]; exact hAC.symm
  have hw : B -ᵥ C ≠ 0 := by rw [vsub_ne_zero]; exact hBC
  have h1 : (2 : ℤ) • EuclideanGeometry.oangle E B C = (2 : ℤ) • EuclideanGeometry.oangle E A C :=
    EuclideanGeometry.Sphere.two_zsmul_oangle_eq hEΩ hBΩ hAΩ hCΩ hEB.symm hBC h_E_ne_A.symm hAC
  have hperp_angle : (Module.Oriented.positiveOrientation (M := V)).oangle (E -ᵥ A) (B -ᵥ C) = (π / 2 : ℝ) ∨
      (Module.Oriented.positiveOrientation (M := V)).oangle (E -ᵥ A) (B -ᵥ C) = (-π / 2 : ℝ) := by
    have hd := (Orientation.eq_zero_or_oangle_eq_iff_inner_eq_zero
      (o := Module.Oriented.positiveOrientation (M := V)) (x := E -ᵥ A) (y := B -ᵥ C)).mpr hinnerEA
    rcases hd with hx | hx | hx | hx
    · exact absurd hx hu
    · exact absurd hx hw
    · exact Or.inl hx
    · exact Or.inr hx
  have hpi : (2 : ℤ) • (Module.Oriented.positiveOrientation (M := V)).oangle (E -ᵥ A) (B -ᵥ C) = π :=
    Real.Angle.two_zsmul_eq_pi_iff.mpr hperp_angle
  have hsum := Orientation.oangle_add (o := Module.Oriented.positiveOrientation (M := V)) hu hv hw
  have h2 : (2 : ℤ) • EuclideanGeometry.oangle E A C + (2 : ℤ) • EuclideanGeometry.oangle A C B = π := by
    have hACB : (2 : ℤ) • EuclideanGeometry.oangle A C B
        = (2 : ℤ) • (Module.Oriented.positiveOrientation (M := V)).oangle (C -ᵥ A) (B -ᵥ C) := by
      show (2 : ℤ) • (Module.Oriented.positiveOrientation (M := V)).oangle (A -ᵥ C) (B -ᵥ C)
        = (2 : ℤ) • (Module.Oriented.positiveOrientation (M := V)).oangle (C -ᵥ A) (B -ᵥ C)
      rw [← neg_vsub_eq_vsub_rev C A]
      rw [Orientation.two_zsmul_oangle_neg_left]
    have hEA : EuclideanGeometry.oangle E A C
        = (Module.Oriented.positiveOrientation (M := V)).oangle (E -ᵥ A) (C -ᵥ A) := rfl
    rw [hEA, hACB, ← zsmul_add, hsum]
    exact hpi
  rw [h1]
  exact h2
