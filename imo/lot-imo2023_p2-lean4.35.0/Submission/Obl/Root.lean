import ChallengeDeps
import Submission.Helpers
import Submission.Obl.bisector_point_on_BS
import Submission.Obl.metric_identity_on_BS
import Submission.Obl.perp_PD_PA
import Submission.Obl.Y_on_line_center_midpoint
import Submission.Obl.dist_YP_eq_YA
import Submission.Obl.tangent_of_power

open Imo2023P2
open Affine Affine.Simplex EuclideanGeometry FiniteDimensional Module
open scoped Affine EuclideanGeometry Real InnerProductSpace
attribute [local instance] FiniteDimensional.of_fact_finrank_eq_two
variable (V : Type*) (Pt : Type*)
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
variable [NormedAddTorsor V Pt] [hd2 : Fact (finrank ℝ V = 2)]
variable [Module.Oriented ℝ V (Fin 2)]

namespace Submission

theorem imo2023_p1
  (A B C D E L S P : Pt)
  (Ω ω : Sphere Pt)
  (perp_A_BC prll_D_BC tang_P_ω : AffineSubspace ℝ Pt)
  (h_ABC : AffineIndependent ℝ ![A, B, C])
  (h_acute_ABC : (⟨![A, B, C], h_ABC⟩ :Affine.Triangle _ _).AcuteAngled)
  (h_AB_lt_BC : dist A B < dist A C)
  (h_Ω : {A, B, C} ⊆ (Ω : Set Pt))
  (h_S_Ω : dist S C = dist S B ∧ S ∈ (Ω : Set Pt))
  (h_S_A : (∡ C B S).sign = (∡ C B A).sign)
  (h_perp_A_BC : perp_A_BC.direction ⟂ line[ℝ, B, C].direction ∧ A ∈ perp_A_BC)
  (h_D : D ∈ (perp_A_BC : Set Pt) ∩ line[ℝ, B, S])
  (h_E : E ∈ (perp_A_BC : Set Pt) ∩ Ω)
  (h_E_ne_A : E ≠ A)
  (h_prll_D_BC : D ∈ prll_D_BC ∧ prll_D_BC ∥ line[ℝ, B, C])
  (h_L : L ∈ (prll_D_BC : Set Pt) ∩ line[ℝ, B, E])
  (h_ω : {B, D, L} ⊆ (ω : Set Pt))
  (h_P : P ∈ (ω : Set Pt) ∩ Ω)
  (h_P_ne_B : P ≠ B)
  (h_rank_tang_P_ω : Module.finrank ℝ tang_P_ω.direction = 1)
  (h_tang_P_ω : Sphere.IsTangentAt ω P tang_P_ω) :
  ∃ X : Pt,
    X ∈ (tang_P_ω : Set Pt) ∩ line[ℝ, B, S]
    ∧ ∠ B A X = ∠ X A C
    ∧ ∠ B A X < π / 2 := by
  -- the point Y where the internal bisector of ∠BAC meets line BS
  obtain ⟨Y, hY_BS, hY_ang, hY_lt⟩ :=
    bisector_point_on_BS V Pt A B C D E L S P Ω ω perp_A_BC prll_D_BC
      h_ABC h_acute_ABC h_AB_lt_BC h_Ω h_S_Ω h_S_A h_perp_A_BC h_D h_E h_E_ne_A
      h_prll_D_BC h_L h_ω h_P h_P_ne_B
  -- YA is tangent at A to the circle (A,B,D):  (Y-B).(Y-D) = (Y-A).(Y-A)
  have hK2 : inner ℝ (Y -ᵥ B) (Y -ᵥ D) = inner ℝ (Y -ᵥ A) (Y -ᵥ A) :=
    metric_identity_on_BS V Pt A B C D E L S P Ω ω perp_A_BC prll_D_BC
      h_ABC h_acute_ABC h_AB_lt_BC h_Ω h_S_Ω h_S_A h_perp_A_BC h_D h_E h_E_ne_A
      h_prll_D_BC h_L h_ω h_P h_P_ne_B Y hY_BS hY_ang hY_lt
  -- AP is perpendicular to DP
  have hK3 : inner ℝ (A -ᵥ P) (D -ᵥ P) = 0 :=
    perp_PD_PA V Pt A B C D E L S P Ω ω perp_A_BC prll_D_BC
      h_ABC h_acute_ABC h_AB_lt_BC h_Ω h_S_Ω h_S_A h_perp_A_BC h_D h_E h_E_ne_A
      h_prll_D_BC h_L h_ω h_P h_P_ne_B
  -- Y lies on the line through the circumcenter and the midpoint of AD
  have hY_ON : Y ∈ line[ℝ, Ω.center, midpoint ℝ A D] :=
    Y_on_line_center_midpoint V Pt A B C D E L S P Ω ω perp_A_BC prll_D_BC
      h_ABC h_acute_ABC h_AB_lt_BC h_Ω h_S_Ω h_S_A h_perp_A_BC h_D h_E h_E_ne_A
      h_prll_D_BC h_L h_ω h_P h_P_ne_B Y hY_BS hY_ang hY_lt hK2
  -- A and P are on Ω, hence equidistant from its centre
  have hAΩ : A ∈ (Ω : Set Pt) := h_Ω (by simp)
  have hPΩ : P ∈ (Ω : Set Pt) := h_P.2
  have hcenter : dist A Ω.center = dist P Ω.center := by
    rw [Metric.mem_sphere] at hAΩ hPΩ
    exact hAΩ.trans hPΩ.symm
  -- |YP| = |YA|
  have hK5 : inner ℝ (Y -ᵥ P) (Y -ᵥ P) = inner ℝ (Y -ᵥ A) (Y -ᵥ A) :=
    dist_YP_eq_YA V Pt A D P Y Ω hcenter hK3 hY_ON
  -- the power of Y with respect to ω
  have hpow : inner ℝ (Y -ᵥ B) (Y -ᵥ D) = inner ℝ (Y -ᵥ P) (Y -ᵥ P) := hK2.trans hK5.symm
  -- B ≠ D, else the triangle ABC would be right-angled at B
  have hBD : B ≠ D := by
    intro h
    have hBperp : B ∈ (perp_A_BC : Set Pt) := h ▸ h_D.1
    have hv : B -ᵥ A ∈ perp_A_BC.direction :=
      AffineSubspace.vsub_mem_direction hBperp h_perp_A_BC.2
    have hBC : C -ᵥ B ∈ line[ℝ, B, C].direction :=
      AffineSubspace.vsub_mem_direction (right_mem_affineSpan_pair ℝ B C)
        (left_mem_affineSpan_pair ℝ B C)
    have h0 : inner ℝ (B -ᵥ A) (C -ᵥ B) = 0 :=
      (Submodule.mem_orthogonal' _ _).1 (h_perp_A_BC.1 hv) _ hBC
    have h0' : inner ℝ (A -ᵥ B) (C -ᵥ B) = 0 := by
      rw [← neg_vsub_eq_vsub_rev B A, inner_neg_left, h0, neg_zero]
    have hang : EuclideanGeometry.angle A B C = Real.pi / 2 := by
      rw [EuclideanGeometry.angle]
      exact (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).1 h0'
    have hlt : EuclideanGeometry.angle A B C < Real.pi / 2 := by
      have := h_acute_ABC 0 1 2 (by decide) (by decide) (by decide)
      simpa using this
    rw [hang] at hlt
    exact lt_irrefl _ hlt
  -- Y lies on the line B D
  have hDB : D ≠ B := fun h => hBD h.symm
  have hY_BD : Y ∈ line[ℝ, B, D] := by
    rw [affineSpan_pair_eq_of_right_mem_of_ne (k := ℝ) (p₁ := D) (p₂ := B) (p₃ := S) h_D.2 hDB]
    exact hY_BS
  -- the radius of ω is nonzero, else P = B
  have hrad : ω.radius ≠ 0 := by
    intro hr
    apply h_P_ne_B
    have hPm : P ∈ (ω : Set Pt) := h_P.1
    have hBm : B ∈ (ω : Set Pt) := h_ω (by simp)
    rw [Metric.mem_sphere] at hPm hBm
    rw [hr, dist_eq_zero] at hPm hBm
    exact hPm.trans hBm.symm
  -- the tangent at P to ω passes through Y
  have hY_tang : Y ∈ (tang_P_ω : Set Pt) :=
    tangent_of_power V Pt ω P B D Y tang_P_ω
      (h_ω (by simp)) (h_ω (by simp)) h_P.1 hrad hY_BD hpow h_rank_tang_P_ω h_tang_P_ω
  exact ⟨Y, ⟨hY_tang, hY_BS⟩, hY_ang, hY_lt⟩


end Submission
