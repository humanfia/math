import ChallengeDeps
import Submission.Helpers
import Submission.Obl.BEF_affineIndependent
import Submission.Obl.T_mem_circumsphere_BEF
import Submission.Obl.T_on_H_parallel_line
import Submission.Obl.QT_perp_AP
open Imo2025P2
open scoped Real
open Affine EuclideanGeometry Module
variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
variable [NormedAddTorsor V Pt] [Fact (finrank ℝ V = 2)]

namespace Submission

theorem imo2025_p2 {M N A B C D P E F H : Pt} {Ω Γ : Sphere Pt}
    (Ω_center_eq_M : Ω.center = M) (Γ_center_eq_N : Γ.center = N)
    (Ω_radius_lt_Γ_radius : Ω.radius < Γ.radius)
    (A_mem_inter : A ∈ (Ω ∩ Γ : Set Pt)) (B_mem_inter : B ∈ (Ω ∩ Γ : Set Pt))
    (A_ne_B : A ≠ B) (M_ne_N : M ≠ N)
    (C_mem_inter : C ∈ (line[ℝ, M, N] ∩ Ω : Set Pt))
    (D_mem_inter : D ∈ (line[ℝ, M, N] ∩ Γ : Set Pt))
    (sbtw_C_M_N_D : [C, M, N, D].Sbtw ℝ)
    (affineIndependent_ACD : AffineIndependent ℝ ![A, C, D])
    (P_eq_circumcenter :
      P = (⟨_, affineIndependent_ACD⟩ : Triangle ℝ Pt).circumcenter)
    (E_mem_inter : E ∈ (line[ℝ, A, P] ∩ Ω : Set Pt)) (E_ne_A : E ≠ A)
    (F_mem_inter : F ∈ (line[ℝ, A, P] ∩ Γ : Set Pt)) (F_ne_A : F ≠ A)
    (affineIndependent_PMN : AffineIndependent ℝ ![P, M, N])
    (H_eq_orthocenter :
      H = Triangle.orthocenter (⟨_, affineIndependent_PMN⟩ : Triangle ℝ Pt)) :
    ∃ affineIndependent_BEF : AffineIndependent ℝ ![B, E, F],
      (⟨_, affineIndependent_BEF⟩ : Triangle ℝ Pt).circumsphere.IsTangent
        (AffineSubspace.mk' H line[ℝ, A, P].direction) := by
  -- the four children
  have hBEF : AffineIndependent ℝ ![B, E, F] :=
    Submission.BEF_affineIndependent Ω_center_eq_M Γ_center_eq_N Ω_radius_lt_Γ_radius
      A_mem_inter B_mem_inter A_ne_B M_ne_N C_mem_inter D_mem_inter sbtw_C_M_N_D
      affineIndependent_ACD P_eq_circumcenter E_mem_inter E_ne_A F_mem_inter F_ne_A
      affineIndependent_PMN H_eq_orthocenter
  have hTc : ((N -ᵥ A) +ᵥ M) ∈
      (⟨![B, E, F], hBEF⟩ : Triangle ℝ Pt).circumsphere :=
    Submission.T_mem_circumsphere_BEF Ω_center_eq_M Γ_center_eq_N Ω_radius_lt_Γ_radius
      A_mem_inter B_mem_inter A_ne_B M_ne_N C_mem_inter D_mem_inter sbtw_C_M_N_D
      affineIndependent_ACD P_eq_circumcenter E_mem_inter E_ne_A F_mem_inter F_ne_A
      affineIndependent_PMN H_eq_orthocenter hBEF
  obtain ⟨lam, hlam⟩ :=
    Submission.T_on_H_parallel_line Ω_center_eq_M Γ_center_eq_N Ω_radius_lt_Γ_radius
      A_mem_inter B_mem_inter A_ne_B M_ne_N C_mem_inter D_mem_inter sbtw_C_M_N_D
      affineIndependent_ACD P_eq_circumcenter E_mem_inter E_ne_A F_mem_inter F_ne_A
      affineIndependent_PMN H_eq_orthocenter
  have hperp : inner ℝ (((N -ᵥ A) +ᵥ M) -ᵥ
      (⟨![B, E, F], hBEF⟩ : Triangle ℝ Pt).circumcenter) (P -ᵥ A) = 0 :=
    Submission.QT_perp_AP Ω_center_eq_M Γ_center_eq_N Ω_radius_lt_Γ_radius
      A_mem_inter B_mem_inter A_ne_B M_ne_N C_mem_inter D_mem_inter sbtw_C_M_N_D
      affineIndependent_ACD P_eq_circumcenter E_mem_inter E_ne_A F_mem_inter F_ne_A
      affineIndependent_PMN H_eq_orthocenter hBEF
  refine ⟨hBEF, ?_⟩
  -- the direction of the line AP
  have hPA : P -ᵥ A ∈ (line[ℝ, A, P]).direction :=
    AffineSubspace.vsub_mem_direction (right_mem_affineSpan_pair ℝ A P)
      (left_mem_affineSpan_pair ℝ A P)
  have hdir : (line[ℝ, A, P]).direction = ℝ ∙ (P -ᵥ A) := by
    rw [show line[ℝ, A, P] = affineSpan ℝ ({A, P} : Set Pt) from rfl, direction_affineSpan]
    exact vectorSpan_pair_rev ℝ A P
  -- the point T lies on the line through H in direction AP
  have hmem : ((N -ᵥ A) +ᵥ M) ∈ AffineSubspace.mk' H (line[ℝ, A, P]).direction := by
    rw [AffineSubspace.mem_mk']
    rw [hlam]
    exact Submodule.smul_mem _ _ hPA
  refine ⟨((N -ᵥ A) +ᵥ M), hTc, hmem, ?_⟩
  -- the line is contained in the orthogonal hyperplane at T
  intro x hx
  rw [AffineSubspace.mem_mk'] at hx
  rw [EuclideanGeometry.Sphere.mem_orthRadius_iff_inner_left]
  rw [hdir] at hx
  obtain ⟨mu, hmu⟩ := Submodule.mem_span_singleton.mp hx
  have hHT : H -ᵥ ((N -ᵥ A) +ᵥ M) = -lam • (P -ᵥ A) := by
    rw [← neg_vsub_eq_vsub_rev, hlam, neg_smul]
  have hxT : x -ᵥ ((N -ᵥ A) +ᵥ M) = (mu - lam) • (P -ᵥ A) := by
    have hv : x -ᵥ ((N -ᵥ A) +ᵥ M) =
        (x -ᵥ H) + (H -ᵥ ((N -ᵥ A) +ᵥ M)) :=
      (vsub_add_vsub_cancel x H ((N -ᵥ A) +ᵥ M)).symm
    rw [hv, ← hmu, hHT]
    rw [← add_smul, sub_eq_add_neg]
  rw [hxT, real_inner_smul_left]
  have h2 : inner ℝ (P -ᵥ A)
      (((N -ᵥ A) +ᵥ M) -ᵥ (⟨![B, E, F], hBEF⟩ : Triangle ℝ Pt).circumsphere.center) = 0 := by
    rw [real_inner_comm]
    change inner ℝ (((N -ᵥ A) +ᵥ M) -ᵥ (⟨![B, E, F], hBEF⟩ : Triangle ℝ Pt).circumcenter)
      (P -ᵥ A) = 0
    exact hperp
  rw [h2, mul_zero]

end Submission
