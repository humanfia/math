import ChallengeDeps
import Submission

open IMO2021P4
open scoped EuclideanGeometry
open Affine EuclideanGeometry Module
variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
variable [NormedAddTorsor V Pt] [Fact (finrank ℝ V = 2)]

theorem result {A B C D I X Y Z T : Pt} {Γ : Sphere Pt}
    (affineIndependent_ABC : AffineIndependent ℝ ![A, B, C])
    (diagonals_cross : ∃ M : Pt, Sbtw ℝ A M C ∧ Sbtw ℝ B M D)
    (center_eq_I : Γ.center = I)
    (tangent_AB : ∃ K : Pt, Wbtw ℝ A K B ∧ Γ.IsTangentAt K line[ℝ, A, B])
    (tangent_BC : ∃ K : Pt, Wbtw ℝ B K C ∧ Γ.IsTangentAt K line[ℝ, B, C])
    (tangent_CD : ∃ K : Pt, Wbtw ℝ C K D ∧ Γ.IsTangentAt K line[ℝ, C, D])
    (tangent_DA : ∃ K : Pt, Wbtw ℝ D K A ∧ Γ.IsTangentAt K line[ℝ, D, A])
    (affineIndependent_AIC : AffineIndependent ℝ ![A, I, C])
    (X_mem_Ω : X ∈ (⟨_, affineIndependent_AIC⟩ : Triangle ℝ Pt).circumsphere)
    (sbtw_B_A_X : Sbtw ℝ B A X)
    (Z_mem_Ω : Z ∈ (⟨_, affineIndependent_AIC⟩ : Triangle ℝ Pt).circumsphere)
    (sbtw_B_C_Z : Sbtw ℝ B C Z)
    (Y_mem_Ω : Y ∈ (⟨_, affineIndependent_AIC⟩ : Triangle ℝ Pt).circumsphere)
    (sbtw_A_D_Y : Sbtw ℝ A D Y)
    (T_mem_Ω : T ∈ (⟨_, affineIndependent_AIC⟩ : Triangle ℝ Pt).circumsphere)
    (sbtw_C_D_T : Sbtw ℝ C D T) :
    dist A D + dist D T + dist T X + dist X A = dist C D + dist D Y + dist Y Z + dist Z C := by
  exact Submission.result affineIndependent_ABC diagonals_cross center_eq_I tangent_AB tangent_BC tangent_CD tangent_DA affineIndependent_AIC X_mem_Ω sbtw_B_A_X Z_mem_Ω sbtw_B_C_Z Y_mem_Ω sbtw_A_D_Y T_mem_Ω sbtw_C_D_T
