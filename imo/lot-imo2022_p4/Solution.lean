import ChallengeDeps
import Submission

open IMO2022P4
open scoped EuclideanGeometry
open Affine EuclideanGeometry Module
variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
variable [NormedAddTorsor V Pt] [Fact (finrank ℝ V = 2)]

theorem result {A B C D E T P Q R S : Pt}
    (convex_AB : line[ℝ, A, B].SSameSide C D ∧ line[ℝ, A, B].SSameSide D E)
    (convex_BC : line[ℝ, B, C].SSameSide D E ∧ line[ℝ, B, C].SSameSide E A)
    (convex_CD : line[ℝ, C, D].SSameSide E A ∧ line[ℝ, C, D].SSameSide A B)
    (convex_DE : line[ℝ, D, E].SSameSide A B ∧ line[ℝ, D, E].SSameSide B C)
    (convex_EA : line[ℝ, E, A].SSameSide B C ∧ line[ℝ, E, A].SSameSide C D)
    (BC_eq_DE : dist B C = dist D E)
    (T_inside : line[ℝ, A, B].SSameSide T C ∧ line[ℝ, B, C].SSameSide T D ∧
      line[ℝ, C, D].SSameSide T E ∧ line[ℝ, D, E].SSameSide T A ∧ line[ℝ, E, A].SSameSide T B)
    (TB_eq_TD : dist T B = dist T D) (TC_eq_TE : dist T C = dist T E)
    (angle_ABT_eq_angle_TEA : ∠ A B T = ∠ T E A)
    (P_mem_AB : P ∈ line[ℝ, A, B]) (P_mem_CD : P ∈ line[ℝ, C, D])
    (Q_mem_AB : Q ∈ line[ℝ, A, B]) (Q_mem_CT : Q ∈ line[ℝ, C, T])
    (sbtw_P_B_A : Sbtw ℝ P B A) (sbtw_B_A_Q : Sbtw ℝ B A Q)
    (R_mem_AE : R ∈ line[ℝ, A, E]) (R_mem_CD : R ∈ line[ℝ, C, D])
    (S_mem_AE : S ∈ line[ℝ, A, E]) (S_mem_DT : S ∈ line[ℝ, D, T])
    (sbtw_R_E_A : Sbtw ℝ R E A) (sbtw_E_A_S : Sbtw ℝ E A S) :
    Concyclic ({P, S, Q, R} : Set Pt) := by
  exact Submission.result convex_AB convex_BC convex_CD convex_DE convex_EA BC_eq_DE T_inside TB_eq_TD TC_eq_TE angle_ABT_eq_angle_TEA P_mem_AB P_mem_CD Q_mem_AB Q_mem_CT sbtw_P_B_A sbtw_B_A_Q R_mem_AE R_mem_CD S_mem_AE S_mem_DT sbtw_R_E_A sbtw_E_A_S
