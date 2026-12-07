import ChallengeDeps
import Submission.Helpers
import Submission.Obl.xy_homothety
import Submission.Obl.ap_power
import Submission.Obl.angle_assembly
open IMO2024P4
open scoped Real
open Affine EuclideanGeometry Module
variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
variable [NormedAddTorsor V Pt] [Fact (finrank ℝ V = 2)]

namespace Submission

theorem result {A B C I X Y P K L : Pt} {ω : Sphere Pt}
    (affineIndependent_ABC : AffineIndependent ℝ ![A, B, C]) (AB_lt_AC : dist A B < dist A C)
    (AC_lt_BC : dist A C < dist B C)
    (incenter_eq_I : (⟨_, affineIndependent_ABC⟩ : Triangle ℝ Pt).incenter = I)
    (incircle_eq_ω : (⟨_, affineIndependent_ABC⟩ : Triangle ℝ Pt).insphere = ω)
    (X_mem_BC : X ∈ line[ℝ, B, C]) (X_ne_C : X ≠ C)
    (isTangent_mk'_X_parallel_AC : ω.IsTangent (AffineSubspace.mk' X line[ℝ, A, C].direction))
    (Y_mem_BC : Y ∈ line[ℝ, B, C]) (Y_ne_B : Y ≠ B)
    (isTangent_mk'_Y_parallel_AB : ω.IsTangent (AffineSubspace.mk' Y line[ℝ, A, B].direction))
    (P_mem_inter :
      P ∈ (line[ℝ, A, I] ∩ (⟨_, affineIndependent_ABC⟩ : Triangle ℝ Pt).circumsphere : Set Pt))
    (P_ne_A : P ≠ A) (K_eq_midpoint_AC : K = midpoint ℝ A C)
    (L_eq_midpoint_AB : L = midpoint ℝ A B) : ∠ K I L + ∠ Y P X = π := by
  obtain ⟨Q, lam, hQBC, hQAI, hSbtw, hlam, hYQ, hXQ, hpow⟩ :=
    xy_homothety A B C I X Y ω affineIndependent_ABC incenter_eq_I incircle_eq_ω
      X_mem_BC X_ne_C isTangent_mk'_X_parallel_AC Y_mem_BC Y_ne_B
      isTangent_mk'_Y_parallel_AB
  obtain ⟨c, hc, hA'Q, hprod, hA'off⟩ :=
    ap_power A B C I P ω affineIndependent_ABC incenter_eq_I incircle_eq_ω P_mem_inter
      P_ne_A Q hQBC hQAI
  exact angle_assembly A B C I X Y P K L Q ω affineIndependent_ABC lam c
    incenter_eq_I incircle_eq_ω K_eq_midpoint_AC L_eq_midpoint_AB hQBC hQAI hSbtw hlam
    hYQ hXQ hpow hc hA'Q hprod hA'off

end Submission
