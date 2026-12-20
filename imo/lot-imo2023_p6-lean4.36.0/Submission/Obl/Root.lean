import ChallengeDeps
import Submission.Helpers
import Submission.Obl.p6__nondegenerate
import Submission.Obl.p6__coaxal
import Submission.Obl.p6__two_points
open Imo2023P6
open scoped Cardinal EuclideanGeometry Real
open Affine Module
variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
variable [NormedAddTorsor V P] [Fact (finrank ℝ V = 2)]

namespace Submission

/-- IMO 2023 Problem 6, assembled from the three children of the split:
`p6.nondegenerate` (the three triangles are nondegenerate, so the circumspheres exist),
`p6.two_points` (the first two circumcircles meet in two distinct points) and
`p6.coaxal` (any point on the first two circumcircles lies on the third). -/
theorem imo2023_p6 {A B C A₁ B₁ C₁ A₂ B₂ C₂ : P}
    (affineIndependent_ABC : AffineIndependent ℝ ![A, B, C])
    (equilateral_ABC : (⟨_, affineIndependent_ABC⟩ : Triangle ℝ P).Equilateral)
    (A₁_mem_interior_ABC : A₁ ∈ (⟨_, affineIndependent_ABC⟩ : Triangle ℝ P).interior)
    (B₁_mem_interior_ABC : B₁ ∈ (⟨_, affineIndependent_ABC⟩ : Triangle ℝ P).interior)
    (C₁_mem_interior_ABC : C₁ ∈ (⟨_, affineIndependent_ABC⟩ : Triangle ℝ P).interior)
    (BA₁_eq_A₁C : dist B A₁ = dist A₁ C) (CB₁_eq_B₁A : dist C B₁ = dist B₁ A)
    (AC₁_eq_C₁B : dist A C₁ = dist C₁ B)
    (angle_BA₁C_add_angle_CB₁A_add_angle_AC₁B :
      ∠ B A₁ C + ∠ C B₁ A + ∠ A C₁ B = 8 / 3 * π)
    (A₂_mem_inf_BC₁_CB₁ : A₂ ∈ line[ℝ, B, C₁] ⊓ line[ℝ, C, B₁])
    (B₂_mem_inf_CA₁_AC₁ : B₂ ∈ line[ℝ, C, A₁] ⊓ line[ℝ, A, C₁])
    (C₂_mem_inf_AB₁_BA₁ : C₂ ∈ line[ℝ, A, B₁] ⊓ line[ℝ, B, A₁])
    (affineIndependent_A₁B₁C₁ : AffineIndependent ℝ ![A₁, B₁, C₁])
    (scalene_A₁B₁C₁ : (⟨_, affineIndependent_A₁B₁C₁⟩ : Triangle ℝ P).Scalene) :
    ∃ affineIndependent_AA₁A₂ : AffineIndependent ℝ ![A, A₁, A₂],
    ∃ affineIndependent_BB₁B₂ : AffineIndependent ℝ ![B, B₁, B₂],
    ∃ affineIndependent_CC₁C₂ : AffineIndependent ℝ ![C, C₁, C₂],
    2 ≤ #((⟨_, affineIndependent_AA₁A₂⟩ : Triangle ℝ P).circumsphere ∩
          (⟨_, affineIndependent_BB₁B₂⟩ : Triangle ℝ P).circumsphere ∩
          (⟨_, affineIndependent_CC₁C₂⟩ : Triangle ℝ P).circumsphere : Set P) := by
  obtain ⟨h₁, h₂, h₃⟩ :=
    p6.nondegenerate A B C A₁ B₁ C₁ A₂ B₂ C₂ affineIndependent_ABC equilateral_ABC
      A₁_mem_interior_ABC B₁_mem_interior_ABC C₁_mem_interior_ABC BA₁_eq_A₁C
      CB₁_eq_B₁A AC₁_eq_C₁B angle_BA₁C_add_angle_CB₁A_add_angle_AC₁B A₂_mem_inf_BC₁_CB₁
      B₂_mem_inf_CA₁_AC₁ C₂_mem_inf_AB₁_BA₁ affineIndependent_A₁B₁C₁ scalene_A₁B₁C₁
  obtain ⟨X, Y, hXY, hXA, hXB, hYA, hYB⟩ :=
    p6.two_points A B C A₁ B₁ C₁ A₂ B₂ C₂ affineIndependent_ABC equilateral_ABC
      A₁_mem_interior_ABC B₁_mem_interior_ABC C₁_mem_interior_ABC BA₁_eq_A₁C
      CB₁_eq_B₁A AC₁_eq_C₁B angle_BA₁C_add_angle_CB₁A_add_angle_AC₁B A₂_mem_inf_BC₁_CB₁
      B₂_mem_inf_CA₁_AC₁ C₂_mem_inf_AB₁_BA₁ affineIndependent_A₁B₁C₁ scalene_A₁B₁C₁ h₁ h₂
  have hXC : X ∈ (⟨![C, C₁, C₂], h₃⟩ : Triangle ℝ P).circumsphere :=
    p6.coaxal A B C A₁ B₁ C₁ A₂ B₂ C₂ affineIndependent_ABC equilateral_ABC
      A₁_mem_interior_ABC B₁_mem_interior_ABC C₁_mem_interior_ABC BA₁_eq_A₁C
      CB₁_eq_B₁A AC₁_eq_C₁B angle_BA₁C_add_angle_CB₁A_add_angle_AC₁B A₂_mem_inf_BC₁_CB₁
      B₂_mem_inf_CA₁_AC₁ C₂_mem_inf_AB₁_BA₁ affineIndependent_A₁B₁C₁ scalene_A₁B₁C₁ h₁ h₂ h₃
      X hXA hXB
  have hYC : Y ∈ (⟨![C, C₁, C₂], h₃⟩ : Triangle ℝ P).circumsphere :=
    p6.coaxal A B C A₁ B₁ C₁ A₂ B₂ C₂ affineIndependent_ABC equilateral_ABC
      A₁_mem_interior_ABC B₁_mem_interior_ABC C₁_mem_interior_ABC BA₁_eq_A₁C
      CB₁_eq_B₁A AC₁_eq_C₁B angle_BA₁C_add_angle_CB₁A_add_angle_AC₁B A₂_mem_inf_BC₁_CB₁
      B₂_mem_inf_CA₁_AC₁ C₂_mem_inf_AB₁_BA₁ affineIndependent_A₁B₁C₁ scalene_A₁B₁C₁ h₁ h₂ h₃
      Y hYA hYB
  refine ⟨h₁, h₂, h₃, ?_⟩
  rw [Cardinal.two_le_iff]
  exact ⟨⟨X, by exact ⟨⟨hXA, hXB⟩, hXC⟩⟩, ⟨Y, by exact ⟨⟨hYA, hYB⟩, hYC⟩⟩, by
    intro h
    exact hXY (Subtype.ext_iff.mp h)⟩

end Submission
