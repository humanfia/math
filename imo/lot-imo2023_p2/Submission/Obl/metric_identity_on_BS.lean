import ChallengeDeps
import Submission.Obl.angle_ADB
import Submission.Obl.angle_YAB_of_bisector
import Submission.Obl.nondegenerate_ABD
import Submission.Obl.inner_eq_of_two_zsmul_oangle

open Imo2023P2
open Affine Affine.Simplex EuclideanGeometry FiniteDimensional Module
open scoped Affine EuclideanGeometry Real InnerProductSpace
attribute [local instance] FiniteDimensional.of_fact_finrank_eq_two
variable (V : Type*) (Pt : Type*)
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
variable [NormedAddTorsor V Pt] [hd2 : Fact (finrank ℝ V = 2)]
variable [Module.Oriented ℝ V (Fin 2)]

namespace Submission

/-- The metric identity of IMO 2023 Problem 2: for the point `Y` of the line `BS` satisfying
the internal angle-bisector conditions, `(Y - B) . (Y - D) = (Y - A) . (Y - A)`, i.e. `YA` is
tangent at `A` to the circle through `A`, `B` and `D`. -/
theorem metric_identity_on_BS
  (A B C D E L S P : Pt)
  (Ω ω : Sphere Pt)
  (perp_A_BC prll_D_BC : AffineSubspace ℝ Pt)
  (h_ABC : AffineIndependent ℝ ![A, B, C])
  (h_acute_ABC : (⟨![A, B, C], h_ABC⟩ : Affine.Triangle _ _).AcuteAngled)
  (h_AB_lt_BC : dist A B < dist A C)
  (h_Ω : {A, B, C} ⊆ (Ω : Set Pt))
  (h_S_Ω : dist S C = dist S B ∧ S ∈ (Ω : Set Pt))
  (h_S_A : (∡ C B S).sign = (∡ C B A).sign)
  (h_perp_A_BC : perp_A_BC.direction ⟂ line[ℝ, B, C].direction ∧ A ∈ perp_A_BC)
  (h_D : D ∈ (perp_A_BC : Set Pt) ∩ line[ℝ, B, S])
  (h_E : E ∈ (perp_A_BC : Set Pt) ∩ (Ω : Set Pt))
  (h_E_ne_A : E ≠ A)
  (h_prll_D_BC : D ∈ prll_D_BC ∧ AffineSubspace.Parallel prll_D_BC line[ℝ, B, C])
  (h_L : L ∈ (prll_D_BC : Set Pt) ∩ line[ℝ, B, E])
  (h_ω : {B, D, L} ⊆ (ω : Set Pt))
  (h_P : P ∈ (ω : Set Pt) ∩ (Ω : Set Pt))
  (h_P_ne_B : P ≠ B) :
  ∀ Y : Pt, Y ∈ line[ℝ, B, S] → ∠ B A Y = ∠ Y A C → ∠ B A Y < Real.pi / 2 →
    inner ℝ (Y -ᵥ B) (Y -ᵥ D) = inner ℝ (Y -ᵥ A) (Y -ᵥ A) := by
  intro Y hY hangle hlt
  -- the configuration is non-degenerate: `B ≠ D` and `A`, `B`, `D` are not collinear
  have hnd :=
    Submission.nondegenerate_ABD V Pt A B C D E L S P Ω ω perp_A_BC prll_D_BC
      h_ABC h_acute_ABC h_AB_lt_BC h_Ω h_S_Ω h_S_A h_perp_A_BC h_D h_E h_E_ne_A
      h_prll_D_BC h_L h_ω h_P h_P_ne_B
  have hBD : B ≠ D := hnd.1
  have hnc : ¬ Collinear ℝ ({A, B, D} : Set Pt) := hnd.2
  -- `Y` lies on the line `B D`
  have hDB : D ≠ B := fun h => hBD h.symm
  have hY_BD : Y ∈ line[ℝ, B, D] := by
    rw [affineSpan_pair_eq_of_right_mem_of_ne (k := ℝ) (p₁ := D) (p₂ := B) (p₃ := S) h_D.2 hDB]
    exact hY
  -- both oriented angles are `-∡BAC`
  have h1 : (2 : ℤ) • ∡ A D B = - ∡ B A C :=
    Submission.angle_ADB V Pt A B C D E L S P Ω ω perp_A_BC prll_D_BC
      h_ABC h_acute_ABC h_AB_lt_BC h_Ω h_S_Ω h_S_A h_perp_A_BC h_D h_E h_E_ne_A
      h_prll_D_BC h_L h_ω h_P h_P_ne_B
  have h2 : (2 : ℤ) • ∡ Y A B = - ∡ B A C :=
    Submission.angle_YAB_of_bisector V Pt A B C D E L S P Ω ω perp_A_BC prll_D_BC
      h_ABC h_acute_ABC h_AB_lt_BC h_Ω h_S_Ω h_S_A h_perp_A_BC h_D h_E h_E_ne_A
      h_prll_D_BC h_L h_ω h_P h_P_ne_B Y hY hangle hlt
  -- so the doubled oriented angles agree, and the general lemma concludes
  exact
    Submission.inner_eq_of_two_zsmul_oangle V Pt A B D Y hnc hY_BD (by rw [h2, ← h1])

end Submission
