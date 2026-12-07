import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.angle_YAB_of_bisector`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.angle_YAB_of_bisector`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/angle_YAB_of_bisector/`
belong to this obligation.
-/

theorem Submission.angle_YAB_of_bisector : ∀ (V : Type*) (Pt : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt] [NormedAddTorsor V Pt] [Fact (Module.finrank ℝ V = 2)] [Module.Oriented ℝ V (Fin 2)] (A B C D E L S P : Pt) (Ω ω : EuclideanGeometry.Sphere Pt) (perp_A_BC prll_D_BC : AffineSubspace ℝ Pt) (h_ABC : AffineIndependent ℝ ![A, B, C]) (h_acute_ABC : (⟨![A, B, C], h_ABC⟩ : Affine.Triangle ℝ Pt).AcuteAngled) (h_AB_lt_BC : dist A B < dist A C) (h_Ω : {A, B, C} ⊆ (Ω : Set Pt)) (h_S_Ω : dist S C = dist S B ∧ S ∈ (Ω : Set Pt)) (h_S_A : (EuclideanGeometry.oangle C B S).sign = (EuclideanGeometry.oangle C B A).sign) (h_perp_A_BC : perp_A_BC.direction ⟂ line[ℝ, B, C].direction ∧ A ∈ perp_A_BC) (h_D : D ∈ (perp_A_BC : Set Pt) ∩ line[ℝ, B, S]) (h_E : E ∈ (perp_A_BC : Set Pt) ∩ (Ω : Set Pt)) (h_E_ne_A : E ≠ A) (h_prll_D_BC : D ∈ prll_D_BC ∧ AffineSubspace.Parallel prll_D_BC line[ℝ, B, C]) (h_L : L ∈ (prll_D_BC : Set Pt) ∩ line[ℝ, B, E]) (h_ω : {B, D, L} ⊆ (ω : Set Pt)) (h_P : P ∈ (ω : Set Pt) ∩ (Ω : Set Pt)) (h_P_ne_B : P ≠ B), ∀ Y : Pt, Y ∈ line[ℝ, B, S] → EuclideanGeometry.angle B A Y = EuclideanGeometry.angle Y A C → EuclideanGeometry.angle B A Y < Real.pi / 2 → (2 : ℤ) • EuclideanGeometry.oangle Y A B = - EuclideanGeometry.oangle B A C := by
  intro V Pt _ _ _ _ _ _ A B C D E L S P Ω ω perp_A_BC prll_D_BC h_ABC h_acute_ABC h_AB_lt_BC h_Ω h_S_Ω h_S_A h_perp_A_BC h_D h_E h_E_ne_A h_prll_D_BC h_L h_ω h_P h_P_ne_B Y hY h_ang h_lt
  -- `A`, `B`, `C` are pairwise distinct.
  have hBA : B ≠ A := by
    intro h
    have h10 : (1 : Fin 3) = 0 :=
      h_ABC.injective (a₁ := 1) (a₂ := 0) (by simp [h])
    exact absurd h10 (by decide)
  have hCA : C ≠ A := by
    intro h
    have h20 : (2 : Fin 3) = 0 :=
      h_ABC.injective (a₁ := 2) (a₂ := 0) (by simp [h])
    exact absurd h20 (by decide)
  -- `Y ≠ A`, since `∠ B A A = π/2` is not `< π/2`.
  have hYA : Y ≠ A := by
    intro h
    rw [h] at h_lt
    simp at h_lt
  -- The three points `A, B, C` are not collinear.
  have hnc : ¬ Collinear ℝ ({A, B, C} : Set Pt) := affineIndependent_iff_not_collinear_set.mp h_ABC
  have hset : ({B, A, C} : Set Pt) = {A, B, C} := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hα : EuclideanGeometry.oangle B A C ≠ 0 := by
    intro h0
    apply hnc
    have hcol : Collinear ℝ ({B, A, C} : Set Pt) :=
      EuclideanGeometry.oangle_eq_zero_or_eq_pi_iff_collinear.mp (Or.inl h0)
    rwa [hset] at hcol
  -- The oriented angles at `A` are equal up to sign.
  have hpq : EuclideanGeometry.oangle B A Y = EuclideanGeometry.oangle Y A C ∨
      EuclideanGeometry.oangle B A Y = -EuclideanGeometry.oangle Y A C :=
    EuclideanGeometry.oangle_eq_or_eq_neg_of_angle_eq h_ang hBA.symm hYA.symm hYA.symm hCA.symm
  -- Oriented angles at a point add.
  have hadd : EuclideanGeometry.oangle B A Y + EuclideanGeometry.oangle Y A C =
      EuclideanGeometry.oangle B A C := EuclideanGeometry.oangle_add hBA hYA hCA
  -- The minus sign would force `∡ B A C = 0`.
  have hpq_eq : EuclideanGeometry.oangle B A Y = EuclideanGeometry.oangle Y A C := by
    rcases hpq with h | h
    · exact h
    · exfalso
      apply hα
      rw [← hadd, h, neg_add_cancel]
  -- Hence `∡ B A C = 2 • ∡ B A Y`.
  have hα2 : EuclideanGeometry.oangle B A C =
      (2 : ℤ) • EuclideanGeometry.oangle B A Y := by
    rw [← hadd, hpq_eq, two_zsmul]
  -- Reversing the first and third points negates the angle.
  rw [EuclideanGeometry.oangle_rev B A Y, hα2, zsmul_neg]
