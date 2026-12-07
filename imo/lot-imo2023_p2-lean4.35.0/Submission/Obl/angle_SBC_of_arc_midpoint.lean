import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.angle_SBC_of_arc_midpoint`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.angle_SBC_of_arc_midpoint`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/angle_SBC_of_arc_midpoint/`
belong to this obligation.
-/

theorem Submission.angle_SBC_of_arc_midpoint : ∀ (V : Type*) (Pt : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt] [NormedAddTorsor V Pt] [Fact (Module.finrank ℝ V = 2)] [Module.Oriented ℝ V (Fin 2)] (A B C S : Pt) (Ω : EuclideanGeometry.Sphere Pt), AffineIndependent ℝ ![A, B, C] → {A, B, C} ⊆ (Ω : Set Pt) → dist S C = dist S B → S ∈ (Ω : Set Pt) → (EuclideanGeometry.oangle C B S).sign = (EuclideanGeometry.oangle C B A).sign → (2 : ℤ) • EuclideanGeometry.oangle S B C = EuclideanGeometry.oangle B A C + Real.pi := by
  intro V Pt _ _ _ _ _ _ A B C S Ω hABC hΩ hdist hSΩ hsign
  -- `A`, `B`, `C` are pairwise distinct.
  have hAB : A ≠ B := by
    simpa using hABC.injective.ne (by decide : (0 : Fin 3) ≠ 1)
  have hAC : A ≠ C := by
    simpa using hABC.injective.ne (by decide : (0 : Fin 3) ≠ 2)
  have hBC : B ≠ C := by
    simpa using hABC.injective.ne (by decide : (1 : Fin 3) ≠ 2)
  -- `A`, `B`, `C` are not collinear.
  have hnc : ¬ Collinear ℝ ({A, B, C} : Set Pt) :=
    affineIndependent_iff_not_collinear_set.mp hABC
  have hncCBA : ¬ Collinear ℝ ({C, B, A} : Set Pt) := by
    have hset : ({C, B, A} : Set Pt) = {A, B, C} := by
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rwa [hset]
  -- Hence `∡ C B A` has nonzero sign, and so does `∡ C B S` by the hypothesis.
  have hCBA : (EuclideanGeometry.oangle C B A).sign ≠ 0 := fun h0 =>
    hncCBA (EuclideanGeometry.oangle_sign_eq_zero_iff_collinear.mp h0)
  have hCBS : (EuclideanGeometry.oangle C B S).sign ≠ 0 := by
    rw [hsign]
    exact hCBA
  -- In particular `S ≠ B` and `S ≠ C`.
  have hSB : S ≠ B := EuclideanGeometry.right_ne_of_oangle_sign_ne_zero hCBS
  have hSC : S ≠ C := (EuclideanGeometry.left_ne_right_of_oangle_sign_ne_zero hCBS).symm
  -- Rotating the points does not change the sign, so `∡ B S C` and `∡ B A C` have the same sign.
  have hsign' : (EuclideanGeometry.oangle B S C).sign = (EuclideanGeometry.oangle B A C).sign := by
    rw [EuclideanGeometry.oangle_rotate_sign C B S, EuclideanGeometry.oangle_rotate_sign C B A]
    exact hsign
  have hBSC : (EuclideanGeometry.oangle B S C).sign ≠ 0 := by
    rw [EuclideanGeometry.oangle_rotate_sign C B S]
    exact hCBS
  -- `A`, `B`, `C`, `S` all lie on `Ω`.
  have hAΩ : A ∈ (Ω : Set Pt) := hΩ (by simp)
  have hBΩ : B ∈ (Ω : Set Pt) := hΩ (by simp)
  have hCΩ : C ∈ (Ω : Set Pt) := hΩ (by simp)
  -- Angles in the same segment: twice `∡ B S C` equals twice `∡ B A C`.
  have h2 : (2 : ℤ) • EuclideanGeometry.oangle B S C =
      (2 : ℤ) • EuclideanGeometry.oangle B A C :=
    EuclideanGeometry.Sphere.two_zsmul_oangle_eq hBΩ hSΩ hAΩ hCΩ hSB hSC hAB hAC
  -- Since both have the same nonzero sign, the angles themselves are equal.
  have hBSC_eq : EuclideanGeometry.oangle B S C = EuclideanGeometry.oangle B A C :=
    (Real.Angle.two_zsmul_eq_iff_eq hBSC hsign').mp h2
  -- The triangle `S B C` is isosceles with apex `S`.
  have hiso : EuclideanGeometry.oangle C S B =
      Real.pi - (2 : ℤ) • EuclideanGeometry.oangle S B C :=
    EuclideanGeometry.oangle_eq_pi_sub_two_zsmul_oangle_of_dist_eq hBC hdist.symm
  -- Reversing the points negates the oriented angle.
  have hrev : EuclideanGeometry.oangle C S B = -EuclideanGeometry.oangle B S C := by
    rw [EuclideanGeometry.oangle_rev C S B, neg_neg]
  -- Combining: `-∡ B A C = π - 2 • ∡ S B C`.
  have hkey : -EuclideanGeometry.oangle B A C =
      Real.pi - (2 : ℤ) • EuclideanGeometry.oangle S B C := by
    rw [← hBSC_eq, ← hrev]
    exact hiso
  have hfin : EuclideanGeometry.oangle B A C =
      -(Real.pi - (2 : ℤ) • EuclideanGeometry.oangle S B C) :=
    neg_eq_iff_eq_neg.mp hkey
  rw [hfin]
  abel
