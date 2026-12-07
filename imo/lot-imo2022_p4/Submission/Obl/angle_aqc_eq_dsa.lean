import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.angle_aqc_eq_dsa`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.angle_aqc_eq_dsa`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/angle_aqc_eq_dsa/`
belong to this obligation.
-/


namespace Submission.Obl.angle_aqc_eq_dsa

open scoped Affine

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
  [NormedAddTorsor V Pt] [Fact (Module.finrank ℝ V = 2)]

/-- The line through two points does not depend on their order. -/
lemma line_swap {p₁ p₂ : Pt} : line[ℝ, p₁, p₂] = line[ℝ, p₂, p₁] := by
  show affineSpan ℝ (insert p₁ ({p₂} : Set Pt)) = affineSpan ℝ (insert p₂ ({p₁} : Set Pt))
  rw [show (insert p₁ ({p₂} : Set Pt)) = insert p₂ ({p₁} : Set Pt) by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto]

/-- If `P` and `R` are strictly on the same side of a line through `Q`, then `Q` is not
strictly between them. -/
lemma not_wbtw_of_sSameSide {X Y P R Q : Pt}
    (h : (line[ℝ, X, Y]).SSameSide P R) (hQ : Q ∈ line[ℝ, X, Y]) :
    ¬ Wbtw ℝ P Q R := by
  intro hw
  exact h.not_wOppSide (AffineSubspace.wOppSide_iff_exists_wbtw.mpr ⟨Q, hQ, hw⟩)

/-- Of three collinear points, if the second is not between the other two and the first is not
between the other two, then the third is strictly between them. -/
lemma sbtw_of_not_wbtw {P Q R : Pt}
    (hcol : Collinear ℝ ({P, Q, R} : Set Pt))
    (h1 : ¬ Wbtw ℝ P Q R) (h2 : ¬ Wbtw ℝ R P Q)
    (hPQ : P ≠ Q) (hQR : Q ≠ R) (hPR : P ≠ R) :
    Sbtw ℝ P R Q := by
  rcases hcol.wbtw_or_wbtw_or_wbtw with h | h | h
  · exact absurd h h1
  · exact ⟨h.symm, hPR.symm, hQR.symm⟩
  · exact absurd h h2

/-- Collinearity from membership in a line. -/
lemma collinear_of_mem_line {P Q R : Pt} (h : Q ∈ line[ℝ, P, R]) :
    Collinear ℝ ({P, Q, R} : Set Pt) := by
  have h' : Collinear ℝ (insert Q ({P, R} : Set Pt)) :=
    (collinear_insert_iff_of_mem_affineSpan h).mpr (collinear_pair ℝ P R)
  rwa [show (insert Q ({P, R} : Set Pt)) = ({P, Q, R} : Set Pt) by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto] at h'


end Submission.Obl.angle_aqc_eq_dsa

open scoped EuclideanGeometry
open Submission.Obl.angle_aqc_eq_dsa

theorem Submission.angle_aqc_eq_dsa : ∀ {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt] [NormedAddTorsor V Pt] [Fact (Module.finrank ℝ V = 2)] {A B C D E T Q S : Pt}, ((line[ℝ, A, B]).SSameSide C D ∧ (line[ℝ, A, B]).SSameSide D E) → ((line[ℝ, B, C]).SSameSide D E ∧ (line[ℝ, B, C]).SSameSide E A) → ((line[ℝ, C, D]).SSameSide E A ∧ (line[ℝ, C, D]).SSameSide A B) → ((line[ℝ, D, E]).SSameSide A B ∧ (line[ℝ, D, E]).SSameSide B C) → ((line[ℝ, E, A]).SSameSide B C ∧ (line[ℝ, E, A]).SSameSide C D) → dist B C = dist D E → ((line[ℝ, A, B]).SSameSide T C ∧ (line[ℝ, B, C]).SSameSide T D ∧ (line[ℝ, C, D]).SSameSide T E ∧ (line[ℝ, D, E]).SSameSide T A ∧ (line[ℝ, E, A]).SSameSide T B) → dist T B = dist T D → dist T C = dist T E → (EuclideanGeometry.angle B T C = EuclideanGeometry.angle D T E ∧ EuclideanGeometry.angle T B C = EuclideanGeometry.angle T D E ∧ EuclideanGeometry.angle T C B = EuclideanGeometry.angle T E D) → EuclideanGeometry.angle A B T = EuclideanGeometry.angle T E A → Q ∈ line[ℝ, A, B] → Q ∈ line[ℝ, C, T] → S ∈ line[ℝ, A, E] → S ∈ line[ℝ, D, T] → Sbtw ℝ B A Q → Sbtw ℝ E A S → EuclideanGeometry.angle A Q C = EuclideanGeometry.angle D S A := by
  intro V Pt _ _ _ _ _ A B C D E T Q S h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
  -- ## Non-membership facts
  have hC_AB : C ∉ line[ℝ, A, B] := h1.1.left_notMem
  have hA_BC : A ∉ line[ℝ, B, C] := h2.2.right_notMem
  have hA_DE : A ∉ line[ℝ, D, E] := h4.1.left_notMem
  have hD_AE : D ∉ line[ℝ, A, E] := by rw [line_swap]; exact h5.2.right_notMem
  have hT_AB : T ∉ line[ℝ, A, B] := h7.1.left_notMem
  have hT_BC : T ∉ line[ℝ, B, C] := h7.2.1.left_notMem
  have hT_DE : T ∉ line[ℝ, D, E] := h7.2.2.2.1.left_notMem
  have hT_AE : T ∉ line[ℝ, A, E] := by rw [line_swap]; exact h7.2.2.2.2.left_notMem
  -- ## Same-side chains for `T`
  have hT_A_BC : (line[ℝ, B, C]).SSameSide T A := h7.2.1.trans (h2.1.trans h2.2)
  have hT_D_AE : (line[ℝ, A, E]).SSameSide T D := by
    rw [line_swap]; exact h7.2.2.2.2.trans (h5.1.trans h5.2)
  -- ## Distinctness
  have hQB : Q ≠ B := h16.left_ne_right.symm
  have hQC : Q ≠ C := by rintro rfl; exact hC_AB h12
  have hQT : Q ≠ T := by rintro rfl; exact hT_AB h12
  have hCT : C ≠ T := by rintro rfl; exact hT_BC (right_mem_affineSpan_pair ℝ B C)
  have hSD : S ≠ D := by rintro rfl; exact hD_AE h14
  have hST : S ≠ T := by rintro rfl; exact hT_AE h14
  have hDT : D ≠ T := by rintro rfl; exact hT_DE (left_mem_affineSpan_pair ℝ D E)
  -- ## `T` lies strictly between `C` and `Q`
  have hCTQ : Sbtw ℝ C T Q := by
    have hQA_BC : (line[ℝ, B, C]).SSameSide A Q := by
      obtain ⟨r, hr, rfl⟩ := h16.right_mem_image_Ioi
      exact AffineSubspace.sSameSide_lineMap_right (left_mem_affineSpan_pair ℝ B C) hA_BC (by have h1 : (1:ℝ) < r := hr; linarith)
    have hQT_BC : (line[ℝ, B, C]).SSameSide Q T := hQA_BC.symm.trans hT_A_BC.symm
    exact Submission.Obl.angle_aqc_eq_dsa.sbtw_of_not_wbtw
      (Submission.Obl.angle_aqc_eq_dsa.collinear_of_mem_line h13)
      (Submission.Obl.angle_aqc_eq_dsa.not_wbtw_of_sSameSide (X := A) (Y := B) h7.1.symm h12)
      (Submission.Obl.angle_aqc_eq_dsa.not_wbtw_of_sSameSide (X := B) (Y := C) hQT_BC.symm
        (right_mem_affineSpan_pair ℝ B C))
      hQC.symm hQT hCT
  -- ## `T` lies strictly between `D` and `S`
  have hDTS : Sbtw ℝ D T S := by
    have hAS_DE : (line[ℝ, D, E]).SSameSide A S := by
      obtain ⟨r, hr, rfl⟩ := h17.right_mem_image_Ioi
      exact AffineSubspace.sSameSide_lineMap_right (right_mem_affineSpan_pair ℝ D E) hA_DE (by have h1 : (1:ℝ) < r := hr; linarith)
    have hST_DE : (line[ℝ, D, E]).SSameSide S T := hAS_DE.symm.trans h7.2.2.2.1.symm
    exact Submission.Obl.angle_aqc_eq_dsa.sbtw_of_not_wbtw
      (Submission.Obl.angle_aqc_eq_dsa.collinear_of_mem_line h15)
      (Submission.Obl.angle_aqc_eq_dsa.not_wbtw_of_sSameSide (X := A) (Y := E) hT_D_AE.symm h14)
      (Submission.Obl.angle_aqc_eq_dsa.not_wbtw_of_sSameSide (X := D) (Y := E) hST_DE.symm
        (left_mem_affineSpan_pair ℝ D E))
      hSD.symm hST hDT
  -- ## Ray identifications
  have hAQC : EuclideanGeometry.angle A Q C = EuclideanGeometry.angle B Q T := by
    rw [← Sbtw.angle_eq_right A hCTQ.symm, Sbtw.angle_eq_left T h16.symm]
  have hDSA : EuclideanGeometry.angle D S A = EuclideanGeometry.angle T S E := by
    rw [EuclideanGeometry.angle_comm D S A, ← Sbtw.angle_eq_right A hDTS.symm,
      EuclideanGeometry.angle_comm A S T, Sbtw.angle_eq_right T h17.symm]
  -- ## The angles at `B` and `E`
  have hTBQ : EuclideanGeometry.angle T B Q = EuclideanGeometry.angle A B T := by
    rw [← Sbtw.angle_eq_right T h16, EuclideanGeometry.angle_comm T B A]
  have hTES : EuclideanGeometry.angle T E S = EuclideanGeometry.angle T E A := by
    rw [← Sbtw.angle_eq_right T h17]
  -- ## Straight-angle reductions
  have hQTB : EuclideanGeometry.angle Q T B = Real.pi - EuclideanGeometry.angle B T C := by
    have hpi : EuclideanGeometry.angle Q T C = Real.pi := by
      rw [EuclideanGeometry.angle_comm]; exact hCTQ.angle₁₂₃_eq_pi
    have h := EuclideanGeometry.angle_add_angle_eq_pi_of_angle_eq_pi (p₁ := B) (p₂ := Q) (p₃ := T) (p₄ := C) hpi
    rw [EuclideanGeometry.angle_comm B T Q] at h
    linarith
  have hSTE : EuclideanGeometry.angle S T E = Real.pi - EuclideanGeometry.angle D T E := by
    have hpi : EuclideanGeometry.angle D T S = Real.pi := hDTS.angle₁₂₃_eq_pi
    have h := EuclideanGeometry.angle_add_angle_eq_pi_of_angle_eq_pi (p₁ := E) (p₂ := D) (p₃ := T) (p₄ := S) hpi
    rw [EuclideanGeometry.angle_comm E T D, EuclideanGeometry.angle_comm E T S] at h
    linarith
  -- ## Triangle sums
  have hsum1 : EuclideanGeometry.angle B Q T + EuclideanGeometry.angle Q T B + EuclideanGeometry.angle T B Q = Real.pi :=
    EuclideanGeometry.angle_add_angle_add_angle_eq_pi T hQB
  have hsum2 : EuclideanGeometry.angle T S E + EuclideanGeometry.angle S E T + EuclideanGeometry.angle E T S = Real.pi :=
    EuclideanGeometry.angle_add_angle_add_angle_eq_pi E hST
  -- ## Conclusion
  rw [hAQC, hDSA]
  have e1 : EuclideanGeometry.angle B Q T = EuclideanGeometry.angle B T C - EuclideanGeometry.angle A B T := by
    rw [hQTB, hTBQ] at hsum1
    linarith
  have e2 : EuclideanGeometry.angle T S E = EuclideanGeometry.angle D T E - EuclideanGeometry.angle T E A := by
    rw [EuclideanGeometry.angle_comm S E T, EuclideanGeometry.angle_comm E T S, hSTE, hTES] at hsum2
    linarith
  rw [e1, e2, h10.1, h11]

