import Mathlib
import ChallengeDeps
import Submission.Obl.angle_aqc_eq_dsa
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-!
# `Submission.order_dichotomy`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.order_dichotomy`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/order_dichotomy/`
belong to this obligation.
-/

namespace Submission.Obl.order_dichotomy

open scoped Affine

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
  [NormedAddTorsor V Pt] [Fact (Module.finrank ℝ V = 2)]

/-- On a line through `p₁`, every point is `p₁` plus a multiple of the vector `p₂ -ᵥ p₁`. -/
lemma exists_smul_vsub_of_mem_line {p₁ p₂ p : Pt} (h : p ∈ line[ℝ, p₁, p₂]) :
    ∃ r : ℝ, r • (p₂ -ᵥ p₁) = p -ᵥ p₁ := by
  have h' : (p -ᵥ p₁) +ᵥ p₁ ∈ line[ℝ, p₁, p₂] := by rwa [vsub_vadd]
  exact vadd_left_mem_affineSpan_pair.mp h'

end Submission.Obl.order_dichotomy

open Submission.Obl.order_dichotomy

theorem Submission.order_dichotomy : ∀ {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt] [NormedAddTorsor V Pt] [Fact (Module.finrank ℝ V = 2)] {A B C D E T Q S : Pt}, ((line[ℝ, A, B]).SSameSide C D ∧ (line[ℝ, A, B]).SSameSide D E) → ((line[ℝ, B, C]).SSameSide D E ∧ (line[ℝ, B, C]).SSameSide E A) → ((line[ℝ, C, D]).SSameSide E A ∧ (line[ℝ, C, D]).SSameSide A B) → ((line[ℝ, D, E]).SSameSide A B ∧ (line[ℝ, D, E]).SSameSide B C) → ((line[ℝ, E, A]).SSameSide B C ∧ (line[ℝ, E, A]).SSameSide C D) → dist B C = dist D E → ((line[ℝ, A, B]).SSameSide T C ∧ (line[ℝ, B, C]).SSameSide T D ∧ (line[ℝ, C, D]).SSameSide T E ∧ (line[ℝ, D, E]).SSameSide T A ∧ (line[ℝ, E, A]).SSameSide T B) → dist T B = dist T D → dist T C = dist T E → (EuclideanGeometry.angle B T C = EuclideanGeometry.angle D T E ∧ EuclideanGeometry.angle T B C = EuclideanGeometry.angle T D E ∧ EuclideanGeometry.angle T C B = EuclideanGeometry.angle T E D) → EuclideanGeometry.angle A B T = EuclideanGeometry.angle T E A → Q ∈ line[ℝ, A, B] → Q ∈ line[ℝ, C, T] → S ∈ line[ℝ, A, E] → S ∈ line[ℝ, D, T] → (line[ℝ, A, T]).SOppSide B E → (line[ℝ, C, T]).SOppSide B D → (line[ℝ, D, T]).SOppSide C E → ∀ (φ : V →ₗ[ℝ] V) (t : ℝ), 0 < t → φ (B -ᵥ T) = E -ᵥ T → φ (C -ᵥ T) = t • (D -ᵥ T) → (∀ x : V, ‖φ x‖ = (dist T E / dist T B) * ‖x‖) → S -ᵥ T = φ (Q -ᵥ T) → ((Sbtw ℝ C T Q ∧ Sbtw ℝ D T S) ∨ (Sbtw ℝ T C Q ∧ Sbtw ℝ T D S)) := by
  intro V Pt _ _ _ _ _ A B C D E T Q S
    h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 φ t ht hφB hφC hφnorm hφQ
  -- ## Non-membership facts taken from the strict side conditions
  have hT_AB : T ∉ line[ℝ, A, B] := h7.1.left_notMem
  have hC_AB : C ∉ line[ℝ, A, B] := h1.1.left_notMem
  have hT_AE : T ∉ line[ℝ, A, E] := by
    rw [Submission.Obl.angle_aqc_eq_dsa.line_swap]
    exact h7.2.2.2.2.left_notMem
  have hD_AE : D ∉ line[ℝ, A, E] := by
    rw [Submission.Obl.angle_aqc_eq_dsa.line_swap]
    exact h5.2.right_notMem
  -- ## Distinctness of the points that occur in the betweenness statements
  have hCT : C ≠ T := by
    rintro rfl
    exact h7.2.1.left_notMem (right_mem_affineSpan_pair ℝ B C)
  have hDT : D ≠ T := by
    rintro rfl
    exact h7.2.2.2.1.left_notMem (left_mem_affineSpan_pair ℝ D E)
  have hQT : Q ≠ T := by rintro rfl; exact hT_AB h12
  have hQC : Q ≠ C := by rintro rfl; exact hC_AB h12
  have hST : S ≠ T := by rintro rfl; exact hT_AE h14
  have hSD : S ≠ D := by rintro rfl; exact hD_AE h14
  -- ## The coefficient `lam` of `Q - T` on `C - T`
  have hQT' : Q ∈ line[ℝ, T, C] := by
    rw [Submission.Obl.angle_aqc_eq_dsa.line_swap]
    exact h13
  obtain ⟨lam, hlam⟩ := exists_smul_vsub_of_mem_line (p₁ := T) (p₂ := C) (p := Q) hQT'
  -- ## The coefficient of `S - T` on `D - T` is `lam * t`
  have hS_eq : S -ᵥ T = (lam * t) • (D -ᵥ T) := by
    calc S -ᵥ T = φ (Q -ᵥ T) := hφQ
      _ = φ (lam • (C -ᵥ T)) := by rw [hlam]
      _ = lam • φ (C -ᵥ T) := map_smul φ lam (C -ᵥ T)
      _ = lam • (t • (D -ᵥ T)) := by rw [hφC]
      _ = (lam * t) • (D -ᵥ T) := smul_smul lam t (D -ᵥ T)
  -- ## Both points are on the corresponding lines through `T`
  have hQ_lm : Q = AffineMap.lineMap T C lam := by
    rw [AffineMap.lineMap_apply, hlam, vsub_vadd]
  have hS_lm : S = AffineMap.lineMap T D (lam * t) := by
    rw [AffineMap.lineMap_apply, ← hS_eq, vsub_vadd]
  -- ## Neither `Q` nor `S` lies on the corresponding segment
  have hnQ : ¬ Wbtw ℝ T Q C :=
    Submission.Obl.angle_aqc_eq_dsa.not_wbtw_of_sSameSide (X := A) (Y := B) h7.1 h12
  have hT_D_AE : (line[ℝ, A, E]).SSameSide T D := by
    rw [Submission.Obl.angle_aqc_eq_dsa.line_swap]
    exact h7.2.2.2.2.trans (h5.1.trans h5.2)
  have hnS : ¬ Wbtw ℝ T S D :=
    Submission.Obl.angle_aqc_eq_dsa.not_wbtw_of_sSameSide (X := A) (Y := E) hT_D_AE h14
  have hlam_not : lam ∉ Set.Icc (0 : ℝ) 1 := by
    intro hmem
    exact hnQ (by rw [hQ_lm, wbtw_lineMap_iff]; exact Or.inr hmem)
  have hmu_not : lam * t ∉ Set.Icc (0 : ℝ) 1 := by
    intro hmem
    exact hnS (by rw [hS_lm, wbtw_lineMap_iff]; exact Or.inr hmem)
  -- ## Case split on the sign of the coefficient
  rcases lt_or_ge lam 0 with hL | hL
  · -- `lam < 0`: `T` is between `C` and `Q` and between `D` and `S`
    have hmu : lam * t < 0 := mul_neg_of_neg_of_pos hL ht
    have hwQ : Wbtw ℝ Q T C := by
      have h := wbtw_smul_vadd_smul_vadd_of_nonpos_of_nonneg (x := T) (v := C -ᵥ T)
        (r₁ := lam) (r₂ := 1) (le_of_lt hL) zero_le_one
      rwa [hlam, vsub_vadd, one_smul, vsub_vadd] at h
    have hwS : Wbtw ℝ S T D := by
      have h := wbtw_smul_vadd_smul_vadd_of_nonpos_of_nonneg (x := T) (v := D -ᵥ T)
        (r₁ := lam * t) (r₂ := 1) (le_of_lt hmu) zero_le_one
      rwa [← hS_eq, vsub_vadd, one_smul, vsub_vadd] at h
    exact Or.inl ⟨⟨hwQ.symm, hCT.symm, hQT.symm⟩, ⟨hwS.symm, hDT.symm, hST.symm⟩⟩
  · -- `1 < lam`: `C` is between `T` and `Q` and `D` is between `T` and `S`
    have h1lam : 1 < lam := by
      rcases le_or_gt lam 1 with h | h
      · exact absurd (Set.mem_Icc.mpr ⟨hL, h⟩) hlam_not
      · exact h
    have hmu_pos : 0 < lam * t := mul_pos (by linarith) ht
    have hmu1 : 1 < lam * t := by
      rcases le_or_gt (lam * t) 1 with h | h
      · exact absurd (Set.mem_Icc.mpr ⟨le_of_lt hmu_pos, h⟩) hmu_not
      · exact h
    have hwQ : Wbtw ℝ T C Q := by
      have h := wbtw_smul_vadd_smul_vadd_of_nonneg_of_le (x := T) (v := C -ᵥ T)
        (r₁ := 1) (r₂ := lam) zero_le_one (le_of_lt h1lam)
      rwa [hlam, vsub_vadd, one_smul, vsub_vadd] at h
    have hwS : Wbtw ℝ T D S := by
      have h := wbtw_smul_vadd_smul_vadd_of_nonneg_of_le (x := T) (v := D -ᵥ T)
        (r₁ := 1) (r₂ := lam * t) zero_le_one (le_of_lt hmu1)
      rwa [← hS_eq, vsub_vadd, one_smul, vsub_vadd] at h
    exact Or.inr ⟨⟨hwQ, hCT, hQC.symm⟩, ⟨hwS, hDT, hSD.symm⟩⟩
