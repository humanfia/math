import Mathlib
import ChallengeDeps
import Submission.Obl.sigma_power.Sim
import Submission.Obl.order_dichotomy
import Submission.Obl.angle_aqc_eq_dsa
set_option linter.unusedVariables false

/-!
# `Submission.sigma_power`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.sigma_power`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/sigma_power/`
belong to this obligation.

The vector-level machinery (the indirect similarity `L`, its properties and `core_power`)
is in `Submission/Obl/sigma_power/Sim.lean`; this file does the point-level glue.
-/

noncomputable section
open scoped EuclideanGeometry RealInnerProductSpace
open Module
open scoped Module.Oriented.Arbitrary

namespace Submission.Obl.sigma_power

open Submission.Obl.angle_aqc_eq_dsa Submission.Obl.order_dichotomy

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
  [NormedAddTorsor V Pt] [Fact (Module.finrank ℝ V = 2)]

section Oriented
variable [Module.Oriented ℝ V (Fin 2)]

/-- If `Y ≠ T` and `X` is off the line `T Y`, then `areaForm (X -ᵥ T) (Y -ᵥ T) ≠ 0`. -/
lemma areaForm_ne_zero_of_notMem {T X Y : Pt} (hY : Y ≠ T)
    (hX : X ∉ line[ℝ, T, Y]) : ori.areaForm (X -ᵥ T) (Y -ᵥ T) ≠ 0 := by
  intro hz
  have hYT : Y -ᵥ T ≠ 0 := by rw [vsub_ne_zero]; exact hY
  obtain ⟨t, ht⟩ := areaForm_eq_zero_smul hYT hz
  apply hX
  have hXeq : X = (t • (Y -ᵥ T)) +ᵥ T := by rw [← ht, vsub_vadd]
  rw [hXeq]
  exact (vadd_left_mem_affineSpan_pair).mpr ⟨t, rfl⟩

/-- `oangle x (-x) = π` for nonzero `x`. -/
lemma oangle_neg_self_pi {x : V} (hx : x ≠ 0) : ori.oangle x (-x) = Real.pi := by
  rw [Orientation.oangle_eq_pi_iff_sameRay_neg]
  exact ⟨hx, neg_ne_zero.mpr hx, by simpa using SameRay.rfl⟩

/-- `oangle (-x) x = π` for nonzero `x`. -/
lemma oangle_neg_self_pi' {x : V} (hx : x ≠ 0) : ori.oangle (-x) x = Real.pi := by
  rw [Orientation.oangle_eq_pi_iff_sameRay_neg]
  exact ⟨neg_ne_zero.mpr hx, hx, by simpa using SameRay.rfl⟩

/-- The area form of the pairs `(B -ᵥ T, C -ᵥ T)` and `(D -ᵥ T, E -ᵥ T)` agrees, given the two
strict opposite-side hypotheses and the equality of the three side lengths. -/
lemma areaForm_eq_of_sOppSide {B C D E T : Pt}
    (hCT : (line[ℝ, C, T]).SOppSide B D)
    (hDT : (line[ℝ, D, T]).SOppSide C E)
    (hcT : C ≠ T) (hdT : D ≠ T)
    (hdot : ⟪B -ᵥ T, C -ᵥ T⟫ = ⟪D -ᵥ T, E -ᵥ T⟫)
    (hnb : ‖B -ᵥ T‖ = ‖D -ᵥ T‖) (hnc : ‖C -ᵥ T‖ = ‖E -ᵥ T‖) :
    ori.areaForm (B -ᵥ T) (C -ᵥ T) = ori.areaForm (D -ᵥ T) (E -ᵥ T) := by
  -- non-vanishing of the three area forms
  have hbc0 : ori.areaForm (B -ᵥ T) (C -ᵥ T) ≠ 0 :=
    areaForm_ne_zero_of_notMem hcT (by
      rw [Submission.Obl.angle_aqc_eq_dsa.line_swap]; exact hCT.left_notMem)
  have hdc0 : ori.areaForm (D -ᵥ T) (C -ᵥ T) ≠ 0 :=
    areaForm_ne_zero_of_notMem hcT (by
      rw [Submission.Obl.angle_aqc_eq_dsa.line_swap]; exact hCT.right_notMem)
  have hcd0 : ori.areaForm (C -ᵥ T) (D -ᵥ T) ≠ 0 := by
    rw [ori.areaForm_swap]; exact neg_ne_zero.mpr hdc0
  have hed0 : ori.areaForm (E -ᵥ T) (D -ᵥ T) ≠ 0 :=
    areaForm_ne_zero_of_notMem hdT (by
      rw [Submission.Obl.angle_aqc_eq_dsa.line_swap]; exact hDT.right_notMem)
  have hde0 : ori.areaForm (D -ᵥ T) (E -ᵥ T) ≠ 0 := by
    rw [ori.areaForm_swap]; exact neg_ne_zero.mpr hed0
  -- Step A: `areaForm b c` and `areaForm c d` have the same sign
  have hA : 0 < ori.areaForm (B -ᵥ T) (C -ᵥ T) * ori.areaForm (C -ᵥ T) (D -ᵥ T) := by
    obtain ⟨hB_notin, hD_notin, p2, hp2, hsr⟩ :=
      (AffineSubspace.sOppSide_iff_exists_left (s := line[ℝ, C, T]) (x := B) (y := D) (p₁ := C)
        (left_mem_affineSpan_pair ℝ C T)).mp hCT
    have hp2' : p2 ∈ line[ℝ, T, C] := by
      rw [Submission.Obl.angle_aqc_eq_dsa.line_swap]; exact hp2
    obtain ⟨r, hr⟩ := exists_smul_vsub_of_mem_line (p₁ := T) (p₂ := C) (p := p2) hp2'
    have hBC : B -ᵥ C = (B -ᵥ T) - (C -ᵥ T) := by rw [vsub_sub_vsub_cancel_right]
    have hp2D : p2 -ᵥ D = (p2 -ᵥ T) - (D -ᵥ T) := by rw [vsub_sub_vsub_cancel_right]
    have hBCne : B -ᵥ C ≠ 0 := by
      rw [vsub_ne_zero]; intro h; exact hB_notin (h ▸ left_mem_affineSpan_pair ℝ C T)
    have hp2Dne : p2 -ᵥ D ≠ 0 := by
      rw [vsub_ne_zero]; intro h; exact hD_notin (h ▸ hp2)
    obtain ⟨lam, hlam0, hlam⟩ := hsr.exists_nonneg_right hp2Dne
    have h1 : ori.areaForm (C -ᵥ T) (B -ᵥ C)
        = lam * ori.areaForm (C -ᵥ T) (p2 -ᵥ D) := by
      rw [hlam, map_smul, smul_eq_mul]
    have hL : ori.areaForm (C -ᵥ T) (B -ᵥ C) = -ori.areaForm (B -ᵥ T) (C -ᵥ T) := by
      rw [hBC, map_sub, ori.areaForm_apply_self, sub_zero, ori.areaForm_swap]
    have hR : ori.areaForm (C -ᵥ T) (p2 -ᵥ D) = -ori.areaForm (C -ᵥ T) (D -ᵥ T) := by
      rw [hp2D, ← hr, map_sub, map_smul, ori.areaForm_apply_self, smul_zero, zero_sub]
    rw [hL, hR] at h1
    have hlam_pos : 0 < lam := by
      rcases lt_or_eq_of_le hlam0 with h | h
      · exact h
      · exfalso
        rw [← h, zero_mul] at h1
        exact hbc0 (neg_eq_zero.mp h1)
    have hbc_eq : ori.areaForm (B -ᵥ T) (C -ᵥ T)
        = lam * ori.areaForm (C -ᵥ T) (D -ᵥ T) := by linarith
    have hsq : 0 < ori.areaForm (C -ᵥ T) (D -ᵥ T) ^ 2 := by
      have h := abs_pos.mpr hcd0
      nlinarith [sq_abs (ori.areaForm (C -ᵥ T) (D -ᵥ T))]
    rw [hbc_eq]
    have hrw : lam * ori.areaForm (C -ᵥ T) (D -ᵥ T) * ori.areaForm (C -ᵥ T) (D -ᵥ T)
        = lam * ori.areaForm (C -ᵥ T) (D -ᵥ T) ^ 2 := by ring
    rw [hrw]
    exact mul_pos hlam_pos hsq
  -- Step B: `areaForm c d` and `areaForm d e` have the same sign
  have hB : 0 < ori.areaForm (C -ᵥ T) (D -ᵥ T) * ori.areaForm (D -ᵥ T) (E -ᵥ T) := by
    obtain ⟨hC_notin, hE_notin, p2, hp2, hsr⟩ :=
      (AffineSubspace.sOppSide_iff_exists_left (s := line[ℝ, D, T]) (x := C) (y := E) (p₁ := D)
        (left_mem_affineSpan_pair ℝ D T)).mp hDT
    have hp2' : p2 ∈ line[ℝ, T, D] := by
      rw [Submission.Obl.angle_aqc_eq_dsa.line_swap]; exact hp2
    obtain ⟨r, hr⟩ := exists_smul_vsub_of_mem_line (p₁ := T) (p₂ := D) (p := p2) hp2'
    have hCD : C -ᵥ D = (C -ᵥ T) - (D -ᵥ T) := by rw [vsub_sub_vsub_cancel_right]
    have hp2E : p2 -ᵥ E = (p2 -ᵥ T) - (E -ᵥ T) := by rw [vsub_sub_vsub_cancel_right]
    have hCDne : C -ᵥ D ≠ 0 := by
      rw [vsub_ne_zero]; intro h; exact hC_notin (h ▸ left_mem_affineSpan_pair ℝ D T)
    have hp2Ene : p2 -ᵥ E ≠ 0 := by
      rw [vsub_ne_zero]; intro h; exact hE_notin (h ▸ hp2)
    obtain ⟨lam, hlam0, hlam⟩ := hsr.exists_nonneg_right hp2Ene
    have h1 : ori.areaForm (D -ᵥ T) (C -ᵥ D)
        = lam * ori.areaForm (D -ᵥ T) (p2 -ᵥ E) := by
      rw [hlam, map_smul, smul_eq_mul]
    have hL : ori.areaForm (D -ᵥ T) (C -ᵥ D) = -ori.areaForm (C -ᵥ T) (D -ᵥ T) := by
      rw [hCD, map_sub, ori.areaForm_apply_self, sub_zero, ori.areaForm_swap]
    have hR : ori.areaForm (D -ᵥ T) (p2 -ᵥ E) = -ori.areaForm (D -ᵥ T) (E -ᵥ T) := by
      rw [hp2E, ← hr, map_sub, map_smul, ori.areaForm_apply_self, smul_zero, zero_sub]
    rw [hL, hR] at h1
    have hlam_pos : 0 < lam := by
      rcases lt_or_eq_of_le hlam0 with h | h
      · exact h
      · exfalso
        rw [← h, zero_mul] at h1
        exact hcd0 (neg_eq_zero.mp h1)
    have hcd_eq : ori.areaForm (C -ᵥ T) (D -ᵥ T)
        = lam * ori.areaForm (D -ᵥ T) (E -ᵥ T) := by linarith
    have hsq : 0 < ori.areaForm (D -ᵥ T) (E -ᵥ T) ^ 2 := by
      have h := abs_pos.mpr hde0
      nlinarith [sq_abs (ori.areaForm (D -ᵥ T) (E -ᵥ T))]
    rw [hcd_eq]
    have hrw : lam * ori.areaForm (D -ᵥ T) (E -ᵥ T) * ori.areaForm (D -ᵥ T) (E -ᵥ T)
        = lam * ori.areaForm (D -ᵥ T) (E -ᵥ T) ^ 2 := by ring
    rw [hrw]
    exact mul_pos hlam_pos hsq
  -- Step C: the absolute values agree
  have habs : ori.areaForm (B -ᵥ T) (C -ᵥ T) ^ 2 = ori.areaForm (D -ᵥ T) (E -ᵥ T) ^ 2 := by
    have h1 := ori.inner_sq_add_areaForm_sq (B -ᵥ T) (C -ᵥ T)
    have h2 := ori.inner_sq_add_areaForm_sq (D -ᵥ T) (E -ᵥ T)
    rw [hdot, hnb, hnc] at h1
    linarith
  -- Step D: same sign and same absolute value
  have hprod : 0 < ori.areaForm (B -ᵥ T) (C -ᵥ T) * ori.areaForm (D -ᵥ T) (E -ᵥ T) := by
    have h1 := hA
    have h2 := hB
    have hsq : 0 < ori.areaForm (C -ᵥ T) (D -ᵥ T) ^ 2 := by
      have h := abs_pos.mpr hcd0
      nlinarith [sq_abs (ori.areaForm (C -ᵥ T) (D -ᵥ T))]
    nlinarith [h1, h2, hsq, mul_pos (mul_pos h1 h2) (inv_pos.mpr hsq)]
  have hfac : (ori.areaForm (B -ᵥ T) (C -ᵥ T) - ori.areaForm (D -ᵥ T) (E -ᵥ T))
      * (ori.areaForm (B -ᵥ T) (C -ᵥ T) + ori.areaForm (D -ᵥ T) (E -ᵥ T)) = 0 := by
    nlinarith [habs]
  rcases mul_eq_zero.mp hfac with h | h
  · linarith
  · exfalso
    have hde : ori.areaForm (D -ᵥ T) (E -ᵥ T) = -(ori.areaForm (B -ᵥ T) (C -ᵥ T)) := by linarith
    rw [hde] at hprod
    nlinarith [sq_nonneg (ori.areaForm (B -ᵥ T) (C -ᵥ T)), abs_pos.mpr hbc0]

end Oriented
end Submission.Obl.sigma_power

open Submission.Obl.sigma_power
open scoped Module.Oriented.Arbitrary

theorem Submission.sigma_power : ∀ {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt] [NormedAddTorsor V Pt] [Fact (Module.finrank ℝ V = 2)] {A B C D E T Q S : Pt}, ((line[ℝ, A, B]).SSameSide C D ∧ (line[ℝ, A, B]).SSameSide D E) → ((line[ℝ, B, C]).SSameSide D E ∧ (line[ℝ, B, C]).SSameSide E A) → ((line[ℝ, C, D]).SSameSide E A ∧ (line[ℝ, C, D]).SSameSide A B) → ((line[ℝ, D, E]).SSameSide A B ∧ (line[ℝ, D, E]).SSameSide B C) → ((line[ℝ, E, A]).SSameSide B C ∧ (line[ℝ, E, A]).SSameSide C D) → dist B C = dist D E → ((line[ℝ, A, B]).SSameSide T C ∧ (line[ℝ, B, C]).SSameSide T D ∧ (line[ℝ, C, D]).SSameSide T E ∧ (line[ℝ, D, E]).SSameSide T A ∧ (line[ℝ, E, A]).SSameSide T B) → dist T B = dist T D → dist T C = dist T E → (EuclideanGeometry.angle B T C = EuclideanGeometry.angle D T E ∧ EuclideanGeometry.angle T B C = EuclideanGeometry.angle T D E ∧ EuclideanGeometry.angle T C B = EuclideanGeometry.angle T E D) → EuclideanGeometry.angle A B T = EuclideanGeometry.angle T E A → Q ∈ line[ℝ, A, B] → Q ∈ line[ℝ, C, T] → S ∈ line[ℝ, A, E] → S ∈ line[ℝ, D, T] → (line[ℝ, A, T]).SOppSide B E → (line[ℝ, C, T]).SOppSide B D → (line[ℝ, D, T]).SOppSide C E → (dist T C * dist T Q = dist T D * dist T S ∧ ((Sbtw ℝ C T Q ∧ Sbtw ℝ D T S) ∨ (Sbtw ℝ T C Q ∧ Sbtw ℝ T D S))) := by
  intro V Pt _ _ _ _ _ A B C D E T Q S
    h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
  haveI : FiniteDimensional ℝ V := .of_fact_finrank_eq_two

  -- ## non-degeneracy facts
  have hT_AB : T ∉ line[ℝ, A, B] := h7.1.left_notMem
  have hC_AB : C ∉ line[ℝ, A, B] := h7.1.right_notMem
  have hT_AE : T ∉ line[ℝ, A, E] := by
    rw [Submission.Obl.angle_aqc_eq_dsa.line_swap]; exact h7.2.2.2.2.left_notMem
  have hD_AE : D ∉ line[ℝ, A, E] := by
    rw [Submission.Obl.angle_aqc_eq_dsa.line_swap]; exact h5.2.right_notMem
  have hT_D_AE : (line[ℝ, A, E]).SSameSide T D := by
    rw [Submission.Obl.angle_aqc_eq_dsa.line_swap]
    exact h7.2.2.2.2.trans (h5.1.trans h5.2)
  have hB_T : B ≠ T := by
    intro h; rw [h] at hT_AB; exact hT_AB (right_mem_affineSpan_pair ℝ A T)
  have hD_T : D ≠ T := by
    intro h; exact h17.right_notMem (h ▸ right_mem_affineSpan_pair ℝ C T)
  have hE_T : E ≠ T := by
    intro h; exact h18.right_notMem (h ▸ right_mem_affineSpan_pair ℝ D T)
  have hA_B : A ≠ B := by
    intro h; exact h16.left_notMem (h ▸ left_mem_affineSpan_pair ℝ A T)
  have hA_E : A ≠ E := by
    intro h; exact h16.right_notMem (h ▸ left_mem_affineSpan_pair ℝ A T)
  -- ## the hypotheses in vector form
  have hnb : ‖B -ᵥ T‖ = ‖D -ᵥ T‖ := by
    rw [← dist_eq_norm_vsub' V T B, ← dist_eq_norm_vsub' V T D]; exact h8
  have hnc : ‖C -ᵥ T‖ = ‖E -ᵥ T‖ := by
    rw [← dist_eq_norm_vsub' V T C, ← dist_eq_norm_vsub' V T E]; exact h9
  have hbcde : ‖(B -ᵥ T) - (C -ᵥ T)‖ = ‖(D -ᵥ T) - (E -ᵥ T)‖ := by
    rw [vsub_sub_vsub_cancel_right, vsub_sub_vsub_cancel_right,
      ← dist_eq_norm_vsub V B C, ← dist_eq_norm_vsub V D E]
    exact h6
  have hdot : ⟪B -ᵥ T, C -ᵥ T⟫ = ⟪D -ᵥ T, E -ᵥ T⟫ := by
    have hsq : ‖(B -ᵥ T) - (C -ᵥ T)‖ ^ 2 = ‖(D -ᵥ T) - (E -ᵥ T)‖ ^ 2 := by rw [hbcde]
    have e1 := norm_sub_sq_real (B -ᵥ T) (C -ᵥ T)
    have e2 := norm_sub_sq_real (D -ᵥ T) (E -ᵥ T)
    have hnb2 : ‖B -ᵥ T‖ ^ 2 = ‖D -ᵥ T‖ ^ 2 := by rw [hnb]
    have hnc2 : ‖C -ᵥ T‖ ^ 2 = ‖E -ᵥ T‖ ^ 2 := by rw [hnc]
    nlinarith
  -- ## the two nonzero vectors and the area-form equality
  have hb0 : B -ᵥ T ≠ 0 := by rw [vsub_ne_zero]; exact hB_T
  have hd0 : D -ᵥ T ≠ 0 := by rw [vsub_ne_zero]; exact hD_T
  -- ## the directed angle at `B` and at `E`
  have hangpt : EuclideanGeometry.oangle A B T = EuclideanGeometry.oangle T E A := by
    have hsgn : (EuclideanGeometry.oangle A B T).sign = (EuclideanGeometry.oangle T E A).sign := by
      have hneg := AffineSubspace.SOppSide.oangle_sign_eq_neg (s := line[ℝ, A, T])
        (p₁ := A) (p₂ := T) (p₃ := B) (p₄ := E) (left_mem_affineSpan_pair ℝ A T)
        (right_mem_affineSpan_pair ℝ A T) h16
      rw [EuclideanGeometry.oangle_rev A E T, Real.Angle.sign_neg, hneg, neg_neg]
    exact EuclideanGeometry.oangle_eq_of_angle_eq_of_sign_eq h11 hsgn
  have hang : ori.oangle ((A -ᵥ T) - (B -ᵥ T)) (-(B -ᵥ T))
      = ori.oangle (-(E -ᵥ T)) ((A -ᵥ T) - (E -ᵥ T)) := by
    have h := hangpt
    simp only [EuclideanGeometry.oangle] at h
    have hAB : A -ᵥ B = (A -ᵥ T) - (B -ᵥ T) := by rw [vsub_sub_vsub_cancel_right]
    have hTB : T -ᵥ B = -(B -ᵥ T) := by rw [neg_vsub_eq_vsub_rev]
    have hTE : T -ᵥ E = -(E -ᵥ T) := by rw [neg_vsub_eq_vsub_rev]
    have hAE : A -ᵥ E = (A -ᵥ T) - (E -ᵥ T) := by rw [vsub_sub_vsub_cancel_right]
    rwa [hAB, hTB, hTE, hAE] at h
  -- ## the parametrisations
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam • (B -ᵥ A) = Q -ᵥ A :=
    Submission.Obl.order_dichotomy.exists_smul_vsub_of_mem_line h12
  have hq1 : ∃ lam : ℝ, Q -ᵥ T = (A -ᵥ T) + lam • ((B -ᵥ T) - (A -ᵥ T)) := by
    refine ⟨lam, ?_⟩
    have hBA : B -ᵥ A = (B -ᵥ T) - (A -ᵥ T) := by rw [vsub_sub_vsub_cancel_right]
    rw [← vsub_add_vsub_cancel Q A T, ← hBA, ← hlam]; abel
  obtain ⟨μ, hμ_eq⟩ : ∃ μ : ℝ, μ • (C -ᵥ T) = Q -ᵥ T := by
    have hQT : Q ∈ line[ℝ, T, C] := by
      rw [Submission.Obl.angle_aqc_eq_dsa.line_swap]; exact h13
    exact Submission.Obl.order_dichotomy.exists_smul_vsub_of_mem_line hQT
  have hc0 : C -ᵥ T ≠ 0 := by
    intro hz
    have hQT : Q = T := by
      rw [hz, smul_zero] at hμ_eq
      exact vsub_eq_zero_iff_eq.mp hμ_eq.symm
    exact hT_AB (hQT ▸ h12)
  have hC_T : C ≠ T := by rw [← vsub_ne_zero]; exact hc0
  have hzero0 : ori.areaForm (B -ᵥ T) (C -ᵥ T) ≠ 0 :=
    areaForm_ne_zero_of_notMem hC_T (by
      rw [Submission.Obl.angle_aqc_eq_dsa.line_swap]; exact h17.left_notMem)
  have harea : ori.areaForm (B -ᵥ T) (C -ᵥ T) = ori.areaForm (D -ᵥ T) (E -ᵥ T) :=
    areaForm_eq_of_sOppSide h17 h18 hC_T hD_T hdot hnb hnc
  obtain ⟨nu, hnu⟩ : ∃ nu : ℝ, nu • (E -ᵥ A) = S -ᵥ A :=
    Submission.Obl.order_dichotomy.exists_smul_vsub_of_mem_line h14
  have hs1 : ∃ nu : ℝ, S -ᵥ T = (A -ᵥ T) + nu • ((E -ᵥ T) - (A -ᵥ T)) := by
    refine ⟨nu, ?_⟩
    have hEA : E -ᵥ A = (E -ᵥ T) - (A -ᵥ T) := by rw [vsub_sub_vsub_cancel_right]
    rw [← vsub_add_vsub_cancel S A T, ← hEA, ← hnu]; abel
  obtain ⟨ρ, hρ_eq⟩ : ∃ ρ : ℝ, ρ • (D -ᵥ T) = S -ᵥ T := by
    have hST : S ∈ line[ℝ, T, D] := by
      rw [Submission.Obl.angle_aqc_eq_dsa.line_swap]; exact h15
    exact Submission.Obl.order_dichotomy.exists_smul_vsub_of_mem_line hST
  -- ## `T` is not on `line(A,E)`
  have h0 : ∀ ν : ℝ, (A -ᵥ T) ≠ ν • ((E -ᵥ T) - (A -ᵥ T)) := by
    intro ν hν
    apply hT_AE
    have hEA : (E -ᵥ T) - (A -ᵥ T) = E -ᵥ A := by rw [vsub_sub_vsub_cancel_right]
    rw [hEA] at hν
    have hTeq : ((-ν) • (E -ᵥ A)) +ᵥ A = T := by
      rw [neg_smul, ← hν, neg_vsub_eq_vsub_rev, vsub_vadd]
    rw [← hTeq]
    exact (vadd_left_mem_affineSpan_pair).mpr ⟨-ν, rfl⟩
  -- ## the core vector lemma gives the power relation
  have hcore : ‖C -ᵥ T‖ * ‖Q -ᵥ T‖ = ‖D -ᵥ T‖ * ‖S -ᵥ T‖ ∧ ρ = μ * (‖C -ᵥ T‖ / ‖B -ᵥ T‖) ^ 2 :=
    core_power (k := ‖C -ᵥ T‖ / ‖B -ᵥ T‖)
      (a := A -ᵥ T) (b := B -ᵥ T) (c := C -ᵥ T) (d := D -ᵥ T) (e := E -ᵥ T)
      (q := Q -ᵥ T) (s := S -ᵥ T) (μ := μ) (ρ := ρ)
      hb0 hc0 hzero0 hnb.symm hnc.symm hdot harea rfl hang
      (by rw [← sub_ne_zero, vsub_sub_vsub_cancel_right, vsub_ne_zero]; exact hA_B)
      (by rw [← sub_ne_zero, vsub_sub_vsub_cancel_right, vsub_ne_zero]; exact hA_E)
      hq1 hμ_eq.symm hs1 hρ_eq.symm h0
  have hpow : dist T C * dist T Q = dist T D * dist T S := by
    rw [dist_eq_norm_vsub' V T C, dist_eq_norm_vsub' V T Q, dist_eq_norm_vsub' V T D,
      dist_eq_norm_vsub' V T S]
    exact hcore.1
  have hρrel : ρ = μ * (‖C -ᵥ T‖ / ‖B -ᵥ T‖) ^ 2 := hcore.2
  have hk2pos : (0:ℝ) < (‖C -ᵥ T‖ / ‖B -ᵥ T‖) ^ 2 := by
    have h1 : (0:ℝ) < ‖C -ᵥ T‖ := norm_pos_iff.mpr hc0
    have h2 : (0:ℝ) < ‖B -ᵥ T‖ := norm_pos_iff.mpr hb0
    positivity
  -- ## the order alternative
  have hμsign : μ < 0 ∨ 1 < μ := by
    have hnQ : ¬ Wbtw ℝ T Q C := Submission.Obl.angle_aqc_eq_dsa.not_wbtw_of_sSameSide (X := A) (Y := B) h7.1 h12
    by_contra hc
    rw [not_or] at hc
    apply hnQ
    rw [Wbtw, affineSegment]
    exact ⟨μ, ⟨not_lt.mp hc.1, not_lt.mp hc.2⟩, by
      rw [AffineMap.lineMap_apply, hμ_eq, vsub_vadd]⟩
  have hρsign : ρ < 0 ∨ 1 < ρ := by
    have hnS : ¬ Wbtw ℝ T S D := Submission.Obl.angle_aqc_eq_dsa.not_wbtw_of_sSameSide (X := A) (Y := E) hT_D_AE h14
    by_contra hc
    rw [not_or] at hc
    apply hnS
    rw [Wbtw, affineSegment]
    exact ⟨ρ, ⟨not_lt.mp hc.1, not_lt.mp hc.2⟩, by
      rw [AffineMap.lineMap_apply, hρ_eq, vsub_vadd]⟩
  refine ⟨hpow, ?_⟩
  rcases hμsign with hlt | hgt
  · left
    refine ⟨?_, ?_⟩
    · rw [← EuclideanGeometry.oangle_eq_pi_iff_sbtw]
      change ori.oangle (C -ᵥ T) (Q -ᵥ T) = (Real.pi : Real.Angle)
      rw [← hμ_eq, Orientation.oangle_smul_right_of_neg ori (C -ᵥ T) (C -ᵥ T) hlt]
      exact oangle_neg_self_pi hc0
    · rw [← EuclideanGeometry.oangle_eq_pi_iff_sbtw]
      change ori.oangle (D -ᵥ T) (S -ᵥ T) = (Real.pi : Real.Angle)
      rw [← hρ_eq, Orientation.oangle_smul_right_of_neg ori (D -ᵥ T) (D -ᵥ T) (by
        rw [hρrel]; exact mul_neg_of_neg_of_pos hlt hk2pos)]
      exact oangle_neg_self_pi hd0
  · right
    refine ⟨?_, ?_⟩
    · rw [← EuclideanGeometry.oangle_eq_pi_iff_sbtw]
      change ori.oangle (T -ᵥ C) (Q -ᵥ C) = (Real.pi : Real.Angle)
      have hqc : Q -ᵥ C = (μ - 1) • (C -ᵥ T) := by
        have h1 : Q -ᵥ C = (Q -ᵥ T) - (C -ᵥ T) := by rw [vsub_sub_vsub_cancel_right]
        rw [h1, ← hμ_eq, sub_smul, one_smul]
      have hTC : T -ᵥ C = -(C -ᵥ T) := by rw [neg_vsub_eq_vsub_rev]
      rw [hqc, hTC, Orientation.oangle_smul_right_of_pos ori (-(C -ᵥ T)) (C -ᵥ T) (by linarith)]
      exact oangle_neg_self_pi' hc0
    · rw [← EuclideanGeometry.oangle_eq_pi_iff_sbtw]
      change ori.oangle (T -ᵥ D) (S -ᵥ D) = (Real.pi : Real.Angle)
      have hρpos : 0 < ρ := by rw [hρrel]; exact mul_pos (by linarith) hk2pos
      have hρ1 : 1 < ρ := by
        rcases hρsign with h | h
        · linarith
        · exact h
      have hsd : S -ᵥ D = (ρ - 1) • (D -ᵥ T) := by
        have h1 : S -ᵥ D = (S -ᵥ T) - (D -ᵥ T) := by rw [vsub_sub_vsub_cancel_right]
        rw [h1, ← hρ_eq, sub_smul, one_smul]
      have hTD : T -ᵥ D = -(D -ᵥ T) := by rw [neg_vsub_eq_vsub_rev]
      rw [hsd, hTD, Orientation.oangle_smul_right_of_pos ori (-(D -ᵥ T)) (D -ᵥ T) (by linarith)]
      exact oangle_neg_self_pi' hd0
