import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.angle_assembly`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.angle_assembly`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/angle_assembly/`
belong to this obligation.
-/

open scoped EuclideanGeometry RealInnerProductSpace Real
open EuclideanGeometry

namespace Submission.Obl.angle_assembly

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace Pt] [NormedAddTorsor V Pt]

/-- `K -ᵥ I = ½ • (C -ᵥ A')` when `K` is the midpoint of `A C` and `A'` is the point
reflection of `A` in `I`. -/
lemma midpoint_vsub_left_eq_half_smul {A C I K : Pt} (hK : K = midpoint ℝ A C) :
    K -ᵥ I = (2⁻¹ : ℝ) • (C -ᵥ Equiv.pointReflection I A) := by
  subst hK
  have hA' : I -ᵥ Equiv.pointReflection I A = A -ᵥ I := by
    rw [← neg_vsub_eq_vsub_rev (Equiv.pointReflection I A) I, Equiv.pointReflection_vsub_left,
      neg_vsub_eq_vsub_rev]
  rw [midpoint_vsub,
    show C -ᵥ Equiv.pointReflection I A
        = (C -ᵥ I) + (I -ᵥ Equiv.pointReflection I A) by
      rw [vsub_add_vsub_cancel],
    hA', smul_add, invOf_eq_inv, add_comm]

/-- `L -ᵥ I = ½ • (B -ᵥ A')` when `L` is the midpoint of `A B` and `A'` is the point
reflection of `A` in `I`. -/
lemma midpoint_vsub_right_eq_half_smul {A B I L : Pt} (hL : L = midpoint ℝ A B) :
    L -ᵥ I = (2⁻¹ : ℝ) • (B -ᵥ Equiv.pointReflection I A) := by
  subst hL
  have hA' : I -ᵥ Equiv.pointReflection I A = A -ᵥ I := by
    rw [← neg_vsub_eq_vsub_rev (Equiv.pointReflection I A) I, Equiv.pointReflection_vsub_left,
      neg_vsub_eq_vsub_rev]
  rw [midpoint_vsub,
    show B -ᵥ Equiv.pointReflection I A
        = (B -ᵥ I) + (I -ᵥ Equiv.pointReflection I A) by
      rw [vsub_add_vsub_cancel],
    hA', smul_add, invOf_eq_inv, add_comm]

/-- If `Y -ᵥ Q = lam • (B -ᵥ Q)` and `P -ᵥ Q = lam • (P' -ᵥ Q)`, then
`Y -ᵥ P = lam • (B -ᵥ P')`. -/
lemma vsub_eq_smul_vsub_of_vsub_eq_smul {Q B Y P P' : Pt} {lam : ℝ}
    (hY : Y -ᵥ Q = lam • (B -ᵥ Q)) (hP : P -ᵥ Q = lam • (P' -ᵥ Q)) :
    Y -ᵥ P = lam • (B -ᵥ P') := by
  rw [← vsub_sub_vsub_cancel_right Y P Q, ← vsub_sub_vsub_cancel_right B P' Q, hY, hP, smul_sub]

end Submission.Obl.angle_assembly

open Submission.Obl.angle_assembly

theorem Submission.angle_assembly : ∀ {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt] [NormedAddTorsor V Pt] [Fact (Module.finrank ℝ V = 2)] (A B C I X Y P K L Q : Pt) (ω : EuclideanGeometry.Sphere Pt) (hABC : AffineIndependent ℝ ![A, B, C]) (lam c : ℝ), (⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ Pt).incenter = I → (⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ Pt).insphere = ω → K = midpoint ℝ A C → L = midpoint ℝ A B → Q ∈ line[ℝ, B, C] → Q ∈ line[ℝ, A, I] → Sbtw ℝ B Q C → lam < 0 → Y -ᵥ Q = lam • (B -ᵥ Q) → X -ᵥ Q = lam • (C -ᵥ Q) → lam * dist Q B * dist Q C = - (dist Q I) ^ 2 → 0 < c → (Equiv.pointReflection I A) -ᵥ Q = c • (P -ᵥ Q) → dist Q (Equiv.pointReflection I A) * dist Q P = (dist Q I) ^ 2 → (Equiv.pointReflection I A) ∉ line[ℝ, B, C] → EuclideanGeometry.angle K I L + EuclideanGeometry.angle Y P X = Real.pi := by
  intro V Pt _ _ _ _ _ A B C I X Y P K L Q ω hABC lam c _hincenter _hinsphere hK hL hQBC hQAI hSbtw hlam hY hX hchord hc hA'Q hAP hA'off
  -- abbreviations
  set A' : Pt := Equiv.pointReflection I A with hA'def
  set Pstar : Pt := (lam⁻¹ • (P -ᵥ Q)) +ᵥ Q with hPstardef
  have hlam_ne : lam ≠ 0 := ne_of_lt hlam
  have hPstarQ : Pstar -ᵥ Q = lam⁻¹ • (P -ᵥ Q) := by
    rw [hPstardef, vadd_vsub]
  have hPQ : P -ᵥ Q = lam • (Pstar -ᵥ Q) := by
    rw [hPstarQ, smul_smul, mul_inv_cancel₀ hlam_ne, one_smul]
  -- basic non-degeneracies
  have hQB : Q ≠ B := hSbtw.2.1
  have hQC : Q ≠ C := hSbtw.2.2
  have hBC : B ≠ C := hSbtw.left_ne_right
  have hA'_ne_Q : A' ≠ Q := by
    intro h
    exact hA'off (by rw [h]; exact hQBC)
  -- `P*` lies on the line `Q A'`, on the ray opposite to `A'`
  have hPstar_eq : Pstar -ᵥ Q = ((lam * c)⁻¹) • (A' -ᵥ Q) := by
    rw [hPstarQ]
    have hP : P -ᵥ Q = c⁻¹ • (A' -ᵥ Q) := by
      rw [hA'Q, smul_smul, inv_mul_cancel₀ (ne_of_gt hc), one_smul]
    rw [hP, smul_smul, mul_inv_rev, mul_comm]
  have hlc_neg : lam * c < 0 := mul_neg_of_neg_of_pos hlam hc
  have hinv_neg : (lam * c)⁻¹ < 0 := inv_lt_zero'.2 hlc_neg
  -- `t = -(lam * c)⁻¹ > 0`, and `P* - Q = (-t) • (A' - Q)`
  set t : ℝ := -((lam * c)⁻¹) with ht_def
  have ht_pos : 0 < t := by rw [ht_def]; linarith
  have hPstar_t : Pstar -ᵥ Q = (-t) • (A' -ᵥ Q) := by
    rw [hPstar_eq, ht_def, neg_neg]
  have hA'Q_ne : A' -ᵥ Q ≠ 0 := vsub_ne_zero.mpr hA'_ne_Q
  have hQ_ne_Pstar : Q ≠ Pstar := by
    intro h
    have h0 : Pstar -ᵥ Q = 0 := by rw [h, vsub_self]
    rw [hPstar_t, smul_eq_zero] at h0
    rcases h0 with h0 | h0
    · exact (neg_ne_zero.mpr (ne_of_gt ht_pos)) h0
    · exact hA'Q_ne h0
  have hSbtwA' : Sbtw ℝ A' Q Pstar := by
    have hw : Wbtw ℝ A' Q Pstar := by
      have h := wbtw_smul_vadd_smul_vadd_of_nonpos_of_nonneg (x := Q) (v := A' -ᵥ Q)
        (r₁ := -t) (r₂ := 1) (by linarith : -t ≤ 0) zero_le_one
      rw [one_smul, vsub_vadd] at h
      have h' : Wbtw ℝ Pstar Q A' := by
        rwa [show (-t) • (A' -ᵥ Q) = Pstar -ᵥ Q by rw [hPstar_t], vsub_vadd] at h
      exact h'.symm
    exact ⟨hw, hA'_ne_Q.symm, hQ_ne_Pstar⟩
  have hA'QPstar_pi : ∠ A' Q Pstar = π := hSbtwA'.angle₁₂₃_eq_pi
  have hBQC_pi : ∠ B Q C = π := hSbtw.angle₁₂₃_eq_pi
  -- distance from `Q` to `P*`
  have hdistPstar : dist Q Pstar = (-lam)⁻¹ * dist Q P := by
    rw [dist_eq_norm_vsub' V Q Pstar, dist_eq_norm_vsub' V Q P, hPstarQ, norm_smul,
      Real.norm_eq_abs, abs_inv, abs_of_neg hlam]
  -- the chord product for `A'` and `P*`
  have hchord' : dist A' Q * dist Q Pstar = dist Q B * dist Q C := by
    have h2 : (dist Q I) ^ 2 = -(lam * dist Q B * dist Q C) := by linarith [hchord]
    calc dist A' Q * dist Q Pstar
        = dist Q A' * ((-lam)⁻¹ * dist Q P) := by rw [dist_comm A' Q, hdistPstar]
      _ = (-lam)⁻¹ * (dist Q A' * dist Q P) := by ring
      _ = (-lam)⁻¹ * (dist Q I) ^ 2 := by rw [hAP]
      _ = (-lam)⁻¹ * (-(lam * dist Q B * dist Q C)) := by rw [h2]
      _ = dist Q B * dist Q C := by
        have hneg : (-lam)⁻¹ = -(lam⁻¹) := inv_neg
        rw [hneg,
          show -(lam⁻¹) * -(lam * dist Q B * dist Q C)
              = (lam⁻¹ * lam) * (dist Q B * dist Q C) by ring,
          inv_mul_cancel₀ hlam_ne, one_mul]
  -- `P*` is off the line `B C`
  have hPstar_off : Pstar ∉ line[ℝ, B, C] := by
    intro hP
    have hA'_mem : A' ∈ line[ℝ, Q, Pstar] := by
      rw [← vsub_vadd A' Q, vadd_left_mem_affineSpan_pair]
      refine ⟨(-t)⁻¹, ?_⟩
      rw [hPstar_t, smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr (ne_of_gt ht_pos)), one_smul]
    exact hA'off (affineSpan_pair_le_of_mem_of_mem hQBC hP hA'_mem)
  -- non-collinearity of the two pairs of triangles
  have hnotcol1 : ¬ Collinear ℝ ({A', Q, B} : Set Pt) := by
    intro hcol
    have hmem : A' ∈ line[ℝ, Q, B] :=
      hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hQB
    exact hA'off (affineSpan_pair_le_of_mem_of_mem hQBC (left_mem_affineSpan_pair ℝ B C) hmem)
  have hnotcol1' : ¬ Collinear ℝ ({C, Q, Pstar} : Set Pt) := by
    intro hcol
    have hmem : Pstar ∈ line[ℝ, Q, C] :=
      hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hQC
    exact hPstar_off
      (affineSpan_pair_le_of_mem_of_mem hQBC (right_mem_affineSpan_pair ℝ B C) hmem)
  have hnotcol2 : ¬ Collinear ℝ ({A', Q, C} : Set Pt) := by
    intro hcol
    have hmem : A' ∈ line[ℝ, Q, C] :=
      hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hQC
    exact hA'off
      (affineSpan_pair_le_of_mem_of_mem hQBC (right_mem_affineSpan_pair ℝ B C) hmem)
  have hnotcol2' : ¬ Collinear ℝ ({B, Q, Pstar} : Set Pt) := by
    intro hcol
    have hmem : Pstar ∈ line[ℝ, Q, B] :=
      hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hQB
    exact hPstar_off (affineSpan_pair_le_of_mem_of_mem hQBC (left_mem_affineSpan_pair ℝ B C) hmem)
  -- vertical angles
  have hvangle1 : ∠ A' Q B = ∠ C Q Pstar := by
    rw [angle_eq_angle_of_angle_eq_pi_of_angle_eq_pi hA'QPstar_pi hBQC_pi, angle_comm]
  have hvangle2 : ∠ A' Q C = ∠ B Q Pstar := by
    rw [angle_eq_angle_of_angle_eq_pi_of_angle_eq_pi hA'QPstar_pi hSbtw.symm.angle₁₂₃_eq_pi,
      angle_comm]
  -- the two similar triangles
  have hsim1 : Similar ![A', Q, B] ![C, Q, Pstar] :=
    similar_of_side_angle_side hnotcol1 hnotcol1' hvangle1 (by rw [dist_comm C Q]; exact hchord')
  have hsim2 : Similar ![A', Q, C] ![B, Q, Pstar] :=
    similar_of_side_angle_side hnotcol2 hnotcol2' hvangle2
      (by rw [hchord', dist_comm B Q, mul_comm])
  have h5 : ∠ Q B A' = ∠ Q Pstar C := hsim1.angle_eq_all.2.1
  have h6 : ∠ Q C A' = ∠ Q Pstar B := hsim2.angle_eq_all.2.1
  -- the angle chase
  have hA'BC : ∠ A' B C = ∠ Q B A' := by
    rw [← Sbtw.angle_eq_right A' hSbtw, angle_comm A' B Q]
  have hBCA' : ∠ B C A' = ∠ Q C A' := by
    rw [angle_comm B C A', ← Sbtw.angle_eq_right A' hSbtw.symm, angle_comm A' C Q]
  have h7 : ∠ Q Pstar C = ∠ A' Pstar C := by
    rw [angle_comm Q Pstar C, Sbtw.angle_eq_right C hSbtwA'.symm, angle_comm C Pstar A']
  have h8 : ∠ Q Pstar B = ∠ A' Pstar B := by
    rw [angle_comm Q Pstar B, Sbtw.angle_eq_right B hSbtwA'.symm, angle_comm B Pstar A']
  have h9 : ∠ B Pstar Q + ∠ Q Pstar C = ∠ B Pstar C := angle_add_angle_eq_of_sbtw hSbtw
  have hBPA' : ∠ B Pstar Q = ∠ A' Pstar B := by
    rw [angle_comm B Pstar Q]; exact h8
  have hA'Pstar : ∠ A' Pstar B + ∠ A' Pstar C = ∠ B Pstar C := by
    rw [← hBPA', ← h7]; exact h9
  have hsum_eq : ∠ A' B C + ∠ B C A' = ∠ B Pstar C := by
    rw [hA'BC, hBCA', h5, h6, h7, h8, add_comm, hA'Pstar]
  have hsum1 : ∠ B C A' + ∠ C A' B + ∠ A' B C = π :=
    angle_add_angle_add_angle_eq_pi A' (Ne.symm hBC)
  have hfinal : ∠ B A' C + ∠ B Pstar C = π := by
    rw [angle_comm C A' B] at hsum1
    linarith [hsum_eq]
  -- the two angle transfers
  have hKIL : ∠ K I L = ∠ C A' B := by
    show InnerProductGeometry.angle (K -ᵥ I) (L -ᵥ I)
      = InnerProductGeometry.angle (C -ᵥ A') (B -ᵥ A')
    rw [midpoint_vsub_left_eq_half_smul hK, midpoint_vsub_right_eq_half_smul hL,
      InnerProductGeometry.angle_smul_smul (inv_ne_zero two_ne_zero)]
  have hYPX : ∠ Y P X = ∠ B Pstar C := by
    show InnerProductGeometry.angle (Y -ᵥ P) (X -ᵥ P)
      = InnerProductGeometry.angle (B -ᵥ Pstar) (C -ᵥ Pstar)
    rw [vsub_eq_smul_vsub_of_vsub_eq_smul hY hPQ,
      vsub_eq_smul_vsub_of_vsub_eq_smul hX hPQ,
      InnerProductGeometry.angle_smul_smul hlam_ne]
  rw [hKIL, hYPX, angle_comm C A' B]
  exact hfinal
