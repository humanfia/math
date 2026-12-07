import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

/-!
# `Submission.bisector_point_on_BS`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.bisector_point_on_BS`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/bisector_point_on_BS/`
belong to this obligation.
-/

open scoped Affine EuclideanGeometry Real InnerProductSpace
open Module EuclideanGeometry

namespace Submission.Obl.bisector_point_on_BS

noncomputable section

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
  [NormedAddTorsor V Pt] [Fact (Module.finrank ℝ V = 2)] [Module.Oriented ℝ V (Fin 2)]

lemma sign_inner_eq_sign_cos_oangle {o : Orientation ℝ V (Fin 2)} {x y : V} (hx : x ≠ 0)
    (hy : y ≠ 0) :
    SignType.sign (inner ℝ x y) = SignType.sign (Real.Angle.cos (o.oangle x y)) := by
  have hnorm : (0:ℝ) < ‖x‖ * ‖y‖ := by positivity
  have hmul : Real.Angle.cos (o.oangle x y) * (‖x‖ * ‖y‖) = inner ℝ x y := by
    rw [o.cos_oangle_eq_inner_div_norm_mul_norm hx hy, div_mul_cancel₀ _ hnorm.ne']
  have h1 : SignType.sign (inner ℝ x y) =
      SignType.sign (Real.Angle.cos (o.oangle x y) * (‖x‖ * ‖y‖)) := by rw [hmul]
  rw [h1, sign_mul, show SignType.sign (‖x‖ * ‖y‖) = 1 from by
    rw [sign_eq_one_iff]; exact hnorm, mul_one]

lemma oangle_sign_eq_sign_inner {o : Orientation ℝ V (Fin 2)} {w s : V}
    (hw : w ≠ 0) (hs : s ≠ 0) (hws : inner ℝ w s = 0) {v : V} (hv : v ≠ 0) :
    (o.oangle w v).sign = (o.oangle w s).sign * SignType.sign (inner ℝ s v) := by
  rw [← o.oangle_add hw hs hv]
  have hang : InnerProductGeometry.angle w s = π / 2 := by
    rw [← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]; exact hws
  have hα : o.oangle w s = (π / 2 : ℝ) ∨ o.oangle w s = (-π / 2 : ℝ) := by
    rcases o.oangle_eq_angle_or_eq_neg_angle hw hs with h | h
    · exact Or.inl (by rw [h, hang])
    · refine Or.inr ?_
      rw [h, hang]
      have hneg : (-π / 2 : ℝ) = -(π / 2) := by ring
      rw [hneg, Real.Angle.coe_neg]
  have hcos : SignType.sign (Real.Angle.cos (o.oangle s v)) = SignType.sign (inner ℝ s v) :=
    (sign_inner_eq_sign_cos_oangle (o := o) hs hv).symm
  have hsinpi : Real.sin (π / 2 : ℝ) = 1 := Real.sin_pi_div_two
  have hcospi : Real.cos (π / 2 : ℝ) = 0 := Real.cos_pi_div_two
  have hsinneg : Real.sin (-π / 2 : ℝ) = -1 := by
    rw [neg_div, Real.sin_neg, Real.sin_pi_div_two]
  have hcosneg : Real.cos (-π / 2 : ℝ) = 0 := by
    rw [neg_div, Real.cos_neg, Real.cos_pi_div_two]
  rcases hα with hα | hα
  · rw [hα, Real.Angle.sign_coe_pi_div_two, one_mul]
    change SignType.sign (Real.Angle.sin ((π / 2 : ℝ) + o.oangle s v)) = _
    rw [Real.Angle.sin_add]
    simp only [Real.Angle.sin_coe, Real.Angle.cos_coe, hsinpi, hcospi, one_mul, zero_mul,
      add_zero]
    exact hcos
  · rw [hα, Real.Angle.sign_coe_neg_pi_div_two, neg_one_mul]
    change SignType.sign (Real.Angle.sin ((-π / 2 : ℝ) + o.oangle s v)) = _
    rw [Real.Angle.sin_add]
    simp only [Real.Angle.sin_coe, Real.Angle.cos_coe, hsinneg, hcosneg, neg_one_mul, zero_mul,
      add_zero]
    rw [Left.sign_neg]
    exact congrArg Neg.neg hcos

lemma oangle_sign_eq_one_or_neg_one_of_inner_eq_zero {o : Orientation ℝ V (Fin 2)} {w s : V}
    (hw : w ≠ 0) (hs : s ≠ 0) (hws : inner ℝ w s = 0) :
    (o.oangle w s).sign = 1 ∨ (o.oangle w s).sign = -1 := by
  have hang : InnerProductGeometry.angle w s = π / 2 := by
    rw [← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]; exact hws
  rcases o.oangle_eq_angle_or_eq_neg_angle hw hs with h | h
  · left
    rw [h, hang]
    exact Real.Angle.sign_coe_pi_div_two
  · right
    rw [h, hang]
    rw [Real.Angle.sign_neg, Real.Angle.sign_coe_pi_div_two]



lemma inner_sub_norm_sq (a b : V) (h : ‖a‖ = ‖b‖) :
    inner ℝ a b - ‖b‖^2 = -(‖b - a‖^2)/2 := by
  have hsq := norm_sub_sq_real b a
  have h1 : ‖b‖^2 = ‖a‖^2 := by rw [h]
  rw [← real_inner_comm a b]
  linarith

lemma phiM_aux (b s : V) :
    inner ℝ (-s) (b + s) - (‖b‖^2 + inner ℝ b s) = -‖b + s‖^2 := by
  rw [inner_neg_left, inner_add_right, real_inner_self_eq_norm_sq, norm_add_sq_real]
  rw [real_inner_comm s b]
  ring

lemma inner_pair_identity_one (a b s : V) (hab : ‖a‖ = ‖b‖) (has : ‖a‖ = ‖s‖) :
    inner ℝ (b - a) (-s - a) = (inner ℝ a s - inner ℝ b s) + ‖b - a‖^2 / 2 := by
  have h1 : ‖b - a‖ ^ 2 = ‖b‖ ^ 2 - 2 * inner ℝ b a + ‖a‖ ^ 2 := norm_sub_sq_real b a
  have h2 : ‖b‖ ^ 2 = ‖a‖ ^ 2 := by rw [hab]
  simp only [inner_sub_left, inner_sub_right, inner_neg_right, inner_add_right,
    real_inner_self_eq_norm_sq]
  linarith

lemma inner_pair_identity_two (a c s : V) (hac : ‖a‖ = ‖c‖) (has : ‖a‖ = ‖s‖) :
    inner ℝ (-s - a) (c - a) = (inner ℝ a s - inner ℝ c s) + ‖c - a‖^2 / 2 := by
  have h1 : ‖c - a‖ ^ 2 = ‖c‖ ^ 2 - 2 * inner ℝ c a + ‖a‖ ^ 2 := norm_sub_sq_real c a
  have h2 : ‖c‖ ^ 2 = ‖a‖ ^ 2 := by rw [hac]
  simp only [inner_sub_left, inner_sub_right, inner_neg_left, inner_add_left,
    real_inner_self_eq_norm_sq]
  rw [← real_inner_comm c s, ← real_inner_comm a s, ← real_inner_comm a c]
  linarith

end

end Submission.Obl.bisector_point_on_BS

open Submission.Obl.bisector_point_on_BS

theorem Submission.bisector_point_on_BS : ∀ (V : Type*) (Pt : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt] [NormedAddTorsor V Pt] [Fact (Module.finrank ℝ V = 2)] [Module.Oriented ℝ V (Fin 2)] (A B C D E L S P : Pt) (Ω ω : EuclideanGeometry.Sphere Pt) (perp_A_BC prll_D_BC : AffineSubspace ℝ Pt) (h_ABC : AffineIndependent ℝ ![A, B, C]) (h_acute_ABC : (⟨![A, B, C], h_ABC⟩ : Affine.Triangle ℝ Pt).AcuteAngled) (h_AB_lt_BC : dist A B < dist A C) (h_Ω : {A, B, C} ⊆ (Ω : Set Pt)) (h_S_Ω : dist S C = dist S B ∧ S ∈ (Ω : Set Pt)) (h_S_A : (EuclideanGeometry.oangle C B S).sign = (EuclideanGeometry.oangle C B A).sign) (h_perp_A_BC : perp_A_BC.direction ⟂ line[ℝ, B, C].direction ∧ A ∈ perp_A_BC) (h_D : D ∈ (perp_A_BC : Set Pt) ∩ line[ℝ, B, S]) (h_E : E ∈ (perp_A_BC : Set Pt) ∩ (Ω : Set Pt)) (h_E_ne_A : E ≠ A) (h_prll_D_BC : D ∈ prll_D_BC ∧ AffineSubspace.Parallel prll_D_BC line[ℝ, B, C]) (h_L : L ∈ (prll_D_BC : Set Pt) ∩ line[ℝ, B, E]) (h_ω : {B, D, L} ⊆ (ω : Set Pt)) (h_P : P ∈ (ω : Set Pt) ∩ (Ω : Set Pt)) (h_P_ne_B : P ≠ B), ∃ Y : Pt, Y ∈ line[ℝ, B, S] ∧ EuclideanGeometry.angle B A Y = EuclideanGeometry.angle Y A C ∧ EuclideanGeometry.angle B A Y < Real.pi / 2 := by

  intro V Pt _ _ _ _ _ _ A B C D E L S P Ω ω perp_A_BC prll_D_BC h_ABC h_acute_ABC h_AB_lt_BC
    h_Ω h_S_Ω h_S_A h_perp_A_BC h_D h_E h_E_ne_A h_prll_D_BC h_L h_ω h_P h_P_ne_B
  -- membership
  have hAΩ : A ∈ Ω := h_Ω (by simp)
  have hBΩ : B ∈ Ω := h_Ω (by simp)
  have hCΩ : C ∈ Ω := h_Ω (by simp)
  have hSΩ : S ∈ Ω := h_S_Ω.2
  -- distinctness
  have hAB : A ≠ B := by
    intro h
    have h' : (![A, B, C] : Fin 3 → Pt) 0 = ![A, B, C] 1 := by simpa using h
    exact (by decide : (0 : Fin 3) ≠ 1) (h_ABC.injective h')
  have hAC : A ≠ C := by
    intro h
    have h' : (![A, B, C] : Fin 3 → Pt) 0 = ![A, B, C] 2 := by simpa using h
    exact (by decide : (0 : Fin 3) ≠ 2) (h_ABC.injective h')
  have hBC : B ≠ C := by
    intro h
    have h' : (![A, B, C] : Fin 3 → Pt) 1 = ![A, B, C] 2 := by simpa using h
    exact (by decide : (1 : Fin 3) ≠ 2) (h_ABC.injective h')
  have hSA : S ≠ A := by
    intro h
    have h1 : dist S C = dist S B := h_S_Ω.1
    rw [h] at h1
    linarith [h_AB_lt_BC]
  have hSB : S ≠ B := by
    intro h
    have h1 : dist S C = dist S B := h_S_Ω.1
    rw [h] at h1
    have h2 : dist B C = 0 := by simpa using h1
    exact hBC (dist_eq_zero.mp h2)
  have hSC : S ≠ C := by
    intro h
    have h1 : dist S C = dist S B := h_S_Ω.1
    rw [h] at h1
    have h2 : dist C B = 0 := by simpa using h1.symm
    exact hBC (dist_eq_zero.mp h2).symm
  -- center and vectors
  set O : Pt := Ω.center with hO
  set a : V := A -ᵥ O with ha
  set b : V := B -ᵥ O with hb
  set c : V := C -ᵥ O with hc
  set s : V := S -ᵥ O with hs
  have haR : ‖a‖ = Ω.radius := by
    have h := mem_sphere.mp hAΩ
    rw [← hO, dist_eq_norm_vsub V A O, ← ha] at h
    exact h
  have hbR : ‖b‖ = Ω.radius := by
    have h := mem_sphere.mp hBΩ
    rw [← hO, dist_eq_norm_vsub V B O, ← hb] at h
    exact h
  have hcR : ‖c‖ = Ω.radius := by
    have h := mem_sphere.mp hCΩ
    rw [← hO, dist_eq_norm_vsub V C O, ← hc] at h
    exact h
  have hsR : ‖s‖ = Ω.radius := by
    have h := mem_sphere.mp hSΩ
    rw [← hO, dist_eq_norm_vsub V S O, ← hs] at h
    exact h
  -- equidistance
  have hbs : inner ℝ b s = inner ℝ c s := by
    have hnorm : ‖s - c‖ = ‖s - b‖ := by
      have h := h_S_Ω.1
      rw [dist_eq_norm_vsub V S C, dist_eq_norm_vsub V S B] at h
      have h1 : s - c = S -ᵥ C := by rw [hs, hc, vsub_sub_vsub_cancel_right]
      have h2 : s - b = S -ᵥ B := by rw [hs, hb, vsub_sub_vsub_cancel_right]
      rwa [h1, h2]
    have h2 : ‖s - c‖^2 = ‖s - b‖^2 := by rw [hnorm]
    rw [norm_sub_sq_real, norm_sub_sq_real] at h2
    have hbc : ‖b‖^2 = ‖c‖^2 := by rw [hbR, hcR]
    rw [hbc] at h2
    have hsbc : inner ℝ s b = inner ℝ s c := by linarith
    rw [← real_inner_comm b s, ← real_inner_comm c s]
    exact hsbc
  -- nonzero vectors
  have hs0 : s ≠ 0 := by
    intro h
    have hSO : S = O := by
      have : S -ᵥ O = 0 := by rw [← hs]; exact h
      exact vsub_eq_zero_iff_eq.mp this
    have h2 : dist S O = Ω.radius := by
      have := mem_sphere.mp hSΩ
      rwa [← hO] at this
    rw [hSO, dist_self] at h2
    have hA : A = O := by
      have h1 : dist A O = Ω.radius := by
        have := mem_sphere.mp hAΩ
        rwa [← hO] at this
      rw [← h2, dist_eq_zero] at h1
      exact h1
    exact hSA (hSO.trans hA.symm)
  have hw : c - b ≠ 0 := by
    rw [sub_ne_zero]
    intro hcb
    apply hBC
    have h' : C -ᵥ O = B -ᵥ O := by rw [← hc, ← hb]; exact hcb
    exact vsub_left_cancel h'.symm
  have hsb0 : s - b ≠ 0 := by
    have h : s - b = S -ᵥ B := by rw [hs, hb, vsub_sub_vsub_cancel_right]
    rw [h]
    exact vsub_ne_zero.mpr hSB
  have hab0 : a - b ≠ 0 := by
    have h : a - b = A -ᵥ B := by rw [ha, hb, vsub_sub_vsub_cancel_right]
    rw [h]
    exact vsub_ne_zero.mpr hAB
  -- orthogonality
  have hws : inner ℝ (c - b) s = 0 := by
    rw [inner_sub_left, hbs, sub_self]
  -- unfold the sign hypothesis
  have hS_A' : ((Module.Oriented.positiveOrientation).oangle (c - b) (s - b)).sign = ((Module.Oriented.positiveOrientation).oangle (c - b) (a - b)).sign := by
    have h := h_S_A
    rw [EuclideanGeometry.oangle, EuclideanGeometry.oangle] at h
    have h1 : c - b = C -ᵥ B := by rw [hc, hb, vsub_sub_vsub_cancel_right]
    have h2 : s - b = S -ᵥ B := by rw [hs, hb, vsub_sub_vsub_cancel_right]
    have h3 : a - b = A -ᵥ B := by rw [ha, hb, vsub_sub_vsub_cancel_right]
    rwa [← h1, ← h2, ← h3] at h
  -- sign identities
  have hsign1 : ((Module.Oriented.positiveOrientation).oangle (c - b) (s - b)).sign =
      ((Module.Oriented.positiveOrientation).oangle (c - b) s).sign * SignType.sign (inner ℝ s (s - b)) :=
    oangle_sign_eq_sign_inner hw hs0 hws hsb0
  have hsign2 : ((Module.Oriented.positiveOrientation).oangle (c - b) (a - b)).sign =
      ((Module.Oriented.positiveOrientation).oangle (c - b) s).sign * SignType.sign (inner ℝ s (a - b)) :=
    oangle_sign_eq_sign_inner hw hs0 hws hab0
  have hsig : SignType.sign (inner ℝ s (s - b)) = SignType.sign (inner ℝ s (a - b)) := by
    have hEq := hS_A'
    rw [hsign1, hsign2] at hEq
    rcases oangle_sign_eq_one_or_neg_one_of_inner_eq_zero hw hs0 hws with h | h
    · rw [h, one_mul, one_mul] at hEq
      exact hEq
    · rw [h] at hEq
      simpa using hEq
  -- the inner product with s - b is positive
  have hsbsq : 2 * inner ℝ s (s - b) = ‖s - b‖^2 := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq]
    have hsq := norm_sub_sq_real s b
    have hb' : ‖b‖^2 = ‖s‖^2 := by rw [hbR, hsR]
    linarith
  have hin1 : 0 < inner ℝ s (s - b) := by
    have hpos : 0 < ‖s - b‖^2 := by
      rw [pow_two]
      exact mul_pos (norm_pos_iff.mpr hsb0) (norm_pos_iff.mpr hsb0)
    nlinarith [hsbsq, hpos]
  have hin2 : 0 < inner ℝ s (a - b) := by
    have h1 : SignType.sign (inner ℝ s (s - b)) = 1 := sign_eq_one_iff.mpr hin1
    have h2 : SignType.sign (inner ℝ s (a - b)) = 1 := by rw [← hsig, h1]
    exact sign_eq_one_iff.mp h2
  -- gamma > 0
  have hgamma : 0 < inner ℝ a s - inner ℝ b s := by
    have hEq : inner ℝ s (a - b) = inner ℝ a s - inner ℝ b s := by
      rw [inner_sub_right, real_inner_comm s a, real_inner_comm s b]
    rw [← hEq]
    exact hin2
  -- ===== the antipode M of S =====
  set M : Pt := (O -ᵥ S) +ᵥ O with hM
  have hMO : M -ᵥ O = -s := by
    rw [hM, vadd_vsub]
    rw [← neg_vsub_eq_vsub_rev S O, ← hs]
  have hMΩ : M ∈ Ω := by
    rw [mem_sphere]
    rw [← hO, dist_eq_norm_vsub V M O, hMO, norm_neg, hsR]
  have hMBvec : M -ᵥ B = -(s + b) := by
    rw [← vsub_sub_vsub_cancel_right M B O, hMO, hb]
    abel
  have hMCvec : M -ᵥ C = -(s + c) := by
    rw [← vsub_sub_vsub_cancel_right M C O, hMO, hc]
    abel
  have hMdist : dist M B = dist M C := by
    rw [dist_eq_norm_vsub V M B, dist_eq_norm_vsub V M C, hMBvec, hMCvec, norm_neg, norm_neg]
    have h1 : ‖s + b‖^2 = ‖s + c‖^2 := by
      rw [norm_add_sq_real, norm_add_sq_real]
      have hsb : inner ℝ s b = inner ℝ s c := by
        rw [real_inner_comm b s, real_inner_comm c s]; exact hbs
      rw [hsb, hbR, hcR, hsR]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1
  have hAM : A ≠ M := by
    intro h
    have h1 : dist A B = dist A C := by
      rw [h]; exact hMdist
    linarith [h_AB_lt_BC]
  have hBM : B ≠ M := by
    intro h
    have h1 := hMdist
    rw [h, dist_self] at h1
    have h2 : M = C := dist_eq_zero.mp h1.symm
    exact hBC (h.trans h2)
  have hCM : C ≠ M := by
    intro h
    have h1 := hMdist
    rw [h, dist_self] at h1
    have h2 : M = B := dist_eq_zero.mp h1
    exact hBC (h.trans h2).symm
  -- ===== angle bisector modulo pi =====
  have h2a : (2:ℤ) • EuclideanGeometry.oangle B A M = (2:ℤ) • EuclideanGeometry.oangle B C M :=
    Sphere.two_zsmul_oangle_eq hBΩ hAΩ hCΩ hMΩ hAB hAM hBC.symm hCM
  have h2b : (2:ℤ) • EuclideanGeometry.oangle M A C = (2:ℤ) • EuclideanGeometry.oangle M B C :=
    Sphere.two_zsmul_oangle_eq hMΩ hAΩ hBΩ hCΩ hAM hAC hBM hBC
  have h2c : EuclideanGeometry.oangle M B C = EuclideanGeometry.oangle B C M :=
    oangle_eq_oangle_of_dist_eq hMdist
  have h2 : (2:ℤ) • EuclideanGeometry.oangle B A M = (2:ℤ) • EuclideanGeometry.oangle M A C := by
    rw [h2a, ← h2c]
    exact h2b.symm
  -- ===== the vector identities =====
  have hBAvec : B -ᵥ A = b - a := by
    rw [← vsub_sub_vsub_cancel_right B A O, hb, ha]
  have hMAvec : M -ᵥ A = -s - a := by
    rw [← vsub_sub_vsub_cancel_right M A O, hMO, ha]
  have hCAvec : C -ᵥ A = c - a := by
    rw [← vsub_sub_vsub_cancel_right C A O, hc, ha]
  have hP_id : inner ℝ (B -ᵥ A) (M -ᵥ A) =
      (inner ℝ a s - inner ℝ b s) + ‖B -ᵥ A‖^2 / 2 := by
    rw [hBAvec, hMAvec]
    have h1 := inner_pair_identity_one a b s (by rw [haR, hbR]) (by rw [haR, hsR])
    rw [h1, ← hBAvec]
  have hQ_id : inner ℝ (M -ᵥ A) (C -ᵥ A) =
      (inner ℝ a s - inner ℝ b s) + ‖C -ᵥ A‖^2 / 2 := by
    rw [hMAvec, hCAvec]
    have h1 := inner_pair_identity_two a c s (by rw [haR, hcR]) (by rw [haR, hsR])
    rw [h1, ← hCAvec, ← hbs]
  -- positivity (from gamma > 0)
  have hPpos : 0 < inner ℝ (B -ᵥ A) (M -ᵥ A) := by
    rw [hP_id]
    have h2 : 0 ≤ ‖B -ᵥ A‖^2 / 2 := by positivity
    linarith [hgamma]
  have hQpos : 0 < inner ℝ (M -ᵥ A) (C -ᵥ A) := by
    rw [hQ_id]
    have h2 : 0 ≤ ‖C -ᵥ A‖^2 / 2 := by positivity
    linarith [hgamma]
  -- ===== cosines =====
  have hcosBAM : Real.Angle.cos (EuclideanGeometry.oangle B A M) =
      inner ℝ (B -ᵥ A) (M -ᵥ A) / (‖B -ᵥ A‖ * ‖M -ᵥ A‖) := by
    rw [EuclideanGeometry.cos_oangle_eq_cos_angle (p := A) (p₁ := B) (p₂ := M) hAB.symm hAM.symm]
    exact InnerProductGeometry.cos_angle _ _
  have hcosMAC : Real.Angle.cos (EuclideanGeometry.oangle M A C) =
      inner ℝ (M -ᵥ A) (C -ᵥ A) / (‖M -ᵥ A‖ * ‖C -ᵥ A‖) := by
    rw [EuclideanGeometry.cos_oangle_eq_cos_angle (p := A) (p₁ := M) (p₂ := C) hAM.symm hAC.symm]
    exact InnerProductGeometry.cos_angle _ _
  have habs : |Real.Angle.cos (EuclideanGeometry.oangle B A M)| =
      |Real.Angle.cos (EuclideanGeometry.oangle M A C)| :=
    Real.Angle.abs_cos_eq_of_two_zsmul_eq h2
  have hα : (0:ℝ) < ‖B -ᵥ A‖ := norm_pos_iff.mpr (vsub_ne_zero.mpr hAB.symm)
  have hβ : (0:ℝ) < ‖C -ᵥ A‖ := norm_pos_iff.mpr (vsub_ne_zero.mpr hAC.symm)
  have hμ : (0:ℝ) < ‖M -ᵥ A‖ := norm_pos_iff.mpr (vsub_ne_zero.mpr hAM.symm)
  have hPabs : |Real.Angle.cos (EuclideanGeometry.oangle B A M)| =
      |inner ℝ (B -ᵥ A) (M -ᵥ A)| / (‖B -ᵥ A‖ * ‖M -ᵥ A‖) := by
    rw [hcosBAM, abs_div, abs_mul, abs_of_pos hα, abs_of_pos hμ]
  have hQabs : |Real.Angle.cos (EuclideanGeometry.oangle M A C)| =
      |inner ℝ (M -ᵥ A) (C -ᵥ A)| / (‖M -ᵥ A‖ * ‖C -ᵥ A‖) := by
    rw [hcosMAC, abs_div, abs_mul, abs_of_pos hμ, abs_of_pos hβ]
  have h2eq : |inner ℝ (B -ᵥ A) (M -ᵥ A)| * ‖C -ᵥ A‖ =
      |inner ℝ (M -ᵥ A) (C -ᵥ A)| * ‖B -ᵥ A‖ := by
    have h := habs
    rw [hPabs, hQabs] at h
    rw [div_eq_div_iff (by positivity) (by positivity)] at h
    nlinarith [h, hμ]
  -- ===== gamma = alpha beta / 2 =====
  have hACnorm : ‖B -ᵥ A‖ < ‖C -ᵥ A‖ := by
    rw [← dist_eq_norm_vsub V B A, ← dist_eq_norm_vsub V C A, dist_comm B A, dist_comm C A]
    exact h_AB_lt_BC
  have h5 : inner ℝ a s - inner ℝ b s = ‖B -ᵥ A‖ * ‖C -ᵥ A‖ / 2 := by
    have h := h2eq
    rw [abs_of_pos hPpos, abs_of_pos hQpos, hP_id, hQ_id] at h
    have hfac : (inner ℝ a s - inner ℝ b s - ‖B -ᵥ A‖ * ‖C -ᵥ A‖ / 2) *
        (‖C -ᵥ A‖ - ‖B -ᵥ A‖) = 0 := by
      nlinarith [h]
    have hne : ‖C -ᵥ A‖ - ‖B -ᵥ A‖ ≠ 0 := by linarith
    rcases mul_eq_zero.mp hfac with h' | h'
    · linarith
    · exact absurd h' hne
  -- ===== the angle bisector =====
  have hcpos : 0 < Real.Angle.cos (EuclideanGeometry.oangle B A M) := by
    rw [hcosBAM]
    exact div_pos hPpos (by positivity)
  have hcpos2 : 0 < Real.Angle.cos (EuclideanGeometry.oangle M A C) := by
    rw [hcosMAC]
    exact div_pos hQpos (by positivity)
  have hangle_eq : EuclideanGeometry.angle B A M = EuclideanGeometry.angle M A C := by
    have hcos_real : Real.cos (EuclideanGeometry.angle B A M) =
        Real.cos (EuclideanGeometry.angle M A C) := by
      have h1 : Real.Angle.cos (EuclideanGeometry.oangle B A M) =
          Real.Angle.cos (EuclideanGeometry.oangle M A C) := by
        have h := habs
        rw [abs_of_pos hcpos, abs_of_pos hcpos2] at h
        exact h
      rwa [EuclideanGeometry.cos_oangle_eq_cos_angle (p := A) (p₁ := B) (p₂ := M) hAB.symm hAM.symm,
        EuclideanGeometry.cos_oangle_eq_cos_angle (p := A) (p₁ := M) (p₂ := C) hAM.symm hAC.symm] at h1
    refine (Set.InjOn.eq_iff Real.injOn_cos ?_ ?_).mp hcos_real
    · exact ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
    · exact ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
  have hangle_lt : EuclideanGeometry.angle B A M < π / 2 := by
    by_contra h
    push_neg at h
    have h2' : inner ℝ (B -ᵥ A) (M -ᵥ A) ≤ 0 :=
      InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle.mpr h
    linarith [hPpos]
  -- ===== construction of Y =====
  set K : ℝ := ‖b‖^2 + inner ℝ b s with hK
  set phiA : ℝ := inner ℝ a (b + s) - K with hphiA
  set phiM : ℝ := inner ℝ (-s) (b + s) - K with hphiM
  have hu_ne : b + s ≠ 0 := by
    intro h
    have h1 : ‖b + s‖ = 0 := by rw [h]; simp
    have h2 : ‖b + s‖ = dist M B := by
      rw [dist_eq_norm_vsub V M B, hMBvec, norm_neg, add_comm]
    rw [h2] at h1
    exact (dist_pos.mpr hBM.symm).ne' h1
  have hphiA_eq : phiA = ‖B -ᵥ A‖ * (‖C -ᵥ A‖ - ‖B -ᵥ A‖) / 2 := by
    have h1 : inner ℝ a b - ‖b‖^2 = -(‖B -ᵥ A‖^2)/2 := by
      have h := inner_sub_norm_sq a b (by rw [haR, hbR])
      rw [hBAvec]
      exact h
    rw [hphiA, hK, inner_add_right]
    linear_combination h1 + h5
  have hphiA_pos : 0 < phiA := by
    rw [hphiA_eq]
    nlinarith [hα, hACnorm]
  have hphiM_eq : phiM = -‖b + s‖^2 := by
    rw [hphiM, hK]
    exact phiM_aux b s
  have hphiM_neg : phiM < 0 := by
    rw [hphiM_eq]
    have h : 0 < ‖b + s‖^2 := by
      rw [pow_two]
      exact mul_pos (norm_pos_iff.mpr hu_ne) (norm_pos_iff.mpr hu_ne)
    linarith
  set t : ℝ := phiA / (phiA - phiM) with ht
  have ht_pos : 0 < t := by
    rw [ht]
    exact div_pos hphiA_pos (by linarith)
  set Y : Pt := AffineMap.lineMap A M t with hY
  have hYsub : Y -ᵥ A = t • (M -ᵥ A) := by
    rw [hY, AffineMap.lineMap_apply, vadd_vsub]
  have hphiY : inner ℝ (Y -ᵥ O) (b + s) - K = 0 := by
    have hYO : Y -ᵥ O = t • (M -ᵥ A) + a := by
      rw [← vsub_add_vsub_cancel Y A O, hYsub, ha]
    rw [hYO, inner_add_left, real_inner_smul_left, hMAvec]
    have hexp1 : inner ℝ (-s - a) (b + s) = phiM - phiA := by
      rw [hphiM, hphiA, inner_sub_left]
      ring
    rw [hexp1]
    have hexp2 : inner ℝ a (b + s) = phiA + K := by rw [hphiA]; ring
    rw [hexp2, ht]
    have hden : phiA - phiM ≠ 0 := by linarith
    field_simp
    ring
  have hphiB : inner ℝ (B -ᵥ O) (b + s) - K = 0 := by
    rw [hb, hK, inner_add_right, real_inner_self_eq_norm_sq]
    ring
  have hphiS : inner ℝ (S -ᵥ O) (b + s) - K = 0 := by
    rw [hs, hK, inner_add_right, real_inner_self_eq_norm_sq, real_inner_comm s b]
    have h : ‖s‖^2 = ‖b‖^2 := by rw [hsR, hbR]
    rw [h]
    ring
  have horthY : inner ℝ (Y -ᵥ B) (b + s) = 0 := by
    rw [← vsub_sub_vsub_cancel_right Y B O, hb, inner_sub_left]
    linarith [hphiY, hphiB]
  have horthS : inner ℝ (S -ᵥ B) (b + s) = 0 := by
    rw [← vsub_sub_vsub_cancel_right S B O, hs, hb, inner_sub_left]
    linarith [hphiS, hphiB]
  have hYprop : ∃ r : ℝ, r • (S -ᵥ B) = Y -ᵥ B := by
    have h1 : inner ℝ (b + s) (Y -ᵥ B) = 0 := by
      rw [real_inner_comm (Y -ᵥ B) (b + s)]; exact horthY
    have h2 : inner ℝ (b + s) (S -ᵥ B) = 0 := by
      rw [real_inner_comm (S -ᵥ B) (b + s)]; exact horthS
    have hJ1 : ∃ r : ℝ, r • Module.Oriented.positiveOrientation.rotation ((π / 2 : ℝ) : Real.Angle) (b + s) =
        Y -ᵥ B := by
      rcases (Orientation.inner_eq_zero_iff_eq_zero_or_eq_smul_rotation_pi_div_two
        Module.Oriented.positiveOrientation).mp h1 with h | h
      · exact absurd h hu_ne
      · exact h
    have hJ2 : ∃ r : ℝ, r • Module.Oriented.positiveOrientation.rotation ((π / 2 : ℝ) : Real.Angle) (b + s) =
        S -ᵥ B := by
      rcases (Orientation.inner_eq_zero_iff_eq_zero_or_eq_smul_rotation_pi_div_two
        Module.Oriented.positiveOrientation).mp h2 with h | h
      · exact absurd h hu_ne
      · exact h
    obtain ⟨r1, hr1⟩ := hJ1
    obtain ⟨r2, hr2⟩ := hJ2
    have hr2ne : r2 ≠ 0 := by
      intro h
      rw [h, zero_smul] at hr2
      exact (vsub_ne_zero.mpr hSB) hr2.symm
    refine ⟨r1 / r2, ?_⟩
    rw [← hr2, ← hr1, smul_smul, div_mul_cancel₀ _ hr2ne]
  obtain ⟨rY, hrY⟩ := hYprop
  have hYmem : Y ∈ line[ℝ, B, S] := by
    rw [← vsub_vadd Y B, vadd_left_mem_affineSpan_pair]
    exact ⟨rY, hrY⟩
  have hYeq1 : EuclideanGeometry.angle B A Y = EuclideanGeometry.angle B A M := by
    refine EuclideanGeometry.angle_smul_right_of_pos B (p₂ := A) (p₃ := Y) (p₄ := M) ht_pos ?_
    exact hYsub.symm
  have hYeq2 : EuclideanGeometry.angle Y A C = EuclideanGeometry.angle M A C := by
    have h1 : EuclideanGeometry.angle C A Y = EuclideanGeometry.angle C A M := by
      refine EuclideanGeometry.angle_smul_right_of_pos C (p₂ := A) (p₃ := Y) (p₄ := M) ht_pos ?_
      exact hYsub.symm
    rwa [EuclideanGeometry.angle_comm C A Y, EuclideanGeometry.angle_comm C A M] at h1
  refine ⟨Y, hYmem, ?_, ?_⟩
  · rw [hYeq1, hYeq2]; exact hangle_eq
  · rw [hYeq1]; exact hangle_lt


