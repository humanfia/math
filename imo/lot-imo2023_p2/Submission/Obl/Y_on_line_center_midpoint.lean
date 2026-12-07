import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

/-!
# `Submission.Y_on_line_center_midpoint`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.Y_on_line_center_midpoint`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/Y_on_line_center_midpoint/`
belong to this obligation.
-/

open scoped RealInnerProductSpace InnerProductSpace
open Module

namespace Submission.Obl.Y_on_line_center_midpoint

lemma E3 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (a b s d : V) (μ u : ℝ)
    (haa : ⟪a, a⟫_ℝ = ⟪b, b⟫_ℝ) (hss : ⟪s, s⟫_ℝ = ⟪b, b⟫_ℝ)
    (hda : d - a = μ • s) (hdb : d - b = u • (s - b)) :
    μ * (μ - 2) * ⟪b, b⟫_ℝ + (u - μ) * (u - 1) * ⟪s - b, s - b⟫_ℝ = 0 := by
  set w : V := s - b
  have hw' : s = b + w := by rw [show w = s - b from rfl]; abel
  have h1 : a = d - μ • s := by rw [← hda]; abel
  have h2 : d = b + u • w := by rw [← hdb]; abel
  have ha_eq : a = (1 - μ) • b + (u - μ) • w := by
    rw [h1, h2, hw']
    module
  have hexp : ⟪a, a⟫_ℝ =
      (1 - μ) ^ 2 * ⟪b, b⟫_ℝ + 2 * (1 - μ) * (u - μ) * ⟪b, w⟫_ℝ
        + (u - μ) ^ 2 * ⟪w, w⟫_ℝ := by
    rw [ha_eq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_right, real_inner_comm]
    ring
  have hexp2 : ⟪s, s⟫_ℝ = ⟪b, b⟫_ℝ + 2 * ⟪b, w⟫_ℝ + ⟪w, w⟫_ℝ := by
    rw [hw']
    simp only [inner_add_left, inner_add_right, real_inner_comm]
    ring
  have hbw : 2 * ⟪b, w⟫_ℝ = -⟪w, w⟫_ℝ := by linarith [hss, hexp2]
  rw [hexp] at haa
  have hR2 : (1 - μ) ^ 2 * ⟪b, b⟫_ℝ + (u - μ) * (u - 1) * ⟪w, w⟫_ℝ = ⟪b, b⟫_ℝ := by
    linear_combination haa - (1 - μ) * (u - μ) * hbw
  linear_combination hR2

lemma E4 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (a b s d y : V) (μ u t : ℝ)
    (hss : ⟪s, s⟫_ℝ = ⟪b, b⟫_ℝ)
    (hda : d - a = μ • s) (hdb : d - b = u • (s - b)) (hyb : y - b = t • (s - b))
    (hid : ⟪y - b, y - d⟫_ℝ = ⟪y - a, y - a⟫_ℝ) :
    (u - μ) * (t - u) * ⟪s - b, s - b⟫_ℝ = μ ^ 2 * ⟪b, b⟫_ℝ := by
  set w : V := s - b
  have hw' : s = b + w := by rw [show w = s - b from rfl]; abel
  have h1 : a = d - μ • s := by rw [← hda]; abel
  have h2 : d = b + u • w := by rw [← hdb]; abel
  have h3 : y = b + t • w := by rw [← hyb]; abel
  have ha_eq : a = (1 - μ) • b + (u - μ) • w := by
    rw [h1, h2, hw']
    module
  have hy_eq : y - a = μ • b + (t - u + μ) • w := by
    rw [h3, ha_eq]
    module
  have hyd : y - d = (t - u) • w := by
    rw [h3, h2]
    module
  have hyb' : y - b = t • w := by
    rw [hyb]
  have hexp2 : ⟪s, s⟫_ℝ = ⟪b, b⟫_ℝ + 2 * ⟪b, w⟫_ℝ + ⟪w, w⟫_ℝ := by
    rw [hw']
    simp only [inner_add_left, inner_add_right, real_inner_comm]
    ring
  have hbw : 2 * ⟪b, w⟫_ℝ = -⟪w, w⟫_ℝ := by linarith [hss, hexp2]
  rw [hyb', hyd, hy_eq] at hid
  have hexpL : ⟪t • w, (t - u) • w⟫_ℝ = t * (t - u) * ⟪w, w⟫_ℝ := by
    simp only [real_inner_smul_right, real_inner_smul_left]
    ring
  have hexpR : ⟪μ • b + (t - u + μ) • w, μ • b + (t - u + μ) • w⟫_ℝ =
      μ ^ 2 * ⟪b, b⟫_ℝ + 2 * μ * (t - u + μ) * ⟪b, w⟫_ℝ
        + (t - u + μ) ^ 2 * ⟪w, w⟫_ℝ := by
    simp only [inner_add_left, inner_add_right, real_inner_smul_right, real_inner_smul_left,
      real_inner_comm]
    ring
  rw [hexpL, hexpR] at hid
  linear_combination hid + μ * (t - u + μ) * hbw

lemma main_alg {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (a b s d y : V) (μ u t : ℝ)
    (haa : ⟪a, a⟫_ℝ = ⟪b, b⟫_ℝ) (hss : ⟪s, s⟫_ℝ = ⟪b, b⟫_ℝ)
    (hda : d - a = μ • s) (hdb : d - b = u • (s - b)) (hyb : y - b = t • (s - b))
    (hid : ⟪y - b, y - d⟫_ℝ = ⟪y - a, y - a⟫_ℝ)
    (huμ : u ≠ μ) (hW : ⟪s - b, s - b⟫_ℝ ≠ 0) (hμ2 : μ ≠ 2) :
    a + d = (2 - μ) • y := by
  have hE3 := E3 a b s d μ u haa hss hda hdb
  have hE4 := E4 a b s d y μ u t hss hda hdb hyb hid
  have hK : (u - μ) * ⟪s - b, s - b⟫_ℝ * ((2 - μ) * (t - u) - μ * (u - 1)) = 0 := by
    linear_combination (2 - μ) * hE4 - μ * hE3
  have hB : (2 - μ) * (t - u) - μ * (u - 1) = 0 := by
    have h1 : (u - μ) * ⟪s - b, s - b⟫_ℝ ≠ 0 := mul_ne_zero (sub_ne_zero.mpr huμ) hW
    exact (mul_eq_zero.mp hK).resolve_left h1
  have hsc : 2 * u - μ = (2 - μ) * t := by linarith [hB]
  have hw' : s = b + (s - b) := by abel
  have h1 : a = d - μ • s := by rw [← hda]; abel
  have h2 : d = b + u • (s - b) := by rw [← hdb]; abel
  have h3 : y = b + t • (s - b) := by rw [← hyb]; abel
  have ha_eq : a = (1 - μ) • b + (u - μ) • (s - b) := by
    rw [h1, h2, hw']
    module
  have ha_d : a + d = (2 - μ) • b + (2 * u - μ) • (s - b) := by
    rw [ha_eq, h2]
    module
  rw [ha_d, h3, hsc, smul_add, smul_smul]

lemma exists_smul_eq_of_orthogonal
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (Module.finrank ℝ V = 2)]
    {z s x : V} (hz : z ≠ 0) (hs : s ≠ 0)
    (hsz : ⟪z, s⟫_ℝ = 0) (hxz : ⟪z, x⟫_ℝ = 0) :
    ∃ μ : ℝ, x = μ • s := by
  have h1 : Module.finrank ℝ (Submodule.span ℝ ({z} : Set V))ᗮ = 1 := by
    have := Submodule.finrank_orthogonal_span_singleton (𝕜 := ℝ) (E := V) (n := 1) hz
    simpa using this
  have hs' : (⟨s, (Submodule.mem_orthogonal_singleton_iff_inner_right).mpr hsz⟩ :
      (Submodule.span ℝ ({z} : Set V))ᗮ) ≠ 0 := by
    intro h
    exact hs (Subtype.ext_iff.mp h)
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one h1 hs'
    ⟨x, (Submodule.mem_orthogonal_singleton_iff_inner_right).mpr hxz⟩
  exact ⟨c, (congr_arg Subtype.val hc).symm⟩

end Submission.Obl.Y_on_line_center_midpoint

theorem Submission.Y_on_line_center_midpoint : ∀ (V : Type*) (Pt : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt] [NormedAddTorsor V Pt] [Fact (Module.finrank ℝ V = 2)] [Module.Oriented ℝ V (Fin 2)] (A B C D E L S P : Pt) (Ω ω : EuclideanGeometry.Sphere Pt) (perp_A_BC prll_D_BC : AffineSubspace ℝ Pt) (h_ABC : AffineIndependent ℝ ![A, B, C]) (h_acute_ABC : (⟨![A, B, C], h_ABC⟩ : Affine.Triangle ℝ Pt).AcuteAngled) (h_AB_lt_BC : dist A B < dist A C) (h_Ω : {A, B, C} ⊆ (Ω : Set Pt)) (h_S_Ω : dist S C = dist S B ∧ S ∈ (Ω : Set Pt)) (h_S_A : (EuclideanGeometry.oangle C B S).sign = (EuclideanGeometry.oangle C B A).sign) (h_perp_A_BC : perp_A_BC.direction ⟂ line[ℝ, B, C].direction ∧ A ∈ perp_A_BC) (h_D : D ∈ (perp_A_BC : Set Pt) ∩ line[ℝ, B, S]) (h_E : E ∈ (perp_A_BC : Set Pt) ∩ (Ω : Set Pt)) (h_E_ne_A : E ≠ A) (h_prll_D_BC : D ∈ prll_D_BC ∧ AffineSubspace.Parallel prll_D_BC line[ℝ, B, C]) (h_L : L ∈ (prll_D_BC : Set Pt) ∩ line[ℝ, B, E]) (h_ω : {B, D, L} ⊆ (ω : Set Pt)) (h_P : P ∈ (ω : Set Pt) ∩ (Ω : Set Pt)) (h_P_ne_B : P ≠ B), ∀ Y : Pt, Y ∈ line[ℝ, B, S] → EuclideanGeometry.angle B A Y = EuclideanGeometry.angle Y A C → EuclideanGeometry.angle B A Y < Real.pi / 2 → inner ℝ (Y -ᵥ B) (Y -ᵥ D) = inner ℝ (Y -ᵥ A) (Y -ᵥ A) → Y ∈ line[ℝ, Ω.center, midpoint ℝ A D] := by
  intro V Pt _ _ _ _ _ _ A B C D E L S P Ω ω perp_A_BC prll_D_BC h_ABC h_acute_ABC h_AB_lt_BC h_Ω h_S_Ω h_S_A h_perp_A_BC h_D h_E h_E_ne_A h_prll_D_BC h_L h_ω h_P h_P_ne_B Y hY h_angle h_angle_lt hid
  set O : Pt := Ω.center with hO_def
  -- sphere membership and distances to the centre
  have hAΩ : A ∈ (Ω : Set Pt) := h_Ω (by simp)
  have hBΩ : B ∈ (Ω : Set Pt) := h_Ω (by simp)
  have hCΩ : C ∈ (Ω : Set Pt) := h_Ω (by simp)
  have hSΩ : S ∈ (Ω : Set Pt) := h_S_Ω.2
  have hAd : dist A O = Ω.radius := by
    have h := EuclideanGeometry.mem_sphere.mp hAΩ
    rwa [← hO_def] at h
  have hBd : dist B O = Ω.radius := by
    have h := EuclideanGeometry.mem_sphere.mp hBΩ
    rwa [← hO_def] at h
  have hCd : dist C O = Ω.radius := by
    have h := EuclideanGeometry.mem_sphere.mp hCΩ
    rwa [← hO_def] at h
  have hSd : dist S O = Ω.radius := by
    have h := EuclideanGeometry.mem_sphere.mp hSΩ
    rwa [← hO_def] at h
  -- distinctness
  have hAB : A ≠ B := h_ABC.injective.ne (by decide : (0 : Fin 3) ≠ 1)
  have hBC : B ≠ C := h_ABC.injective.ne (by decide : (1 : Fin 3) ≠ 2)
  -- vectors from the centre
  set a : V := A -ᵥ O with ha_def
  set b : V := B -ᵥ O with hb_def
  set c : V := C -ᵥ O with hc_def
  set s : V := S -ᵥ O with hs_def
  set d : V := D -ᵥ O with hd_def
  set y : V := Y -ᵥ O with hy_def
  -- equal norms
  have hnorm_ab : ‖a‖ = ‖b‖ := by
    rw [ha_def, hb_def, ← dist_eq_norm_vsub V A O, ← dist_eq_norm_vsub V B O, hAd, hBd]
  have hnorm_cb : ‖c‖ = ‖b‖ := by
    rw [hc_def, hb_def, ← dist_eq_norm_vsub V C O, ← dist_eq_norm_vsub V B O, hCd, hBd]
  have hnorm_sb : ‖s‖ = ‖b‖ := by
    rw [hs_def, hb_def, ← dist_eq_norm_vsub V S O, ← dist_eq_norm_vsub V B O, hSd, hBd]
  have haa : ⟪a, a⟫_ℝ = ⟪b, b⟫_ℝ := by
    rw [real_inner_self_eq_norm_mul_norm, real_inner_self_eq_norm_mul_norm, hnorm_ab]
  have hss : ⟪s, s⟫_ℝ = ⟪b, b⟫_ℝ := by
    rw [real_inner_self_eq_norm_mul_norm, real_inner_self_eq_norm_mul_norm, hnorm_sb]
  -- S is equidistant from B and C  =>  s ⟂ (b - c)
  have hS_eq : ‖s - c‖ = ‖s - b‖ := by
    have h1 : ‖s - c‖ = dist S C := by
      rw [hs_def, hc_def, dist_eq_norm_vsub V S C, vsub_sub_vsub_cancel_right]
    have h2 : ‖s - b‖ = dist S B := by
      rw [hs_def, hb_def, dist_eq_norm_vsub V S B, vsub_sub_vsub_cancel_right]
    rw [h1, h2, h_S_Ω.1]
  have hb2c2 : ‖b‖ ^ 2 = ‖c‖ ^ 2 := by rw [hnorm_cb]
  have hsq : ‖s - c‖ ^ 2 = ‖s - b‖ ^ 2 := by rw [hS_eq]
  rw [norm_sub_sq_real, norm_sub_sq_real] at hsq
  have hsb_eq : ⟪s, b⟫_ℝ = ⟪s, c⟫_ℝ := by nlinarith [hsq, hb2c2]
  have hsc_inner : ⟪s, b - c⟫_ℝ = 0 := by
    rw [inner_sub_right, hsb_eq, sub_self]
  -- the perpendicularity hypothesis gives  (d - a) ⟂ (c - b)
  have hDA_dir : D -ᵥ A ∈ perp_A_BC.direction :=
    AffineSubspace.vsub_mem_direction h_D.1 h_perp_A_BC.2
  have hCB_dir : C -ᵥ B ∈ (line[ℝ, B, C]).direction :=
    AffineSubspace.vsub_mem_direction (right_mem_affineSpan_pair ℝ B C)
      (left_mem_affineSpan_pair ℝ B C)
  have hperpDA : ⟪D -ᵥ A, C -ᵥ B⟫_ℝ = 0 := h_perp_A_BC.1.inner_eq hDA_dir hCB_dir
  have hDA_eq : D -ᵥ A = d - a := by rw [hd_def, ha_def]; exact (vsub_sub_vsub_cancel_right D A O).symm
  have hCB_eq : C -ᵥ B = c - b := by rw [hc_def, hb_def]; exact (vsub_sub_vsub_cancel_right C B O).symm
  have hda_cb : ⟪d - a, c - b⟫_ℝ = 0 := by
    rw [← hDA_eq, ← hCB_eq]
    exact hperpDA
  -- w := s - b is nonzero, b is nonzero
  have hb_ne : b ≠ 0 := by
    intro hb0
    have hB0 : B = O := by
      have : B -ᵥ O = 0 := by rw [← hb_def]; exact hb0
      exact vsub_eq_zero_iff_eq.mp this
    have hr0 : Ω.radius = 0 := by rw [← hBd, hB0, dist_self]
    have hA0 : A = O := by
      have : dist A O = 0 := by rw [hAd, hr0]
      exact dist_eq_zero.mp this
    exact hAB (by rw [hA0, hB0])
  have hR2 : ⟪b, b⟫_ℝ ≠ 0 := fun h => hb_ne ((inner_self_eq_zero).mp h)
  have hcb_ne : c - b ≠ 0 := by
    intro h
    have hcb : c = b := sub_eq_zero.mp h
    have hCB' : C = B := by
      have h1 : C -ᵥ O = B -ᵥ O := by rw [← hc_def, ← hb_def]; exact hcb
      exact vsub_left_cancel h1
    exact hBC hCB'.symm
  have hs_ne : s ≠ 0 := by
    intro hs0
    have hS0 : S = O := by
      have : S -ᵥ O = 0 := by rw [← hs_def]; exact hs0
      exact vsub_eq_zero_iff_eq.mp this
    have hr0 : Ω.radius = 0 := by rw [← hSd, hS0, dist_self]
    have hA0 : A = O := by
      have : dist A O = 0 := by rw [hAd, hr0]
      exact dist_eq_zero.mp this
    have hB0 : B = O := by
      have : dist B O = 0 := by rw [hBd, hr0]
      exact dist_eq_zero.mp this
    exact hAB (by rw [hA0, hB0])
  -- get the scalars
  have h1z : ⟪c - b, s⟫_ℝ = 0 := by
    rw [real_inner_comm, show c - b = -(b - c) by abel, inner_neg_right, hsc_inner, neg_zero]
  have h2z : ⟪c - b, d - a⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact hda_cb
  obtain ⟨μ, hμ⟩ := Submission.Obl.Y_on_line_center_midpoint.exists_smul_eq_of_orthogonal (z := c - b) (s := s) (x := d - a) hcb_ne hs_ne h1z h2z
  have hda : d - a = μ • s := hμ
  -- D on line BS
  have hdb : ∃ u : ℝ, d - b = u • (s - b) := by
    have h1 : (D -ᵥ B) +ᵥ B ∈ line[ℝ, B, S] := by rw [vsub_vadd]; exact h_D.2
    obtain ⟨u, hu⟩ := (vadd_left_mem_affineSpan_pair (k := ℝ) (p₁ := B) (p₂ := S) (v := D -ᵥ B)).mp h1
    refine ⟨u, ?_⟩
    have hdb' : d - b = D -ᵥ B := by rw [hd_def, hb_def]; exact vsub_sub_vsub_cancel_right D B O
    have hsb' : s - b = S -ᵥ B := by rw [hs_def, hb_def]; exact vsub_sub_vsub_cancel_right S B O
    rw [hdb', hsb']
    exact hu.symm
  obtain ⟨u, hdb⟩ := hdb
  -- Y on line BS
  have hyb : ∃ t : ℝ, y - b = t • (s - b) := by
    have h1 : (Y -ᵥ B) +ᵥ B ∈ line[ℝ, B, S] := by rw [vsub_vadd]; exact hY
    obtain ⟨t, ht⟩ := (vadd_left_mem_affineSpan_pair (k := ℝ) (p₁ := B) (p₂ := S) (v := Y -ᵥ B)).mp h1
    refine ⟨t, ?_⟩
    have hyb' : y - b = Y -ᵥ B := by rw [hy_def, hb_def]; exact vsub_sub_vsub_cancel_right Y B O
    have hsb' : s - b = S -ᵥ B := by rw [hs_def, hb_def]; exact vsub_sub_vsub_cancel_right S B O
    rw [hyb', hsb']
    exact ht.symm
  obtain ⟨t, hyb⟩ := hyb
  -- the metric identity
  have hid' : ⟪y - b, y - d⟫_ℝ = ⟪y - a, y - a⟫_ℝ := by
    have hyB : y - b = Y -ᵥ B := by rw [hy_def, hb_def]; exact vsub_sub_vsub_cancel_right Y B O
    have hyD : y - d = Y -ᵥ D := by rw [hy_def, hd_def]; exact vsub_sub_vsub_cancel_right Y D O
    have hyA : y - a = Y -ᵥ A := by rw [hy_def, ha_def]; exact vsub_sub_vsub_cancel_right Y A O
    rw [hyB, hyD, hyA]
    exact hid
  -- the two algebraic identities
  have hE3 : μ * (μ - 2) * ⟪b, b⟫_ℝ + (u - μ) * (u - 1) * ⟪s - b, s - b⟫_ℝ = 0 :=
    Submission.Obl.Y_on_line_center_midpoint.E3 a b s d μ u haa hss hda hdb
  have hE4 : (u - μ) * (t - u) * ⟪s - b, s - b⟫_ℝ = μ ^ 2 * ⟪b, b⟫_ℝ :=
    Submission.Obl.Y_on_line_center_midpoint.E4 a b s d y μ u t hss hda hdb hyb hid'
  have hK : (u - μ) * ⟪s - b, s - b⟫_ℝ * ((2 - μ) * (t - u) - μ * (u - 1)) = 0 := by
    linear_combination (2 - μ) * hE4 - μ * hE3
  -- the "a = ..." identity
  have hw' : s = b + (s - b) := by abel
  have ha1 : a = d - μ • s := by rw [← hda]; abel
  have ha2 : d = b + u • (s - b) := by rw [← hdb]; abel
  have ha_eq : a = (1 - μ) • b + (u - μ) • (s - b) := by
    rw [ha1, ha2, hw']
    module
  by_cases hW : ⟪s - b, s - b⟫_ℝ = 0
  · -- S = B, impossible
    exfalso
    have hsb : s = b := by
      have h : s - b = 0 := (inner_self_eq_zero).mp hW
      exact sub_eq_zero.mp h
    have hSB : S = B := by
      have h : S -ᵥ O = B -ᵥ O := by rw [← hs_def, ← hb_def]; exact hsb
      exact vsub_left_cancel h
    have hCB' : C = B := by
      have h1 : dist S C = dist S B := h_S_Ω.1
      rw [hSB] at h1
      have h2 : dist B C = 0 := by rw [h1, dist_self]
      exact (dist_eq_zero.mp h2).symm
    exact hBC hCB'.symm
  · by_cases huμ : u = μ
    · exfalso
      -- a = (1 - μ) b
      have haμ : a = (1 - μ) • b := by
        rw [ha_eq, huμ]
        module
      have hnorm : (1 - μ) ^ 2 = 1 := by
        have h := haa
        rw [haμ] at h
        have h1 : ⟪(1 - μ) • b, (1 - μ) • b⟫_ℝ = (1 - μ) ^ 2 * ⟪b, b⟫_ℝ := by
          simp only [real_inner_smul_right, real_inner_smul_left]
          ring
        rw [h1] at h
        have h2 : ((1 - μ) ^ 2 - 1) * ⟪b, b⟫_ℝ = 0 := by nlinarith [h]
        have h3 : (1 - μ) ^ 2 - 1 = 0 := (mul_eq_zero.mp h2).resolve_right hR2
        nlinarith [h3]
      have hμ : μ = 0 ∨ μ = 2 := by
        have h4 : (1 - μ) ^ 2 = (1 : ℝ) ^ 2 := by rw [hnorm]; norm_num
        rcases (sq_eq_sq_iff_eq_or_eq_neg.mp h4) with h5 | h5
        · left; linarith
        · right; linarith
      rcases hμ with hμ0 | hμ2
      · -- μ = 0 gives a = b
        have hab' : a = b := by rw [haμ, hμ0]; simp
        have hAB' : A = B := by
          have h : A -ᵥ O = B -ᵥ O := by rw [← ha_def, ← hb_def]; exact hab'
          exact vsub_left_cancel h
        exact hAB hAB'
      · -- μ = 2 and u = μ give b = 0
        have h4 := hE4
        rw [huμ, hμ2] at h4
        have hb0 : ⟪b, b⟫_ℝ = 0 := by nlinarith [h4]
        exact hR2 hb0
    · by_cases hμ2 : μ = 2
      · -- then u = 1 and a = -s, contradicting AB < AC
        exfalso
        have hK' := hK
        rw [hμ2] at hK'
        have hu2 : u ≠ 2 := by rw [← hμ2]; exact huμ
        have hfac : (u - 2) * ⟪s - b, s - b⟫_ℝ ≠ 0 :=
          mul_ne_zero (sub_ne_zero.mpr hu2) hW
        have hbr : (2 - 2) * (t - u) - 2 * (u - 1) = 0 := by
          exact (mul_eq_zero.mp hK').resolve_left hfac
        have hu1 : u = 1 := by linarith
        have ha_s : a = -s := by
          rw [ha_eq, hμ2, hu1]
          module
        have hdist : dist A B = dist A C := by
          rw [dist_eq_norm_vsub V A B, dist_eq_norm_vsub V A C]
          have hAB' : A -ᵥ B = a - b := by
            rw [ha_def, hb_def]; exact (vsub_sub_vsub_cancel_right A B O).symm
          have hAC' : A -ᵥ C = a - c := by
            rw [ha_def, hc_def]; exact (vsub_sub_vsub_cancel_right A C O).symm
          rw [hAB', hAC', ha_s]
          have h1 : -s - b = -(s + b) := by abel
          have h2 : -s - c = -(s + c) := by abel
          rw [h1, h2, norm_neg, norm_neg]
          have hsq2 : ‖s + b‖ ^ 2 = ‖s + c‖ ^ 2 := by
            rw [norm_add_sq_real, norm_add_sq_real, hsb_eq, hnorm_cb]
          nlinarith [hsq2, norm_nonneg (s + b), norm_nonneg (s + c)]
        exact (ne_of_lt h_AB_lt_BC) hdist
      · -- main case
        have hmain := Submission.Obl.Y_on_line_center_midpoint.main_alg a b s d y μ u t haa hss hda hdb hyb hid' huμ hW hμ2
        have h2m : 2 - μ ≠ 0 := sub_ne_zero.mpr (Ne.symm hμ2)
        have hy_eq : y = (2 - μ)⁻¹ • (a + d) := by
          rw [hmain, smul_smul, inv_mul_cancel₀ h2m, one_smul]
        have hmid : midpoint ℝ A D -ᵥ O = (⅟2 : ℝ) • (a + d) := by
          rw [midpoint_vsub, ← ha_def, ← hd_def, smul_add]
        have h2mid : a + d = (2 : ℝ) • (midpoint ℝ A D -ᵥ O) := by
          rw [hmid, smul_smul]
          norm_num
        have hYmem : (Y -ᵥ O) +ᵥ O ∈ line[ℝ, O, midpoint ℝ A D] := by
          rw [vadd_left_mem_affineSpan_pair]
          refine ⟨(2 - μ)⁻¹ * 2, ?_⟩
          rw [← hy_def, hy_eq, h2mid, smul_smul]
        rw [vsub_vadd] at hYmem
        exact hYmem

