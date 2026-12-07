import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.BEF_affineIndependent`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.BEF_affineIndependent`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/BEF_affineIndependent/`
belong to this obligation.
-/

open scoped Real RealInnerProductSpace
open Affine EuclideanGeometry Module

theorem Submission.BEF_affineIndependent : ∀ {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt] [NormedAddTorsor V Pt] [Fact (Module.finrank ℝ V = 2)], ∀ {M N A B C D P E F H : Pt} {Ω Γ : EuclideanGeometry.Sphere Pt}, Ω.center = M → Γ.center = N → Ω.radius < Γ.radius → A ∈ (Ω ∩ Γ : Set Pt) → B ∈ (Ω ∩ Γ : Set Pt) → A ≠ B → M ≠ N → C ∈ (line[ℝ, M, N] ∩ Ω : Set Pt) → D ∈ (line[ℝ, M, N] ∩ Γ : Set Pt) → List.Sbtw ℝ [C, M, N, D] → (hACD : AffineIndependent ℝ ![A, C, D]) → P = Affine.Simplex.circumcenter (⟨![A, C, D], hACD⟩ : Affine.Triangle ℝ Pt) → E ∈ (line[ℝ, A, P] ∩ Ω : Set Pt) → E ≠ A → F ∈ (line[ℝ, A, P] ∩ Γ : Set Pt) → F ≠ A → (hPMN : AffineIndependent ℝ ![P, M, N]) → H = Affine.Triangle.orthocenter (⟨![P, M, N], hPMN⟩ : Affine.Triangle ℝ Pt) → AffineIndependent ℝ ![B, E, F] := by
  intro V Pt hv hV hPt hT hfin M N A B C D P E F H Ω Γ hΩc hΓc hr hA hB hAB hMN hC hD hS hACD hP hE hEA hF hFA hPMN hH
  -- hypothesis extraction
  have hAΩ : A ∈ Ω := hA.1
  have hAΓ : A ∈ Γ := hA.2
  have hBΩ : B ∈ Ω := hB.1
  have hBΓ : B ∈ Γ := hB.2
  have hCline : C ∈ line[ℝ, M, N] := hC.1
  have hCΩ : C ∈ Ω := hC.2
  have hDline : D ∈ line[ℝ, M, N] := hD.1
  have hDΓ : D ∈ Γ := hD.2
  have hEline : E ∈ line[ℝ, A, P] := hE.1
  have hEΩ : E ∈ Ω := hE.2
  have hFline : F ∈ line[ℝ, A, P] := hF.1
  have hFΓ : F ∈ Γ := hF.2
  have hAM : dist A M = Ω.radius := by rw [← hΩc]; exact mem_sphere.mp hAΩ
  have hAN : dist A N = Γ.radius := by rw [← hΓc]; exact mem_sphere.mp hAΓ
  have hBM : dist B M = Ω.radius := by rw [← hΩc]; exact mem_sphere.mp hBΩ
  have hBN : dist B N = Γ.radius := by rw [← hΓc]; exact mem_sphere.mp hBΓ
  have hCM : dist C M = Ω.radius := by rw [← hΩc]; exact mem_sphere.mp hCΩ
  have hDN : dist D N = Γ.radius := by rw [← hΓc]; exact mem_sphere.mp hDΓ
  have hΩ0 : 0 ≤ Ω.radius := by rw [← hAM]; exact dist_nonneg
  have hΓ0 : 0 ≤ Γ.radius := by rw [← hAN]; exact dist_nonneg
  obtain ⟨hCMN, hCMD, hCND, hMND⟩ := List.sbtw_four.mp hS
  have hMneC : M ≠ C := hCMN.ne_left
  have hNneD : N ≠ D := hMND.ne_right
  -- the direction of MN
  set v : V := N -ᵥ M with hv_def
  have hv_ne : v ≠ 0 := by rw [hv_def, vsub_ne_zero]; exact hMN.symm
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  -- A and B are equidistant from M and N: AB ⟂ MN
  have hAB_v : ⟪B -ᵥ A, v⟫ = 0 := by
    have h1 : dist A M = dist B M := by rw [hAM, hBM]
    have h2 : dist A N = dist B N := by rw [hAN, hBN]
    have h3 := EuclideanGeometry.inner_vsub_vsub_of_dist_eq_of_dist_eq (c₁ := M) (c₂ := N)
      (p₁ := A) (p₂ := B) h1 h2
    rw [real_inner_comm] at h3
    simpa [hv_def] using h3
  -- parametrize C on line MN
  have hCmem : (C -ᵥ M) +ᵥ M ∈ line[ℝ, M, N] := by simpa using hCline
  obtain ⟨t, ht⟩ := vadd_left_mem_affineSpan_pair.mp hCmem
  have ht' : t • v = C -ᵥ M := by rw [hv_def]; exact ht
  have ht_ne : t ≠ 0 := by
    intro ht0
    have h0 : C -ᵥ M = 0 := by rw [← ht']; rw [ht0, zero_smul]
    exact hMneC (vsub_eq_zero_iff_eq.mp h0).symm
  have ht_neg : t < 0 := by
    have hMC : M -ᵥ C = (-t) • v := by
      rw [← neg_vsub_eq_vsub_rev C M, ← ht', neg_smul]
    have hMsame : SameRay ℝ ((-t) • v) v := by
      have h := hCMN.wbtw.sameRay_vsub
      rw [← hv_def] at h
      rwa [hMC] at h
    have h := (sameRay_smul_left_iff_of_ne (v := v) hv_ne (r := -t) (neg_ne_zero.mpr ht_ne)).mp hMsame
    linarith
  have hCnorm : ‖C -ᵥ M‖ = Ω.radius := by
    rw [← dist_eq_norm_vsub V C M]; exact hCM
  have ht_norm : (-t) * ‖v‖ = Ω.radius := by
    have h1 : ‖C -ᵥ M‖ = ‖t • v‖ := by rw [ht']
    rw [norm_smul, Real.norm_eq_abs, abs_of_neg ht_neg] at h1
    linarith [h1.symm ▸ hCnorm]
  -- parametrize D on line MN
  have hDmem : (D -ᵥ M) +ᵥ M ∈ line[ℝ, M, N] := by simpa using hDline
  obtain ⟨s, hs⟩ := vadd_left_mem_affineSpan_pair.mp hDmem
  have hs' : s • v = D -ᵥ M := by rw [hv_def]; exact hs
  have hDNnorm : ‖D -ᵥ N‖ = Γ.radius := by
    rw [← dist_eq_norm_vsub V D N]; exact hDN
  have hDN_eq : D -ᵥ N = (s - 1) • v := by
    rw [← vsub_sub_vsub_cancel_right D N M, ← hs', ← hv_def, sub_smul, one_smul]
  have hs_gt_one : 1 < s := by
    have hDN_ne : D -ᵥ N ≠ 0 := by rw [vsub_ne_zero]; exact hNneD.symm
    have hs1_ne : s - 1 ≠ 0 := by
      intro h
      apply hDN_ne
      rw [hDN_eq, h, zero_smul]
    have hsame : SameRay ℝ v ((s - 1) • v) := by
      have h := hMND.wbtw.sameRay_vsub
      rw [← hv_def] at h
      rwa [hDN_eq] at h
    have h := (sameRay_smul_right_iff_of_ne (v := v) hv_ne hs1_ne).mp hsame
    linarith
  have hs_pos : 0 < s := by linarith
  have hs_norm : s * ‖v‖ = ‖v‖ + Γ.radius := by
    have h1 : ‖D -ᵥ N‖ = ‖(s - 1) • v‖ := by rw [hDN_eq]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (show 0 < s - 1 by linarith)] at h1
    linarith [h1.symm ▸ hDNnorm]
  have hDnorm : ‖D -ᵥ M‖ = ‖v‖ + Γ.radius := by
    rw [← hs', norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos]
    exact hs_norm
  -- P is equidistant from C and D
  have hCP : dist C P = dist D P := by
    have hCP' : dist C (Affine.Simplex.circumcenter (⟨![A, C, D], hACD⟩ : Affine.Triangle ℝ Pt))
        = (⟨![A, C, D], hACD⟩ : Affine.Triangle ℝ Pt).circumradius := by
      simpa using (⟨![A, C, D], hACD⟩ : Affine.Triangle ℝ Pt).dist_circumcenter_eq_circumradius 1
    have hDP' : dist D (Affine.Simplex.circumcenter (⟨![A, C, D], hACD⟩ : Affine.Triangle ℝ Pt))
        = (⟨![A, C, D], hACD⟩ : Affine.Triangle ℝ Pt).circumradius := by
      simpa using (⟨![A, C, D], hACD⟩ : Affine.Triangle ℝ Pt).dist_circumcenter_eq_circumradius 2
    rw [hP, hCP', hDP']
  have hPCD : ‖P -ᵥ C‖ = ‖P -ᵥ D‖ := by
    rw [← dist_eq_norm_vsub V P C, ← dist_eq_norm_vsub V P D]
    rwa [dist_comm P C, dist_comm P D]
  -- expansion
  have hwC : ‖P -ᵥ C‖ ^ 2 = ‖P -ᵥ M‖ ^ 2 - 2 * ⟪P -ᵥ M, C -ᵥ M⟫ + ‖C -ᵥ M‖ ^ 2 := by
    have h := norm_sub_sq_real (P -ᵥ M) (C -ᵥ M)
    rwa [vsub_sub_vsub_cancel_right P C M] at h
  have hwD : ‖P -ᵥ D‖ ^ 2 = ‖P -ᵥ M‖ ^ 2 - 2 * ⟪P -ᵥ M, D -ᵥ M⟫ + ‖D -ᵥ M‖ ^ 2 := by
    have h := norm_sub_sq_real (P -ᵥ M) (D -ᵥ M)
    rwa [vsub_sub_vsub_cancel_right P D M] at h
  have hw_main : 2 * ⟪P -ᵥ M, (D -ᵥ M) - (C -ᵥ M)⟫ = ‖D -ᵥ M‖ ^ 2 - ‖C -ᵥ M‖ ^ 2 := by
    have hsquare : ‖P -ᵥ C‖ ^ 2 = ‖P -ᵥ D‖ ^ 2 := by rw [hPCD]
    rw [hwC, hwD] at hsquare
    have hinner : ⟪P -ᵥ M, (D -ᵥ M) - (C -ᵥ M)⟫
        = ⟪P -ᵥ M, D -ᵥ M⟫ - ⟪P -ᵥ M, C -ᵥ M⟫ := inner_sub_right ..
    rw [hinner]
    linarith
  have hdc : (D -ᵥ M) - (C -ᵥ M) = (s - t) • v := by
    rw [← hs', ← ht', sub_smul]
  have hw_main' : 2 * ⟪P -ᵥ M, (s - t) • v⟫ = (‖v‖ + Γ.radius) ^ 2 - Ω.radius ^ 2 := by
    rw [hdc, hDnorm, hCnorm] at hw_main
    exact hw_main
  rw [real_inner_smul_right] at hw_main'
  -- the scalar relation
  have hst_norm : (s - t) * ‖v‖ = ‖v‖ + Γ.radius + Ω.radius := by
    linarith [hs_norm, ht_norm]
  have hPexp : 2 * ⟪P -ᵥ M, v⟫ = ‖v‖ ^ 2 + ‖v‖ * Γ.radius - ‖v‖ * Ω.radius := by
    have hS : ‖v‖ + Γ.radius + Ω.radius ≠ 0 := by linarith
    have h1 : 2 * (s - t) * ⟪P -ᵥ M, v⟫ = (‖v‖ + Γ.radius) ^ 2 - Ω.radius ^ 2 := by
      linarith [hw_main']
    have h3 : (2 * ⟪P -ᵥ M, v⟫) * (‖v‖ + Γ.radius + Ω.radius)
        = ((‖v‖ + Γ.radius - Ω.radius) * ‖v‖) * (‖v‖ + Γ.radius + Ω.radius) := by
      have e1 : (2 * ⟪P -ᵥ M, v⟫) * (‖v‖ + Γ.radius + Ω.radius)
          = (2 * (s - t) * ⟪P -ᵥ M, v⟫) * ‖v‖ := by
        rw [← hst_norm]; ring
      rw [e1, h1]; ring
    have h4 := mul_right_cancel₀ hS h3
    rw [h4]; ring
  -- expansion for A
  have hAexp : 2 * ⟪A -ᵥ M, v⟫ = Ω.radius ^ 2 + ‖v‖ ^ 2 - Γ.radius ^ 2 := by
    have h1 : ‖A -ᵥ M‖ = Ω.radius := by rw [← dist_eq_norm_vsub V A M]; exact hAM
    have h2 : ‖A -ᵥ N‖ = Γ.radius := by rw [← dist_eq_norm_vsub V A N]; exact hAN
    have h3 : A -ᵥ N = (A -ᵥ M) - v := by
      rw [hv_def, ← vsub_sub_vsub_cancel_right A N M]
    have h := norm_sub_sq_real (A -ᵥ M) v
    rw [← h3, h2, h1] at h
    linarith
  -- the key nonvanishing
  have hPA_ne : ⟪P -ᵥ A, v⟫ ≠ 0 := by
    have hsub : ⟪P -ᵥ A, v⟫ = ⟪P -ᵥ M, v⟫ - ⟪A -ᵥ M, v⟫ := by
      rw [← vsub_sub_vsub_cancel_right P A M, inner_sub_left]
    rw [hsub]
    intro h0
    have hdiff : 2 * ⟪P -ᵥ M, v⟫ - 2 * ⟪A -ᵥ M, v⟫
        = (Γ.radius - Ω.radius) * (‖v‖ + Γ.radius + Ω.radius) := by
      rw [hPexp, hAexp]; ring
    have hzero : 2 * ⟪P -ᵥ M, v⟫ - 2 * ⟪A -ᵥ M, v⟫ = 0 := by
      have : ⟪P -ᵥ M, v⟫ = ⟪A -ᵥ M, v⟫ := by linarith
      rw [this]; ring
    rw [hzero] at hdiff
    have hR0 : 0 < Γ.radius - Ω.radius := by linarith
    have hsum : 0 < ‖v‖ + Γ.radius + Ω.radius := by linarith
    have hpos : 0 < (Γ.radius - Ω.radius) * (‖v‖ + Γ.radius + Ω.radius) := mul_pos hR0 hsum
    linarith
  -- B is not on line A P
  have hB_not : B ∉ line[ℝ, A, P] := by
    intro hBline
    have hmem : (B -ᵥ A) +ᵥ A ∈ line[ℝ, A, P] := by simpa using hBline
    obtain ⟨u, hu⟩ := vadd_left_mem_affineSpan_pair.mp hmem
    have hu_ne : u ≠ 0 := by
      intro hu0
      have h0 : B -ᵥ A = 0 := by rw [← hu, hu0, zero_smul]
      have hBA : B = A := vsub_eq_zero_iff_eq.mp h0
      exact hAB hBA.symm
    have hinner : u * ⟪P -ᵥ A, v⟫ = 0 := by
      have h := congrArg (fun x => ⟪x, v⟫) hu
      simp only [real_inner_smul_left] at h
      rw [hAB_v] at h
      linarith [h]
    rcases mul_eq_zero.mp hinner with h | h
    · exact hu_ne h
    · exact hPA_ne h
  -- E and F are the second intersections
  have hE_eq : E = Ω.secondInter A (P -ᵥ A) := by
    have h := (Sphere.eq_or_eq_secondInter_iff_mem_of_mem_affineSpan_pair (s := Ω) (p := A) (q := P) hAΩ hEline).mpr hEΩ
    rcases h with h | h
    · exact absurd h hEA
    · exact h
  have hF_eq : F = Γ.secondInter A (P -ᵥ A) := by
    have h := (Sphere.eq_or_eq_secondInter_iff_mem_of_mem_affineSpan_pair (s := Γ) (p := A) (q := P) hAΓ hFline).mpr hFΓ
    rcases h with h | h
    · exact absurd h hFA
    · exact h
  have hu_ne : P -ᵥ A ≠ 0 := by
    intro h0
    apply hPA_ne
    rw [h0, inner_zero_left]
  have hEF : E ≠ F := by
    intro hEF0
    have hd := Sphere.secondInter_vsub_secondInter Ω Γ A (P -ᵥ A)
    rw [← hE_eq, ← hF_eq, hEF0, vsub_self] at hd
    -- hd : 0 = (2 * ⟪P-A, Ω.center -ᵥ Γ.center⟫ / ⟪P-A, P-A⟫) • (P-A)
    have hc : (2 * ⟪P -ᵥ A, Ω.center -ᵥ Γ.center⟫ / ⟪P -ᵥ A, P -ᵥ A⟫) = 0 := by
      rcases smul_eq_zero.mp hd.symm with h | h
      · exact h
      · exact absurd h hu_ne
    rw [hΩc, hΓc] at hc
    have hnum : 2 * ⟪P -ᵥ A, M -ᵥ N⟫ = 0 := by
      rcases div_eq_zero_iff.mp hc with h | h
      · exact h
      · exact absurd (inner_self_eq_zero.mp h) hu_ne
    rw [← neg_vsub_eq_vsub_rev N M, inner_neg_right, ← hv_def] at hnum
    have : ⟪P -ᵥ A, v⟫ = 0 := by linarith
    exact hPA_ne this
  -- assemble
  have hnotcol : ¬ Collinear ℝ ({B, E, F} : Set Pt) := by
    intro hcol
    have hBmem : B ∈ line[ℝ, E, F] :=
      hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hEF
    have hle : line[ℝ, E, F] ≤ line[ℝ, A, P] := affineSpan_pair_le_of_mem_of_mem hEline hFline
    exact hB_not (hle hBmem)
  exact affineIndependent_iff_not_collinear_set.mpr hnotcol

