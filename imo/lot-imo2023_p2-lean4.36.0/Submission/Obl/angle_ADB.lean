import Mathlib
import ChallengeDeps
import Submission.Obl.omega_angle
set_option linter.unusedVariables false

/-!
# `Submission.angle_ADB`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.angle_ADB`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/angle_ADB/`
belong to this obligation.
-/

open scoped EuclideanGeometry RealInnerProductSpace Real

theorem Submission.angle_ADB : ∀ (V : Type*) (Pt : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt] [NormedAddTorsor V Pt] [Fact (Module.finrank ℝ V = 2)] [Module.Oriented ℝ V (Fin 2)] (A B C D E L S P : Pt) (Ω ω : EuclideanGeometry.Sphere Pt) (perp_A_BC prll_D_BC : AffineSubspace ℝ Pt) (h_ABC : AffineIndependent ℝ ![A, B, C]) (h_acute_ABC : (⟨![A, B, C], h_ABC⟩ : Affine.Triangle ℝ Pt).AcuteAngled) (h_AB_lt_BC : dist A B < dist A C) (h_Ω : {A, B, C} ⊆ (Ω : Set Pt)) (h_S_Ω : dist S C = dist S B ∧ S ∈ (Ω : Set Pt)) (h_S_A : (EuclideanGeometry.oangle C B S).sign = (EuclideanGeometry.oangle C B A).sign) (h_perp_A_BC : perp_A_BC.direction ⟂ line[ℝ, B, C].direction ∧ A ∈ perp_A_BC) (h_D : D ∈ (perp_A_BC : Set Pt) ∩ line[ℝ, B, S]) (h_E : E ∈ (perp_A_BC : Set Pt) ∩ (Ω : Set Pt)) (h_E_ne_A : E ≠ A) (h_prll_D_BC : D ∈ prll_D_BC ∧ AffineSubspace.Parallel prll_D_BC line[ℝ, B, C]) (h_L : L ∈ (prll_D_BC : Set Pt) ∩ line[ℝ, B, E]) (h_ω : {B, D, L} ⊆ (ω : Set Pt)) (h_P : P ∈ (ω : Set Pt) ∩ (Ω : Set Pt)) (h_P_ne_B : P ≠ B), (2 : ℤ) • EuclideanGeometry.oangle A D B = - EuclideanGeometry.oangle B A C := by
  intro V Pt _ _ _ _ _ _ A B C D E L S P Ω ω perp_A_BC prll_D_BC h_ABC h_acute_ABC h_AB_lt_BC h_Ω h_S_Ω h_S_A h_perp_A_BC h_D h_E h_E_ne_A h_prll_D_BC h_L h_ω h_P h_P_ne_B
  obtain ⟨hS_dist, hSΩ⟩ := h_S_Ω
  -- membership in `Ω`
  have hAΩ : A ∈ (Ω : Set Pt) := h_Ω (by simp)
  have hBΩ : B ∈ (Ω : Set Pt) := h_Ω (by simp)
  have hCΩ : C ∈ (Ω : Set Pt) := h_Ω (by simp)
  -- the vertices of `ABC` are pairwise distinct
  have hAB : A ≠ B := by
    have := h_ABC.injective.ne (by decide : (0 : Fin 3) ≠ 1)
    simpa using this
  have hAC : A ≠ C := by
    have := h_ABC.injective.ne (by decide : (0 : Fin 3) ≠ 2)
    simpa using this
  have hBC : B ≠ C := by
    have := h_ABC.injective.ne (by decide : (1 : Fin 3) ≠ 2)
    simpa using this
  -- `A`, `B`, `C` are not collinear
  have hnc : ¬ Collinear ℝ ({A, B, C} : Set Pt) := affineIndependent_iff_not_collinear_set.mp h_ABC
  -- `S` differs from `B` and `C`
  have hSB : S ≠ B := by
    intro h
    have h' : dist B C = 0 := by
      have hh := hS_dist
      rw [h] at hh
      simpa using hh
    exact hBC (dist_eq_zero.mp h')
  have hSC : S ≠ C := by
    intro h
    have h' : dist C B = 0 := by
      have hh := hS_dist.symm
      rw [h] at hh
      simpa using hh
    exact hBC (dist_eq_zero.mp h').symm
  -- acuteness in component form
  rw [Affine.Triangle.acuteAngled_iff_angle_lt] at h_acute_ABC
  obtain ⟨hac_ABC, hac_BCA, hac_CAB⟩ := h_acute_ABC
  -- `D ≠ B`
  have hD_ne_B : D ≠ B := by
    intro hDB
    have hBperp : B ∈ perp_A_BC := hDB ▸ h_D.1
    have hright : EuclideanGeometry.angle A B C = π / 2 :=
      Submission.Obl.omega_angle.angle_eq_pi_div_two_of_mem_perp h_perp_A_BC.2 hBperp
        h_perp_A_BC.1
    have hlt : EuclideanGeometry.angle A B C < π / 2 := by
      simpa using hac_ABC
    linarith
  -- `D ≠ S`
  have hD_ne_S : D ≠ S := by
    intro hDS
    have hSperp : S ∈ perp_A_BC := hDS ▸ h_D.1
    have hdist : dist A B = dist A C :=
      Submission.Obl.omega_angle.dist_eq_of_mem_perp_of_dist_eq h_perp_A_BC.2 hSperp
        h_perp_A_BC.1 hS_dist.symm
    linarith
  -- `D ≠ A`
  have hD_ne_A : D ≠ A := by
    intro hDA
    have hAline : A ∈ line[ℝ, B, S] := hDA ▸ h_D.2
    rcases Submission.Obl.omega_angle.eq_or_eq_of_mem_sphere_of_mem_line (s := Ω)
      hBΩ hAline hAΩ hSΩ hSB.symm with h | h
    · exact hAB h
    · have heq : dist A B = dist A C := by
        rw [h]
        exact hS_dist.symm
      linarith

  -- Step 1: the inscribed angle `∡ C S B` equals `∡ C A B`.
  have h2zs : (2 : ℤ) • ∡ C S B = (2 : ℤ) • ∡ C A B :=
    EuclideanGeometry.Sphere.two_zsmul_oangle_eq hCΩ hSΩ hAΩ hBΩ hSC hSB hAC hAB
  have hsign : (∡ C S B).sign = (∡ C A B).sign := by
    rw [← EuclideanGeometry.oangle_swap₂₃_sign C B S,
      ← EuclideanGeometry.oangle_swap₂₃_sign C B A]
    exact congrArg Neg.neg h_S_A
  have hncCAB : ¬ Collinear ℝ ({C, A, B} : Set Pt) := by
    intro h
    apply hnc
    convert h using 1
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hsignCAB : (∡ C A B).sign ≠ 0 := by
    intro h0
    exact hncCAB (EuclideanGeometry.oangle_sign_eq_zero_iff_collinear.mp h0)
  have h1 : ∡ C S B = ∡ C A B := by
    rcases Real.Angle.two_zsmul_eq_iff.mp h2zs with h | h
    · exact h
    · exfalso
      have hs' : (∡ C S B).sign = -(∡ C A B).sign := by
        rw [h, Real.Angle.sign_add_pi]
      have hs : (∡ C A B).sign = -(∡ C A B).sign :=
        hsign.symm.trans hs'
      exact hsignCAB (SignType.neg_eq_self_iff.mp hs.symm)

  -- Step 2: the isosceles relation `∡ C S B = 2 * ∡ O S B` at the centre `O`.
  let O : Pt := Ω.center
  have hOB : dist O B = Ω.radius := EuclideanGeometry.mem_sphere'.mp hBΩ
  have hOC : dist O C = Ω.radius := EuclideanGeometry.mem_sphere'.mp hCΩ
  have hOS : dist O S = Ω.radius := EuclideanGeometry.mem_sphere'.mp hSΩ
  have hrad : Ω.radius ≠ 0 := by
    intro hr
    have h1' : B = O := dist_eq_zero.mp (by rw [dist_comm, hOB, hr])
    have h2' : C = O := dist_eq_zero.mp (by rw [dist_comm, hOC, hr])
    exact hBC (h1'.trans h2'.symm)
  have hO_ne_S : O ≠ S := by
    intro h
    have h' : dist S S = Ω.radius := h ▸ hOS
    rw [dist_self] at h'
    exact hrad h'.symm
  have hO_ne_B : O ≠ B := by
    intro h
    have h' : dist B B = Ω.radius := h ▸ hOB
    rw [dist_self] at h'
    exact hrad h'.symm
  -- central angle
  have hcent : ∡ S O B = (2 : ℤ) • ∡ S C B :=
    EuclideanGeometry.Sphere.oangle_center_eq_two_zsmul_oangle (s := Ω) hSΩ hCΩ hBΩ
      hSC.symm hBC.symm
  -- angle sums of the triangles `SOB` and `SBC`
  have hsumSOB : ∡ S O B + ∡ O B S + ∡ B S O = π :=
    EuclideanGeometry.oangle_add_oangle_add_oangle_eq_pi hO_ne_S hO_ne_B.symm hSB
  have hbase : ∡ O B S = ∡ B S O :=
    EuclideanGeometry.oangle_eq_oangle_of_dist_eq (p₁ := O) (p₂ := B) (p₃ := S)
      (hOB.trans hOS.symm)
  have hbase2 : ∡ S C B = ∡ C B S :=
    EuclideanGeometry.oangle_eq_oangle_of_dist_eq (p₁ := S) (p₂ := C) (p₃ := B) hS_dist
  have hsumSBC : ∡ B S C + ∡ S C B + ∡ C B S = π :=
    EuclideanGeometry.oangle_add_oangle_add_oangle_eq_pi hSB hSC.symm hBC
  -- `2 * ∡ S C B = π - 2 * ∡ O B S`
  have hA : (2 : ℤ) • ∡ S C B = π - (2 : ℤ) • ∡ O B S := by
    rw [← hcent, two_zsmul]
    have h := hsumSOB
    rw [← hbase] at h
    rw [← h]
    abel
  -- `∡ B S C = π - 2 * ∡ S C B`
  have hB : ∡ B S C = π - (2 : ℤ) • ∡ S C B := by
    rw [two_zsmul]
    have h := hsumSBC
    rw [← hbase2] at h
    rw [← h]
    abel
  -- hence `∡ B S C = 2 * ∡ O B S`
  have hC : ∡ B S C = (2 : ℤ) • ∡ O B S := by
    rw [hB, hA]
    abel
  have hrev : ∡ O S B = -∡ O B S := by
    rw [EuclideanGeometry.oangle_rev B S O, hbase]
  have h3 : (2 : ℤ) • ∡ O S B = ∡ C S B := by
    rw [hrev, zsmul_neg, ← hC, EuclideanGeometry.oangle_rev B S C]

  -- Step 3: `2 * ∡ A D B = 2 * ∡ O S B`, by parallelism.
  have hrot : EuclideanGeometry.oangle A D S = EuclideanGeometry.o.oangle (A -ᵥ D) (S -ᵥ D) := rfl
  -- `A -ᵥ D` is orthogonal to `C -ᵥ B`
  have hinner1 : ⟪C -ᵥ B, A -ᵥ D⟫ = 0 := by
    have h0 : ⟪A -ᵥ D, C -ᵥ B⟫ = 0 := by
      have hmemA : A -ᵥ D ∈ perp_A_BC.direction :=
        AffineSubspace.vsub_mem_direction h_perp_A_BC.2 h_D.1
      have hmemC : C -ᵥ B ∈ (line[ℝ, B, C]).direction :=
        AffineSubspace.vsub_mem_direction (right_mem_affineSpan_pair ℝ B C)
          (left_mem_affineSpan_pair ℝ B C)
      exact h_perp_A_BC.1.inner_eq hmemA hmemC
    rwa [real_inner_comm] at h0
  -- `O -ᵥ S` is orthogonal to `C -ᵥ B`
  have hinner2 : ⟪C -ᵥ B, O -ᵥ S⟫ = 0 := by
    have hObis : O ∈ AffineSubspace.perpBisector B C := by
      rw [AffineSubspace.mem_perpBisector_iff_dist_eq]
      rw [hOB, hOC]
    have hSbis : S ∈ AffineSubspace.perpBisector B C := by
      rw [AffineSubspace.mem_perpBisector_iff_dist_eq]
      exact hS_dist.symm
    have hmem : O -ᵥ S ∈ (AffineSubspace.perpBisector B C).direction :=
      AffineSubspace.vsub_mem_direction hObis hSbis
    have hmem' : O -ᵥ S ∈ (ℝ ∙ (C -ᵥ B))ᗮ := by
      rwa [← AffineSubspace.direction_perpBisector B C]
    have h0 : ⟪O -ᵥ S, C -ᵥ B⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp hmem'
    rwa [real_inner_comm] at h0
  have hCB : C -ᵥ B ≠ 0 := by
    rw [Ne, vsub_eq_zero_iff_eq]
    exact fun h => hBC h.symm
  have hADv : A -ᵥ D ≠ 0 := by
    rw [Ne, vsub_eq_zero_iff_eq]
    exact hD_ne_A.symm
  have hOSv : O -ᵥ S ≠ 0 := by
    rw [Ne, vsub_eq_zero_iff_eq]
    exact hO_ne_S
  have hSDv : S -ᵥ D ≠ 0 := by
    rw [Ne, vsub_eq_zero_iff_eq]
    exact hD_ne_S.symm
  -- write both `A -ᵥ D` and `O -ᵥ S` as multiples of the same rotation vector
  obtain ⟨r, hr⟩ : ∃ r : ℝ,
      r • EuclideanGeometry.o.rotation (π / 2 : ℝ) (C -ᵥ B) = A -ᵥ D := by
    rcases (Orientation.inner_eq_zero_iff_eq_zero_or_eq_smul_rotation_pi_div_two
      (o := EuclideanGeometry.o) (x := C -ᵥ B) (y := A -ᵥ D)).mp hinner1 with h | h
    · exact absurd h hCB
    · exact h
  have hr0 : r ≠ 0 := by
    intro h0
    exact hADv (by rw [← hr, h0, zero_smul])
  obtain ⟨s, hs⟩ : ∃ s : ℝ,
      s • EuclideanGeometry.o.rotation (π / 2 : ℝ) (C -ᵥ B) = O -ᵥ S := by
    rcases (Orientation.inner_eq_zero_iff_eq_zero_or_eq_smul_rotation_pi_div_two
      (o := EuclideanGeometry.o) (x := C -ᵥ B) (y := O -ᵥ S)).mp hinner2 with h | h
    · exact absurd h hCB
    · exact h
  have hs0 : s ≠ 0 := by
    intro h0
    exact hOSv (by rw [← hs, h0, zero_smul])
  -- `D - ᵥ B` is a multiple of `S -ᵥ B`
  have hmemD : D -ᵥ B ∈ vectorSpan ℝ ({B, S} : Set Pt) := by
    rw [← direction_affineSpan]
    exact AffineSubspace.vsub_mem_direction h_D.2 (left_mem_affineSpan_pair ℝ B S)
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t • (S -ᵥ B) = D -ᵥ B := mem_vectorSpan_pair_rev.mp hmemD
  have hSD : S -ᵥ D = (1 - t) • (S -ᵥ B) := by
    have h1 : S -ᵥ D = (S -ᵥ B) - t • (S -ᵥ B) := by
      rw [← vsub_sub_vsub_cancel_right S D B, ← ht]
    rw [h1, sub_smul, one_smul]
  have ht1 : 1 - t ≠ 0 := by
    intro h0
    exact hSDv (by rw [hSD, h0, zero_smul])
  -- replace `B` by `S` at the vertex `D`
  have hcolBDS : Collinear ℝ ({B, D, S} : Set Pt) := by
    have h := collinear_insert_of_mem_affineSpan_pair (k := ℝ) (p₁ := D) (p₂ := B)
      (p₃ := S) h_D.2
    simpa [Set.insert_comm] using h
  have hstep1 : (2 : ℤ) • ∡ A D B = (2 : ℤ) • ∡ A D S :=
    Collinear.two_zsmul_oangle_eq_right hcolBDS hD_ne_B.symm hD_ne_S.symm
  -- the angle from `AD` to `DS` equals the angle from `OS` to `SB` modulo `π`
  have hstep2 : (2 : ℤ) • ∡ A D S = (2 : ℤ) • ∡ O S B := by
    have hneg : B -ᵥ S = -(S -ᵥ B) := (neg_vsub_eq_vsub_rev S B).symm
    calc (2 : ℤ) • ∡ A D S
        = (2 : ℤ) • EuclideanGeometry.o.oangle (A -ᵥ D) (S -ᵥ D) := rfl
      _ = (2 : ℤ) • EuclideanGeometry.o.oangle
            (r • EuclideanGeometry.o.rotation (π / 2 : ℝ) (C -ᵥ B)) (S -ᵥ D) := by rw [hr]
      _ = (2 : ℤ) • EuclideanGeometry.o.oangle
            (EuclideanGeometry.o.rotation (π / 2 : ℝ) (C -ᵥ B)) (S -ᵥ D) :=
          Orientation.two_zsmul_oangle_smul_left_of_ne_zero (o := EuclideanGeometry.o)
            (x := EuclideanGeometry.o.rotation (π / 2 : ℝ) (C -ᵥ B)) (y := S -ᵥ D) (r := r) hr0
      _ = (2 : ℤ) • EuclideanGeometry.o.oangle
            (EuclideanGeometry.o.rotation (π / 2 : ℝ) (C -ᵥ B))
            ((1 - t) • (S -ᵥ B)) := by rw [hSD]
      _ = (2 : ℤ) • EuclideanGeometry.o.oangle
            (EuclideanGeometry.o.rotation (π / 2 : ℝ) (C -ᵥ B)) (S -ᵥ B) :=
          Orientation.two_zsmul_oangle_smul_right_of_ne_zero (o := EuclideanGeometry.o)
            (x := EuclideanGeometry.o.rotation (π / 2 : ℝ) (C -ᵥ B)) (y := S -ᵥ B) (r := 1 - t) ht1
      _ = (2 : ℤ) • EuclideanGeometry.o.oangle
            (EuclideanGeometry.o.rotation (π / 2 : ℝ) (C -ᵥ B)) (-(S -ᵥ B)) := by
          rw [Orientation.two_zsmul_oangle_neg_right]
      _ = (2 : ℤ) • EuclideanGeometry.o.oangle
            (EuclideanGeometry.o.rotation (π / 2 : ℝ) (C -ᵥ B)) (B -ᵥ S) := by rw [hneg]
      _ = (2 : ℤ) • EuclideanGeometry.o.oangle
            (s • EuclideanGeometry.o.rotation (π / 2 : ℝ) (C -ᵥ B)) (B -ᵥ S) :=
          (Orientation.two_zsmul_oangle_smul_left_of_ne_zero (o := EuclideanGeometry.o)
            (x := EuclideanGeometry.o.rotation (π / 2 : ℝ) (C -ᵥ B)) (y := B -ᵥ S) (r := s) hs0).symm
      _ = (2 : ℤ) • EuclideanGeometry.o.oangle (O -ᵥ S) (B -ᵥ S) := by rw [hs]
      _ = (2 : ℤ) • ∡ O S B := rfl
  have h2 : (2 : ℤ) • ∡ A D B = (2 : ℤ) • ∡ O S B := by
    rw [hstep1, hstep2]

  -- Conclusion
  rw [h2, h3, h1, EuclideanGeometry.oangle_rev B A C]
