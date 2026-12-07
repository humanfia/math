import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.omega_angle`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.omega_angle`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/omega_angle/`
belong to this obligation.
-/

namespace Submission.Obl.omega_angle

open scoped EuclideanGeometry Real RealInnerProductSpace

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
  [NormedAddTorsor V Pt]

/-- A point of a secant line through two distinct points of a sphere, which itself lies on the
sphere, is one of those two points. -/
lemma eq_or_eq_of_mem_sphere_of_mem_line {s : EuclideanGeometry.Sphere Pt} {p q p' : Pt}
    (hp : p ∈ s) (hp' : p' ∈ line[ℝ, p, q]) (hp's : p' ∈ s) (hq : q ∈ s) (hpq : p ≠ q) :
    p' = p ∨ p' = q := by
  have h1 := (EuclideanGeometry.Sphere.eq_or_eq_secondInter_iff_mem_of_mem_affineSpan_pair
    (s := s) (p := p) (q := q) hp hp').mpr hp's
  have h2 := (EuclideanGeometry.Sphere.eq_or_eq_secondInter_iff_mem_of_mem_affineSpan_pair
    (s := s) (p := p) (q := q) hp (right_mem_affineSpan_pair ℝ p q)).mpr hq
  rcases h1 with h1 | h1
  · exact Or.inl h1
  · rcases h2 with h2 | h2
    · exact absurd h2.symm hpq
    · exact Or.inr (h1.trans h2.symm)

/-- If `A` and `B` both lie in an affine subspace whose direction is perpendicular to the line
`BC`, then the vector `A - B` is orthogonal to `C - B`. -/
lemma inner_vsub_eq_zero_of_mem_perp {A B C : Pt} {p : AffineSubspace ℝ Pt}
    (hA : A ∈ p) (hB : B ∈ p) (hperp : p.direction ⟂ line[ℝ, B, C].direction) :
    ⟪A -ᵥ B, C -ᵥ B⟫ = 0 := by
  have hle : line[ℝ, A, B] ≤ p := affineSpan_pair_le_of_mem_of_mem hA hB
  have hAB : A -ᵥ B ∈ p.direction :=
    AffineSubspace.direction_le hle (AffineSubspace.vsub_mem_direction
      (left_mem_affineSpan_pair ℝ A B) (right_mem_affineSpan_pair ℝ A B))
  have hBC : C -ᵥ B ∈ (line[ℝ, B, C]).direction :=
    AffineSubspace.vsub_mem_direction (right_mem_affineSpan_pair ℝ B C)
      (left_mem_affineSpan_pair ℝ B C)
  exact hperp.inner_eq hAB hBC

/-- If `A` and `B` both lie in an affine subspace whose direction is perpendicular to the line
`BC`, then the angle `ABC` is a right angle. -/
lemma angle_eq_pi_div_two_of_mem_perp {A B C : Pt} {p : AffineSubspace ℝ Pt}
    (hA : A ∈ p) (hB : B ∈ p) (hperp : p.direction ⟂ line[ℝ, B, C].direction) :
    EuclideanGeometry.angle A B C = π / 2 := by
  rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
  exact inner_vsub_eq_zero_of_mem_perp hA hB hperp

/-- If `S` is equidistant from `B` and `C` and `A`, `S` both lie in an affine subspace whose
direction is perpendicular to the line `BC`, then `A` is also equidistant from `B` and `C`. -/
lemma dist_eq_of_mem_perp_of_dist_eq {A S B C : Pt} {p : AffineSubspace ℝ Pt}
    (hA : A ∈ p) (hS : S ∈ p) (hperp : p.direction ⟂ line[ℝ, B, C].direction)
    (h : dist S B = dist S C) : dist A B = dist A C := by
  have hinner : ⟪S -ᵥ A, C -ᵥ B⟫ = 0 := by
    have hSA : S -ᵥ A ∈ p.direction := AffineSubspace.vsub_mem_direction hS hA
    have hBC : C -ᵥ B ∈ (line[ℝ, B, C]).direction :=
      AffineSubspace.vsub_mem_direction (right_mem_affineSpan_pair ℝ B C)
        (left_mem_affineSpan_pair ℝ B C)
    exact hperp.inner_eq hSA hBC
  have hSbis : S ∈ AffineSubspace.perpBisector B C := by
    rw [AffineSubspace.mem_perpBisector_iff_dist_eq]
    exact h
  have hv : S -ᵥ A ∈ (AffineSubspace.perpBisector B C).direction := by
    rw [AffineSubspace.direction_perpBisector]
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hinner
  have hAbis : A ∈ AffineSubspace.perpBisector B C := by
    have hneg : -(S -ᵥ A) ∈ (AffineSubspace.perpBisector B C).direction := Submodule.neg_mem _ hv
    have hpt : -(S -ᵥ A) +ᵥ S = A := by
      rw [neg_vsub_eq_vsub_rev, vsub_vadd]
    rw [← hpt]
    exact AffineSubspace.vadd_mem_of_mem_direction hneg hSbis
  exact (AffineSubspace.mem_perpBisector_iff_dist_eq).mp hAbis

end Submission.Obl.omega_angle

open scoped Real

theorem Submission.omega_angle : ∀ (V : Type*) (Pt : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt] [NormedAddTorsor V Pt] [Fact (Module.finrank ℝ V = 2)] [Module.Oriented ℝ V (Fin 2)] (A B C D E L S P : Pt) (Ω ω : EuclideanGeometry.Sphere Pt) (perp_A_BC prll_D_BC : AffineSubspace ℝ Pt) (h_ABC : AffineIndependent ℝ ![A, B, C]) (h_acute_ABC : (⟨![A, B, C], h_ABC⟩ : Affine.Triangle ℝ Pt).AcuteAngled) (h_AB_lt_BC : dist A B < dist A C) (h_Ω : {A, B, C} ⊆ (Ω : Set Pt)) (h_S_Ω : dist S C = dist S B ∧ S ∈ (Ω : Set Pt)) (h_S_A : (EuclideanGeometry.oangle C B S).sign = (EuclideanGeometry.oangle C B A).sign) (h_perp_A_BC : perp_A_BC.direction ⟂ line[ℝ, B, C].direction ∧ A ∈ perp_A_BC) (h_D : D ∈ (perp_A_BC : Set Pt) ∩ line[ℝ, B, S]) (h_E : E ∈ (perp_A_BC : Set Pt) ∩ (Ω : Set Pt)) (h_E_ne_A : E ≠ A) (h_prll_D_BC : D ∈ prll_D_BC ∧ AffineSubspace.Parallel prll_D_BC line[ℝ, B, C]) (h_L : L ∈ (prll_D_BC : Set Pt) ∩ line[ℝ, B, E]) (h_ω : {B, D, L} ⊆ (ω : Set Pt)) (h_P : P ∈ (ω : Set Pt) ∩ (Ω : Set Pt)) (h_P_ne_B : P ≠ B), (2 : ℤ) • EuclideanGeometry.oangle B P D = (2 : ℤ) • EuclideanGeometry.oangle B L D := by
  intro V Pt hV1 hV2 hPt1 hPt2 hV5 hV6 A B C D E L S P Ω ω perp_A_BC prll_D_BC
    h_ABC h_acute_ABC h_AB_lt_BC h_Ω h_S_Ω h_S_A h_perp_A_BC h_D h_E h_E_ne_A
    h_prll_D_BC h_L h_ω h_P h_P_ne_B
  -- membership in the two circles
  have hA_Ω : A ∈ Ω := h_Ω (by simp)
  have hB_Ω : B ∈ Ω := h_Ω (by simp)
  have hC_Ω : C ∈ Ω := h_Ω (by simp)
  have hB_ω : B ∈ ω := h_ω (by simp)
  have hD_ω : D ∈ ω := h_ω (by simp)
  have hL_ω : L ∈ ω := h_ω (by simp)
  have hP_ω : P ∈ ω := h_P.1
  have hP_Ω : P ∈ Ω := h_P.2
  -- distinctness of the vertices of `ABC`
  have hA_ne_B : A ≠ B := by
    have := h_ABC.injective.ne (by decide : (0 : Fin 3) ≠ 1)
    simpa using this
  have hB_ne_C : B ≠ C := by
    have := h_ABC.injective.ne (by decide : (1 : Fin 3) ≠ 2)
    simpa using this
  have hA_ne_C : A ≠ C := by
    have := h_ABC.injective.ne (by decide : (0 : Fin 3) ≠ 2)
    simpa using this
  -- `S` is distinct from `B` and `C`
  have hS_ne_B : S ≠ B := by
    intro h
    have hBC : dist B C = 0 := by simpa [h] using h_S_Ω.1
    exact hB_ne_C (dist_eq_zero.mp hBC)
  have hS_ne_C : S ≠ C := by
    intro h
    have hCB : dist C B = 0 := by simpa [h] using h_S_Ω.1.symm
    exact hB_ne_C (dist_eq_zero.mp hCB).symm
  -- `D ≠ B` from acuteness
  have hD_ne_B : D ≠ B := by
    intro hDB
    have hBperp : B ∈ perp_A_BC := hDB ▸ h_D.1
    have hangle : EuclideanGeometry.angle A B C = π / 2 :=
      Submission.Obl.omega_angle.angle_eq_pi_div_two_of_mem_perp h_perp_A_BC.2 hBperp
        h_perp_A_BC.1
    have hacute : EuclideanGeometry.angle A B C < π / 2 := by
      have := h_acute_ABC 0 1 2 (by decide) (by decide) (by decide)
      simpa using this
    linarith
  -- `D ≠ S` from the perpendicular bisector of `BC`
  have hD_ne_S : D ≠ S := by
    intro hDS
    have hSperp : S ∈ perp_A_BC := hDS ▸ h_D.1
    have hdist : dist S B = dist S C := h_S_Ω.1.symm
    have h := Submission.Obl.omega_angle.dist_eq_of_mem_perp_of_dist_eq h_perp_A_BC.2 hSperp
      h_perp_A_BC.1 hdist
    linarith
  -- `P ≠ D`: otherwise `D` would be a third point of `Ω` on the secant `BS`
  have hP_ne_D : P ≠ D := by
    intro hPD
    have hD_Ω : D ∈ Ω := hPD ▸ hP_Ω
    have hres := Submission.Obl.omega_angle.eq_or_eq_of_mem_sphere_of_mem_line (s := Ω)
      hB_Ω h_D.2 hD_Ω h_S_Ω.2 (Ne.symm hS_ne_B)
    rcases hres with h | h
    · exact hD_ne_B h
    · exact hD_ne_S h
  -- `L ≠ B`: otherwise `S` would be a third point of `Ω` on the secant `BC`
  have hL_ne_B : L ≠ B := by
    intro hLB
    have hB_prll : B ∈ prll_D_BC := hLB ▸ h_L.1
    have hline_le : line[ℝ, B, D] ≤ prll_D_BC :=
      affineSpan_pair_le_of_mem_of_mem hB_prll h_prll_D_BC.1
    have hdir_le : (line[ℝ, B, D]).direction ≤ (line[ℝ, B, C]).direction := by
      rw [← h_prll_D_BC.2.direction_eq]
      exact AffineSubspace.direction_le hline_le
    have hline_eq : line[ℝ, B, D] = line[ℝ, B, S] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ B S) h_D.2
        (Ne.symm hD_ne_B)
    have hSB_mem : S -ᵥ B ∈ (line[ℝ, B, C]).direction := by
      have h1 : S -ᵥ B ∈ (line[ℝ, B, S]).direction :=
        AffineSubspace.vsub_mem_direction (right_mem_affineSpan_pair ℝ B S)
          (left_mem_affineSpan_pair ℝ B S)
      rw [← hline_eq] at h1
      exact hdir_le h1
    have hmem : S -ᵥ B ∈ vectorSpan ℝ ({B, C} : Set Pt) := by
      rw [← direction_affineSpan]
      exact hSB_mem
    obtain ⟨r, hr⟩ := mem_vectorSpan_pair_rev.mp hmem
    have hS_line : S ∈ line[ℝ, B, C] := by
      have hpt : r • (C -ᵥ B) +ᵥ B = S := by rw [hr, vsub_vadd]
      rw [← hpt]
      exact smul_vsub_vadd_mem_affineSpan_pair r B C
    have hres := Submission.Obl.omega_angle.eq_or_eq_of_mem_sphere_of_mem_line (s := Ω)
      hB_Ω hS_line h_S_Ω.2 hC_Ω hB_ne_C
    rcases hres with h | h
    · exact hS_ne_B h
    · exact hS_ne_C h
  -- `L ≠ D`: otherwise `E` would be a third point of `Ω` on the secant `BS`
  have hL_ne_D : L ≠ D := by
    intro hLD
    have hD_lineBE : D ∈ line[ℝ, B, E] := hLD ▸ h_L.2
    have hline_eq : line[ℝ, B, D] = line[ℝ, B, E] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ B E) hD_lineBE
        (Ne.symm hD_ne_B)
    have hline_eq' : line[ℝ, B, D] = line[ℝ, B, S] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ B S) h_D.2
        (Ne.symm hD_ne_B)
    have hE_lineBS : E ∈ line[ℝ, B, S] := by
      have h1 : E ∈ line[ℝ, B, E] := right_mem_affineSpan_pair ℝ B E
      rw [← hline_eq] at h1
      rwa [hline_eq'] at h1
    have hres := Submission.Obl.omega_angle.eq_or_eq_of_mem_sphere_of_mem_line (s := Ω)
      hB_Ω hE_lineBS h_E.2 h_S_Ω.2 (Ne.symm hS_ne_B)
    rcases hres with h | h
    · -- `E = B` makes `D ∈ line[ℝ, B, B] = {B}`
      have : D = B := by
        have h1 := hD_lineBE
        rw [h] at h1
        simpa using h1
      exact hD_ne_B this
    · -- `E = S` puts `S` on both the altitude from `A` and the perpendicular bisector of `BC`
      have hSperp : S ∈ perp_A_BC := h ▸ h_E.1
      have hdist : dist S B = dist S C := h_S_Ω.1.symm
      have := Submission.Obl.omega_angle.dist_eq_of_mem_perp_of_dist_eq h_perp_A_BC.2 hSperp
        h_perp_A_BC.1 hdist
      linarith
  exact EuclideanGeometry.Sphere.two_zsmul_oangle_eq (s := ω) hB_ω hP_ω hL_ω hD_ω
    h_P_ne_B hP_ne_D hL_ne_B hL_ne_D
