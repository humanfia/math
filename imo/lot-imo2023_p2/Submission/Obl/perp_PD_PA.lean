import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.perp_PD_PA`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.perp_PD_PA`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/perp_PD_PA/`
belong to this obligation.
-/

open scoped EuclideanGeometry RealInnerProductSpace Real
open EuclideanGeometry

namespace Submission.Obl.perp_PD_PA

variable {V : Type*} {Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace Pt] [NormedAddTorsor V Pt] [Fact (Module.finrank ℝ V = 2)]
  [Module.Oriented ℝ V (Fin 2)]

/-- Positivity of an inner product from an acute unoriented angle. -/
lemma inner_pos_of_angle_lt_pi_div_two {x y : V} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : InnerProductGeometry.angle x y < π / 2) : 0 < inner ℝ x y := by
  have hcos : 0 < Real.cos (InnerProductGeometry.angle x y) := by
    apply Real.cos_pos_of_mem_Ioo
    refine ⟨?_, h⟩
    have h0 := InnerProductGeometry.angle_nonneg x y
    linarith [Real.pi_pos]
  have hnorm : 0 < ‖x‖ * ‖y‖ := mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy)
  have hc := InnerProductGeometry.cos_angle_mul_norm_mul_norm x y
  rw [← hc]
  exact mul_pos hcos hnorm

/-- A point of a sphere on the line through another point of the sphere is the second
intersection, hence equals a given point of the sphere when the line is not tangent. -/
lemma secondInter_eq_of_mem {s : EuclideanGeometry.Sphere Pt} {p q : Pt}
    (hp : p ∈ s) (hq : q ∈ s) : s.secondInter p (q -ᵥ p) = q := by
  by_cases hpq : q = p
  · subst hpq; simp
  have hpq' : (q -ᵥ p : V) ≠ 0 := by rwa [Ne, vsub_eq_zero_iff_eq]
  rw [Sphere.secondInter_eq_lineMap]
  have hd : ‖q -ᵥ s.center‖ = ‖p -ᵥ s.center‖ := by
    rw [← dist_eq_norm_vsub, ← dist_eq_norm_vsub]
    exact (mem_sphere.1 hq).trans (mem_sphere.1 hp).symm
  have hinner : 2 * inner ℝ (q -ᵥ p) (p -ᵥ s.center) = - ‖q -ᵥ p‖ ^ 2 := by
    have hsplit : q -ᵥ s.center = (q -ᵥ p) + (p -ᵥ s.center) := by
      rw [vsub_add_vsub_cancel]
    have hsq : ‖q -ᵥ s.center‖ ^ 2 = ‖p -ᵥ s.center‖ ^ 2 := by rw [hd]
    rw [hsplit, norm_add_sq_real] at hsq
    nlinarith [real_inner_comm (q -ᵥ p) (p -ᵥ s.center)]
  have hparam : -2 * inner ℝ (q -ᵥ p) (p -ᵥ s.center) / inner ℝ (q -ᵥ p) (q -ᵥ p) = 1 := by
    rw [real_inner_self_eq_norm_sq]
    have h2 : ‖q -ᵥ p‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hpq')
    field_simp
    linarith
  rw [hparam, AffineMap.lineMap_apply_one]

/-- Two nonzero vectors orthogonal to the same nonzero vector in a plane are parallel. -/
lemma exists_smul_of_inner_eq_zero {x y z : V} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : inner ℝ y x = 0) (hxz : inner ℝ z x = 0) : ∃ r : ℝ, z = r • y := by
  have hpi : ((π / 2 : ℝ) : Real.Angle) + ((π / 2 : ℝ) : Real.Angle) = π := by
    rw [← Real.Angle.coe_add]
    norm_num
  have h0 : ((π / 2 : ℝ) : Real.Angle) + (((-π / 2 : ℝ)) : Real.Angle) = 0 := by
    rw [← Real.Angle.coe_add, show (π / 2 : ℝ) + (-π / 2) = 0 by ring, Real.Angle.coe_zero]
  have h0' : (((-π / 2 : ℝ)) : Real.Angle) + ((π / 2 : ℝ) : Real.Angle) = 0 := by
    rw [← Real.Angle.coe_add, show (-π / 2 : ℝ) + π / 2 = 0 by ring, Real.Angle.coe_zero]
  have hneg : (((-π / 2 : ℝ)) : Real.Angle) + (((-π / 2 : ℝ)) : Real.Angle) = π := by
    rw [← Real.Angle.coe_add, show (-π / 2 : ℝ) + (-π / 2) = -π by ring,
      Real.Angle.coe_neg, Real.Angle.neg_coe_pi]
  have h1 : EuclideanGeometry.o.oangle y x = ((π / 2 : ℝ) : Real.Angle) ∨
      EuclideanGeometry.o.oangle y x = (((-π / 2 : ℝ)) : Real.Angle) := by
    rcases (Orientation.eq_zero_or_oangle_eq_iff_inner_eq_zero (o := EuclideanGeometry.o)
      (x := y) (y := x)).2 hxy with h | h | h | h
    · exact absurd h hy
    · exact absurd h hx
    · exact Or.inl h
    · exact Or.inr h
  have h2 : EuclideanGeometry.o.oangle z x = ((π / 2 : ℝ) : Real.Angle) ∨
      EuclideanGeometry.o.oangle z x = (((-π / 2 : ℝ)) : Real.Angle) := by
    rcases (Orientation.eq_zero_or_oangle_eq_iff_inner_eq_zero (o := EuclideanGeometry.o)
      (x := z) (y := x)).2 hxz with h | h | h | h
    · exact absurd h hz
    · exact absurd h hx
    · exact Or.inl h
    · exact Or.inr h
  have h2' : EuclideanGeometry.o.oangle x z = ((π / 2 : ℝ) : Real.Angle) ∨
      EuclideanGeometry.o.oangle x z = (((-π / 2 : ℝ)) : Real.Angle) := by
    rcases h2 with h | h
    · right
      rw [Orientation.oangle_rev (o := EuclideanGeometry.o) z x, h, ← Real.Angle.coe_neg]
      congr 1
      ring
    · left
      rw [Orientation.oangle_rev (o := EuclideanGeometry.o) z x, h,
        show (-π / 2 : ℝ) = -(π / 2) by ring, Real.Angle.coe_neg, neg_neg]
  have hadd : EuclideanGeometry.o.oangle y z =
      EuclideanGeometry.o.oangle y x + EuclideanGeometry.o.oangle x z :=
    (Orientation.oangle_add (o := EuclideanGeometry.o) hy hx hz).symm
  have hmem : EuclideanGeometry.o.oangle y z = 0 ∨ EuclideanGeometry.o.oangle y z = π := by
    rcases h1 with h1 | h1 <;> rcases h2' with h2 | h2 <;>
      rw [hadd, h1, h2]
    · exact Or.inr hpi
    · exact Or.inl h0
    · exact Or.inl h0'
    · exact Or.inr hneg
  rcases (Orientation.oangle_eq_zero_or_eq_pi_iff_right_eq_smul (o := EuclideanGeometry.o)
    (x := y) (y := z)).1 hmem with h | ⟨r, hr⟩
  · exact absurd h hy
  · exact ⟨r, hr⟩

/-- A point on a line through `p` and `q`. -/
lemma exists_smul_vsub_of_mem_line {p q r : Pt} (h : r ∈ line[ℝ, p, q]) :
    ∃ t : ℝ, t • (q -ᵥ p) = r -ᵥ p := by
  have hv : (r -ᵥ p) +ᵥ p ∈ line[ℝ, p, q] := by simpa using h
  simpa using (vadd_left_mem_affineSpan_pair (k := ℝ) (p₁ := p) (p₂ := q) (v := r -ᵥ p)).1 hv

/-- Two points of an affine subspace parallel to a line. -/
lemma exists_smul_vsub_of_mem_parallel {p q r s : Pt} {T : AffineSubspace ℝ Pt}
    (hpar : AffineSubspace.Parallel T line[ℝ, p, q]) (hr : r ∈ T) (hs : s ∈ T) :
    ∃ k : ℝ, k • (q -ᵥ p) = s -ᵥ r := by
  have hv : s -ᵥ r ∈ T.direction :=
    (AffineSubspace.vsub_right_mem_direction_iff_mem hr s).2 hs
  rw [hpar.direction_eq, direction_affineSpan, vectorSpan_pair_rev] at hv
  simpa using (Submodule.mem_span_singleton.1 hv)

end Submission.Obl.perp_PD_PA

open Submission.Obl.perp_PD_PA

theorem Submission.perp_PD_PA : ∀ (V : Type*) (Pt : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt] [NormedAddTorsor V Pt] [Fact (Module.finrank ℝ V = 2)] [Module.Oriented ℝ V (Fin 2)] (A B C D E L S P : Pt) (Ω ω : EuclideanGeometry.Sphere Pt) (perp_A_BC prll_D_BC : AffineSubspace ℝ Pt) (h_ABC : AffineIndependent ℝ ![A, B, C]) (h_acute_ABC : (⟨![A, B, C], h_ABC⟩ : Affine.Triangle ℝ Pt).AcuteAngled) (h_AB_lt_BC : dist A B < dist A C) (h_Ω : {A, B, C} ⊆ (Ω : Set Pt)) (h_S_Ω : dist S C = dist S B ∧ S ∈ (Ω : Set Pt)) (h_S_A : (EuclideanGeometry.oangle C B S).sign = (EuclideanGeometry.oangle C B A).sign) (h_perp_A_BC : perp_A_BC.direction ⟂ line[ℝ, B, C].direction ∧ A ∈ perp_A_BC) (h_D : D ∈ (perp_A_BC : Set Pt) ∩ line[ℝ, B, S]) (h_E : E ∈ (perp_A_BC : Set Pt) ∩ (Ω : Set Pt)) (h_E_ne_A : E ≠ A) (h_prll_D_BC : D ∈ prll_D_BC ∧ AffineSubspace.Parallel prll_D_BC line[ℝ, B, C]) (h_L : L ∈ (prll_D_BC : Set Pt) ∩ line[ℝ, B, E]) (h_ω : {B, D, L} ⊆ (ω : Set Pt)) (h_P : P ∈ (ω : Set Pt) ∩ (Ω : Set Pt)) (h_P_ne_B : P ≠ B), inner ℝ (A -ᵥ P) (D -ᵥ P) = 0 := by
  intro V Pt _ _ _ _ _ _ A B C D E L S P Ω ω perp_A_BC prll_D_BC
    h_ABC h_acute_ABC h_AB_lt_BC h_Ω h_S_Ω h_S_A h_perp_A_BC h_D h_E h_E_ne_A
    h_prll_D_BC h_L h_ω h_P h_P_ne_B
  -- Basic nondegeneracy
  have hnc : ¬ Collinear ℝ ({A, B, C} : Set Pt) := by
    rwa [← affineIndependent_iff_not_collinear_set]
  have hAB : A ≠ B := ne₁₂_of_not_collinear hnc
  have hAC : A ≠ C := ne₁₃_of_not_collinear hnc
  have hBC : B ≠ C := ne₂₃_of_not_collinear hnc
  -- Sphere memberships
  have hAΩ : A ∈ Ω := Sphere.mem_coe.1 (h_Ω (by simp))
  have hBΩ : B ∈ Ω := Sphere.mem_coe.1 (h_Ω (by simp))
  have hCΩ : C ∈ Ω := Sphere.mem_coe.1 (h_Ω (by simp))
  have hSΩ : S ∈ Ω := Sphere.mem_coe.1 h_S_Ω.2
  have hEΩ : E ∈ Ω := Sphere.mem_coe.1 h_E.2
  have hPΩ : P ∈ Ω := Sphere.mem_coe.1 h_P.2
  have hBω : B ∈ ω := Sphere.mem_coe.1 (h_ω (by simp))
  have hDω : D ∈ ω := Sphere.mem_coe.1 (h_ω (by simp))
  have hLω : L ∈ ω := Sphere.mem_coe.1 (h_ω (by simp))
  have hPω : P ∈ ω := Sphere.mem_coe.1 h_P.1
  -- Acute angles
  have hAcute := (Affine.Triangle.acuteAngled_iff_angle_lt).1 h_acute_ABC
  have hBacute : ∠ A B C < π / 2 := by simpa using hAcute.1
  have hCacute : ∠ B C A < π / 2 := by simpa using hAcute.2.1
  have hinnerB : 0 < inner ℝ (A -ᵥ B) (C -ᵥ B) := by
    refine inner_pos_of_angle_lt_pi_div_two ?_ ?_ (by simpa [EuclideanGeometry.angle] using hBacute)
    · rwa [vsub_ne_zero]
    · rw [Ne, vsub_eq_zero_iff_eq]
      exact fun h => hBC h.symm
  have hinnerC : 0 < inner ℝ (B -ᵥ C) (A -ᵥ C) := by
    refine inner_pos_of_angle_lt_pi_div_two ?_ ?_ (by simpa [EuclideanGeometry.angle] using hCacute)
    · rw [Ne, vsub_eq_zero_iff_eq]
      exact hBC
    · rw [Ne, vsub_eq_zero_iff_eq]
      exact hAC
  -- S differs from B and C
  have hS_ne_B : S ≠ B := by
    intro hSB
    have h1 : dist S C = 0 := by rw [h_S_Ω.1, hSB]; simp
    have h2 : S = C := dist_eq_zero.1 h1
    rw [h2] at hSB
    exact hBC hSB.symm
  have hS_ne_C : S ≠ C := by
    intro hSC
    have h1 : dist S B = 0 := by rw [← h_S_Ω.1, hSC]; simp
    have h2 : S = B := dist_eq_zero.1 h1
    exact hS_ne_B h2
  -- helper: line direction contains C - B
  have hdirBC : C -ᵥ B ∈ line[ℝ, B, C].direction := by
    rw [direction_affineSpan, vectorSpan_pair_rev]
    exact Submodule.mem_span_singleton_self _
  -- D ≠ B
  have hD_ne_B : D ≠ B := by
    intro hDB
    have hBmem : B ∈ perp_A_BC := by rw [← hDB]; exact h_D.1
    have hv : B -ᵥ A ∈ perp_A_BC.direction :=
      (AffineSubspace.vsub_right_mem_direction_iff_mem h_perp_A_BC.2 B).2 hBmem
    have hzero : inner ℝ (B -ᵥ A) (C -ᵥ B) = 0 := h_perp_A_BC.1.inner_eq hv hdirBC
    have hzero' : inner ℝ (A -ᵥ B) (C -ᵥ B) = 0 := by
      rw [← neg_vsub_eq_vsub_rev A B, inner_neg_left] at hzero
      linarith
    linarith
  -- D ≠ A
  have hD_ne_A : D ≠ A := by
    intro hDA
    have hAline : A ∈ line[ℝ, B, S] := by rw [← hDA]; exact h_D.2
    have hcases := (Sphere.eq_or_eq_secondInter_iff_mem_of_mem_affineSpan_pair (s := Ω)
      (p := B) (q := S) hBΩ hAline).mpr hAΩ
    rcases hcases with h | h
    · exact hAB h
    · have hSec : Ω.secondInter B (S -ᵥ B) = S := secondInter_eq_of_mem hBΩ hSΩ
      rw [hSec] at h
      have hdist : dist A C = dist A B := by rw [h]; exact h_S_Ω.1
      linarith
  -- E ≠ B
  have hE_ne_B : E ≠ B := by
    intro hEB
    have hBmem : B ∈ perp_A_BC := by rw [← hEB]; exact h_E.1
    have hv : B -ᵥ A ∈ perp_A_BC.direction :=
      (AffineSubspace.vsub_right_mem_direction_iff_mem h_perp_A_BC.2 B).2 hBmem
    have hzero : inner ℝ (B -ᵥ A) (C -ᵥ B) = 0 := h_perp_A_BC.1.inner_eq hv hdirBC
    have hzero' : inner ℝ (A -ᵥ B) (C -ᵥ B) = 0 := by
      rw [← neg_vsub_eq_vsub_rev A B, inner_neg_left] at hzero
      linarith
    linarith
  -- E ≠ C
  have hE_ne_C : E ≠ C := by
    intro hEC
    have hCmem : C ∈ perp_A_BC := by rw [← hEC]; exact h_E.1
    have hv : C -ᵥ A ∈ perp_A_BC.direction :=
      (AffineSubspace.vsub_right_mem_direction_iff_mem h_perp_A_BC.2 C).2 hCmem
    have hzero : inner ℝ (C -ᵥ A) (C -ᵥ B) = 0 := h_perp_A_BC.1.inner_eq hv hdirBC
    have hzero' : inner ℝ (A -ᵥ C) (B -ᵥ C) = 0 := by
      rw [show (C -ᵥ A : V) = -(A -ᵥ C) from (neg_vsub_eq_vsub_rev A C).symm,
        show (C -ᵥ B : V) = -(B -ᵥ C) from (neg_vsub_eq_vsub_rev B C).symm,
        inner_neg_neg] at hzero
      exact hzero
    have hpos : 0 < inner ℝ (A -ᵥ C) (B -ᵥ C) := by
      simpa [real_inner_comm] using hinnerC
    linarith
  -- L ≠ B
  have hL_ne_B : L ≠ B := by
    intro hLB
    have hBprll : B ∈ prll_D_BC := by rw [← hLB]; exact h_L.1
    obtain ⟨k, hk⟩ := exists_smul_vsub_of_mem_parallel h_prll_D_BC.2 hBprll h_prll_D_BC.1
    obtain ⟨t, ht⟩ := exists_smul_vsub_of_mem_line h_D.2
    have ht0 : t ≠ 0 := by
      intro ht0
      apply hD_ne_B
      rw [ht0, zero_smul] at ht
      exact vsub_eq_zero_iff_eq.1 ht.symm
    have hSspan : ∃ r : ℝ, r • (C -ᵥ B) = S -ᵥ B := by
      refine ⟨k * t⁻¹, ?_⟩
      have h1 : t • (S -ᵥ B) = k • (C -ᵥ B) := by rw [ht, hk]
      have h2 := congrArg (fun v : V => t⁻¹ • v) h1
      simpa [smul_smul, inv_mul_cancel₀ ht0, mul_comm] using h2.symm
    have hSline : S ∈ line[ℝ, B, C] := by
      have hv : (S -ᵥ B) +ᵥ B ∈ line[ℝ, B, C] := by
        rw [vadd_left_mem_affineSpan_pair]
        exact hSspan
      simpa using hv
    have hcases := (Sphere.eq_or_eq_secondInter_iff_mem_of_mem_affineSpan_pair (s := Ω)
      (p := B) (q := C) hBΩ hSline).mpr hSΩ
    rcases hcases with h | h
    · exact hS_ne_B h
    · have hSec : Ω.secondInter B (C -ᵥ B) = C := secondInter_eq_of_mem hBΩ hCΩ
      rw [hSec] at h
      exact hS_ne_C h
  -- L ≠ D
  have hL_ne_D : L ≠ D := by
    intro hLD
    have hDlineBE : D ∈ line[ℝ, B, E] := by rw [← hLD]; exact h_L.2
    obtain ⟨t, ht⟩ := exists_smul_vsub_of_mem_line h_D.2
    obtain ⟨m, hm⟩ := exists_smul_vsub_of_mem_line hDlineBE
    have ht0 : t ≠ 0 := by
      intro ht0
      apply hD_ne_B
      rw [ht0, zero_smul] at ht
      exact vsub_eq_zero_iff_eq.1 ht.symm
    have hm0 : m ≠ 0 := by
      intro hm0
      apply hD_ne_B
      rw [hm0, zero_smul] at hm
      exact vsub_eq_zero_iff_eq.1 hm.symm
    have hEspan : ∃ r : ℝ, r • (S -ᵥ B) = E -ᵥ B := by
      refine ⟨t * m⁻¹, ?_⟩
      have h1 : m • (E -ᵥ B) = t • (S -ᵥ B) := by rw [hm, ht]
      have h2 := congrArg (fun v : V => m⁻¹ • v) h1
      simpa [smul_smul, inv_mul_cancel₀ hm0, mul_comm] using h2.symm
    have hEline : E ∈ line[ℝ, B, S] := by
      have hv : (E -ᵥ B) +ᵥ B ∈ line[ℝ, B, S] := by
        rw [vadd_left_mem_affineSpan_pair]
        exact hEspan
      simpa using hv
    have hcases := (Sphere.eq_or_eq_secondInter_iff_mem_of_mem_affineSpan_pair (s := Ω)
      (p := B) (q := S) hBΩ hEline).mpr hEΩ
    rcases hcases with h | h
    · exact hE_ne_B h
    · have hSec : Ω.secondInter B (S -ᵥ B) = S := secondInter_eq_of_mem hBΩ hSΩ
      rw [hSec] at h
      -- h : E = S; then S lies on the altitude and on the perpendicular bisector
      have hSmem : S ∈ perp_A_BC := by rw [← h]; exact h_E.1
      have hv : S -ᵥ A ∈ perp_A_BC.direction :=
        (AffineSubspace.vsub_right_mem_direction_iff_mem h_perp_A_BC.2 S).2 hSmem
      have hperp : inner ℝ (S -ᵥ A) (C -ᵥ B) = 0 := h_perp_A_BC.1.inner_eq hv hdirBC
      have hSperpbis : S ∈ AffineSubspace.perpBisector B C :=
        (AffineSubspace.mem_perpBisector_iff_dist_eq).2 h_S_Ω.1.symm
      have hSinner : inner ℝ (S -ᵥ B) (C -ᵥ B) = (dist B C) ^ 2 / 2 :=
        (AffineSubspace.mem_perpBisector_iff_inner_eq).1 hSperpbis
      have hSA : (S -ᵥ A : V) = (S -ᵥ B) - (A -ᵥ B) := by
        rw [sub_eq_add_neg, neg_vsub_eq_vsub_rev]
        exact (vsub_add_vsub_cancel S B A).symm
      have hAinner : inner ℝ (A -ᵥ B) (C -ᵥ B) = (dist B C) ^ 2 / 2 := by
        rw [← hSinner]
        have h' := hperp
        rw [hSA, inner_sub_left] at h'
        linarith
      have hAperpbis : A ∈ AffineSubspace.perpBisector B C :=
        (AffineSubspace.mem_perpBisector_iff_inner_eq).2 hAinner
      have hdist : dist A B = dist A C :=
        (AffineSubspace.mem_perpBisector_iff_dist_eq).1 hAperpbis
      linarith
  -- Case split: if P equals A or D the conclusion is immediate
  by_cases hPA : P = A
  · rw [hPA]; simp
  by_cases hPD : P = D
  · rw [hPD]; simp
  -- Main angle chase
  have hAstep : (2 : ℤ) • ∡ D P A = (2 : ℤ) • ∡ D P B + (2 : ℤ) • ∡ B P A := by
    rw [← EuclideanGeometry.oangle_add (p := P) (p₁ := D) (p₂ := B) (p₃ := A)
      (fun h => hPD h.symm) h_P_ne_B.symm (fun h => hPA h.symm)]
    rw [two_zsmul, two_zsmul, two_zsmul]
    abel
  have hBstep : (2 : ℤ) • ∡ D P B = (2 : ℤ) • ∡ D L B :=
    Sphere.two_zsmul_oangle_eq hDω hPω hLω hBω hPD h_P_ne_B hL_ne_D hL_ne_B
  have hCstep : (2 : ℤ) • ∡ B P A = (2 : ℤ) • ∡ B C A :=
    Sphere.two_zsmul_oangle_eq hBΩ hPΩ hCΩ hAΩ h_P_ne_B hPA hBC.symm hAC.symm
  have hDstep : (2 : ℤ) • ∡ D L B = (2 : ℤ) • ∡ C B E := by
    obtain ⟨k, hk⟩ := exists_smul_vsub_of_mem_parallel h_prll_D_BC.2 h_prll_D_BC.1 h_L.1
    obtain ⟨m, hm⟩ := exists_smul_vsub_of_mem_line h_L.2
    have hk0 : k ≠ 0 := by
      intro hk0
      apply hL_ne_D
      rw [hk0, zero_smul] at hk
      exact vsub_eq_zero_iff_eq.1 hk.symm
    have hm0 : m ≠ 0 := by
      intro hm0
      apply hL_ne_B
      rw [hm0, zero_smul] at hm
      exact vsub_eq_zero_iff_eq.1 hm.symm
    have h1 : (D -ᵥ L : V) = (-k) • (C -ᵥ B) := by
      rw [← neg_vsub_eq_vsub_rev L D, neg_smul, hk]
    have h2 : (B -ᵥ L : V) = (-m) • (E -ᵥ B) := by
      rw [← neg_vsub_eq_vsub_rev L B, neg_smul, hm]
    calc (2 : ℤ) • ∡ D L B
        = (2 : ℤ) • EuclideanGeometry.o.oangle (D -ᵥ L) (B -ᵥ L) := rfl
      _ = (2 : ℤ) • EuclideanGeometry.o.oangle ((-k) • (C -ᵥ B)) (B -ᵥ L) := by rw [h1]
      _ = (2 : ℤ) • EuclideanGeometry.o.oangle (C -ᵥ B) (B -ᵥ L) := by
            rw [Orientation.two_zsmul_oangle_smul_left_of_ne_zero (o := EuclideanGeometry.o)
              (x := C -ᵥ B) (y := B -ᵥ L) (r := -k) (neg_ne_zero.2 hk0)]
      _ = (2 : ℤ) • EuclideanGeometry.o.oangle (C -ᵥ B) ((-m) • (E -ᵥ B)) := by rw [h2]
      _ = (2 : ℤ) • EuclideanGeometry.o.oangle (C -ᵥ B) (E -ᵥ B) := by
            rw [Orientation.two_zsmul_oangle_smul_right_of_ne_zero (o := EuclideanGeometry.o)
              (x := C -ᵥ B) (y := E -ᵥ B) (r := -m) (neg_ne_zero.2 hm0)]
      _ = (2 : ℤ) • ∡ C B E := rfl
  have hEstep : (2 : ℤ) • ∡ C B E = (2 : ℤ) • ∡ C A E :=
    Sphere.two_zsmul_oangle_eq hCΩ hBΩ hAΩ hEΩ hBC hE_ne_B.symm hAC h_E_ne_A.symm
  have hFstep : (2 : ℤ) • ∡ C A E = (2 : ℤ) • ∡ C A D := by
    have hvD : D -ᵥ A ∈ perp_A_BC.direction :=
      (AffineSubspace.vsub_right_mem_direction_iff_mem h_perp_A_BC.2 D).2 h_D.1
    have hvE : E -ᵥ A ∈ perp_A_BC.direction :=
      (AffineSubspace.vsub_right_mem_direction_iff_mem h_perp_A_BC.2 E).2 h_E.1
    have hperpD : inner ℝ (D -ᵥ A) (C -ᵥ B) = 0 := h_perp_A_BC.1.inner_eq hvD hdirBC
    have hperpE : inner ℝ (E -ᵥ A) (C -ᵥ B) = 0 := h_perp_A_BC.1.inner_eq hvE hdirBC
    have hx : (C -ᵥ B : V) ≠ 0 := by
      rw [Ne, vsub_eq_zero_iff_eq]; exact fun h => hBC h.symm
    have hy : (D -ᵥ A : V) ≠ 0 := by
      rw [Ne, vsub_eq_zero_iff_eq]; exact hD_ne_A
    have hz : (E -ᵥ A : V) ≠ 0 := by
      rw [Ne, vsub_eq_zero_iff_eq]; exact h_E_ne_A
    obtain ⟨r, hr⟩ := exists_smul_of_inner_eq_zero hx hy hz hperpD hperpE
    have hr0 : r ≠ 0 := by
      intro h0r
      rw [h0r, zero_smul] at hr
      exact hz hr
    calc (2 : ℤ) • ∡ C A E
        = (2 : ℤ) • EuclideanGeometry.o.oangle (C -ᵥ A) (E -ᵥ A) := rfl
      _ = (2 : ℤ) • EuclideanGeometry.o.oangle (C -ᵥ A) (r • (D -ᵥ A)) := by rw [hr]
      _ = (2 : ℤ) • EuclideanGeometry.o.oangle (C -ᵥ A) (D -ᵥ A) := by
            rw [Orientation.two_zsmul_oangle_smul_right_of_ne_zero (o := EuclideanGeometry.o)
              (x := C -ᵥ A) (y := D -ᵥ A) (r := r) hr0]
      _ = (2 : ℤ) • ∡ C A D := rfl
  have hGstep : (2 : ℤ) • ∡ C A E + (2 : ℤ) • ∡ B C A = (π : Real.Angle) := by
    have hCA : (C -ᵥ A : V) ≠ 0 := by
      rw [Ne, vsub_eq_zero_iff_eq]; exact hAC.symm
    have hCB : (C -ᵥ B : V) ≠ 0 := by
      rw [Ne, vsub_eq_zero_iff_eq]; exact fun h => hBC h.symm
    have hEA : (E -ᵥ A : V) ≠ 0 := by
      rw [Ne, vsub_eq_zero_iff_eq]; exact h_E_ne_A
    have hadd : EuclideanGeometry.o.oangle (C -ᵥ A) (C -ᵥ B) +
        EuclideanGeometry.o.oangle (C -ᵥ B) (E -ᵥ A) =
        EuclideanGeometry.o.oangle (C -ᵥ A) (E -ᵥ A) :=
      Orientation.oangle_add (o := EuclideanGeometry.o) hCA hCB hEA
    have hACB : EuclideanGeometry.o.oangle (C -ᵥ A) (C -ᵥ B) = ∡ A C B := by
      show EuclideanGeometry.o.oangle (C -ᵥ A) (C -ᵥ B) =
        EuclideanGeometry.o.oangle (A -ᵥ C) (B -ᵥ C)
      rw [show (A -ᵥ C : V) = -(C -ᵥ A) from (neg_vsub_eq_vsub_rev C A).symm,
        show (B -ᵥ C : V) = -(C -ᵥ B) from (neg_vsub_eq_vsub_rev C B).symm,
        Orientation.oangle_neg_neg]
    have hCAE : ∡ C A E = ∡ A C B + EuclideanGeometry.o.oangle (C -ᵥ B) (E -ᵥ A) := by
      have h1 : ∡ C A E = EuclideanGeometry.o.oangle (C -ᵥ A) (E -ᵥ A) := rfl
      rw [h1, ← hACB]
      exact hadd.symm
    have hδ : EuclideanGeometry.o.oangle (C -ᵥ B) (E -ᵥ A) = ((π / 2 : ℝ) : Real.Angle) ∨
        EuclideanGeometry.o.oangle (C -ᵥ B) (E -ᵥ A) = (((-π / 2 : ℝ)) : Real.Angle) := by
      have h0 : inner ℝ (C -ᵥ B) (E -ᵥ A) = 0 := by
        rw [real_inner_comm]
        exact h_perp_A_BC.1.inner_eq
          ((AffineSubspace.vsub_right_mem_direction_iff_mem h_perp_A_BC.2 E).2 h_E.1) hdirBC
      rcases (Orientation.eq_zero_or_oangle_eq_iff_inner_eq_zero (o := EuclideanGeometry.o)
        (x := C -ᵥ B) (y := E -ᵥ A)).2 h0 with h | h | h | h
      · exact absurd h hCB
      · exact absurd h hEA
      · exact Or.inl h
      · exact Or.inr h
    have hδ2 : (2 : ℤ) • EuclideanGeometry.o.oangle (C -ᵥ B) (E -ᵥ A) = (π : Real.Angle) := by
      rcases hδ with h | h
      · rw [h, two_zsmul, ← Real.Angle.coe_add,
          show (π / 2 : ℝ) + π / 2 = π by ring]
      · rw [h, two_zsmul, ← Real.Angle.coe_add,
          show (-π / 2 : ℝ) + (-π / 2) = -π by ring, Real.Angle.coe_neg,
          Real.Angle.neg_coe_pi]
    have hrev : ∡ A C B + ∡ B C A = 0 := by
      rw [EuclideanGeometry.oangle_rev A C B]
      abel
    have hdist : (2 : ℤ) • (∡ A C B + ∡ B C A) =
        (2 : ℤ) • ∡ A C B + (2 : ℤ) • ∡ B C A := by
      rw [two_zsmul, two_zsmul, two_zsmul]
      abel
    have hB' : (2 : ℤ) • ∡ A C B + (2 : ℤ) • ∡ B C A = 0 := by
      rw [← hdist, hrev, smul_zero]
    have hA' : (2 : ℤ) • ∡ C A E = (2 : ℤ) • ∡ A C B +
        (2 : ℤ) • EuclideanGeometry.o.oangle (C -ᵥ B) (E -ᵥ A) := by
      rw [hCAE, two_zsmul, two_zsmul, two_zsmul]
      abel
    calc (2 : ℤ) • ∡ C A E + (2 : ℤ) • ∡ B C A
        = ((2 : ℤ) • ∡ A C B + (2 : ℤ) • EuclideanGeometry.o.oangle (C -ᵥ B) (E -ᵥ A)) +
          (2 : ℤ) • ∡ B C A := by rw [hA']
      _ = ((2 : ℤ) • ∡ A C B + (2 : ℤ) • ∡ B C A) +
          (2 : ℤ) • EuclideanGeometry.o.oangle (C -ᵥ B) (E -ᵥ A) := by abel
      _ = 0 + (2 : ℤ) • EuclideanGeometry.o.oangle (C -ᵥ B) (E -ᵥ A) := by rw [hB']
      _ = (2 : ℤ) • EuclideanGeometry.o.oangle (C -ᵥ B) (E -ᵥ A) := zero_add _
      _ = (π : Real.Angle) := hδ2
  have hchase : (2 : ℤ) • ∡ D P A = (π : Real.Angle) := by
    calc (2 : ℤ) • ∡ D P A
        = (2 : ℤ) • ∡ D P B + (2 : ℤ) • ∡ B P A := hAstep
      _ = (2 : ℤ) • ∡ D L B + (2 : ℤ) • ∡ B C A := by rw [hBstep, hCstep]
      _ = (2 : ℤ) • ∡ C B E + (2 : ℤ) • ∡ B C A := by rw [hDstep]
      _ = (2 : ℤ) • ∡ C A E + (2 : ℤ) • ∡ B C A := by rw [hEstep]
      _ = (π : Real.Angle) := hGstep
  rcases Real.Angle.two_zsmul_eq_pi_iff.1 hchase with h | h
  · have hAPD : ∡ A P D = (-π / 2 : ℝ) := by
      rw [EuclideanGeometry.oangle_rev D P A, h,
        show (-π / 2 : ℝ) = -(π / 2) by ring, Real.Angle.coe_neg]
    exact Orientation.inner_eq_zero_of_oangle_eq_neg_pi_div_two (o := EuclideanGeometry.o) hAPD
  · have hAPD : ∡ A P D = (π / 2 : ℝ) := by
      rw [EuclideanGeometry.oangle_rev D P A, h,
        show (-π / 2 : ℝ) = -(π / 2) by ring, Real.Angle.coe_neg, neg_neg]
    exact Orientation.inner_eq_zero_of_oangle_eq_pi_div_two (o := EuclideanGeometry.o) hAPD
