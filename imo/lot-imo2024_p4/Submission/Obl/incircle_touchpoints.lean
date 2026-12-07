import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.incircle_touchpoints`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.incircle_touchpoints`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/incircle_touchpoints/`
belong to this obligation.
-/

namespace Submission.Obl.incircle_touchpoints

open Affine EuclideanGeometry Module
open scoped RealInnerProductSpace Affine

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
  [NormedAddTorsor V Pt] [Fact (Module.finrank ℝ V = 2)]

/-- Two orthogonal nonzero vectors in a two-dimensional inner product space span it. -/
lemma span_pair_eq_top {u n : V} (hu : u ≠ 0) (hn : n ≠ 0)
    (huv : inner ℝ u n = 0) : Submodule.span ℝ ({u, n} : Set V) = ⊤ := by
  haveI : FiniteDimensional ℝ V := Module.finite_of_finrank_eq_succ (n := 1) Fact.out
  have hnn : inner ℝ n n ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hn)
  have hli : LinearIndependent ℝ ![u, n] := by
    rw [linearIndependent_fin2]
    refine ⟨by simpa using hn, fun c hc => ?_⟩
    have hc' : c • n = u := by simpa using hc
    have h : inner ℝ (c • n) n = 0 := by rw [hc']; exact huv
    rw [real_inner_smul_left] at h
    have hc0 : c = 0 := by
      rcases mul_eq_zero.mp h with h' | h'
      · exact h'
      · exact absurd h' hnn
    rw [hc0, zero_smul] at hc'
    exact hu hc'.symm
  have hfr : Module.finrank ℝ (Submodule.span ℝ (Set.range ![u, n])) = 2 := by
    rw [finrank_span_eq_card hli]
    simp
  have hset : Set.range ![u, n] = ({u, n} : Set V) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · rintro (rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
  rw [hset] at hfr
  exact Submodule.eq_top_of_finrank_eq (by rw [hfr, (Fact.out : Module.finrank ℝ V = 2)])

/-- Solving the pair of quadratic relations that determine the second intersection point of two
circles through the origin. -/
lemma coeffs_solve {A R Y p q : ℝ} (hA : 0 < A) (hR : 0 < R) (hY : Y ≠ 0)
    (hne : p ≠ 0 ∨ q ≠ 0)
    (h1 : p ^ 2 * A ^ 2 + q ^ 2 * R ^ 2 = 2 * p * A * Y)
    (h2 : p ^ 2 * A ^ 2 + q ^ 2 * R ^ 2 = 2 * q * R ^ 2) :
    p = 2 * Y * R ^ 2 / ((R ^ 2 + Y ^ 2) * A) ∧ q = 2 * Y ^ 2 / (R ^ 2 + Y ^ 2) := by
  have hR0 : R ≠ 0 := ne_of_gt hR
  have hA0 : A ≠ 0 := ne_of_gt hA
  have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
  have hp_ne : p ≠ 0 := by
    intro hp
    rw [hp] at h1
    have h1' : q ^ 2 * R ^ 2 = 0 := by linarith [h1]
    have hq2 : q ^ 2 = 0 := by
      rcases mul_eq_zero.mp h1' with h' | h'
      · exact h'
      · exact absurd h' (ne_of_gt hR2)
    have hq0 : q = 0 := sq_eq_zero_iff.mp hq2
    exact hne.elim (fun h => h hp) (fun h => h hq0)
  have hq : q * R ^ 2 = p * A * Y := by linarith
  have h4 : p * A * (R ^ 2 + Y ^ 2) = 2 * Y * R ^ 2 := by
    have hq2 : (q * R ^ 2) ^ 2 = (p * A * Y) ^ 2 := by rw [hq]
    have h1R : (p ^ 2 * A ^ 2 + q ^ 2 * R ^ 2) * R ^ 2 = (2 * p * A * Y) * R ^ 2 := by
      rw [h1]
    have h3 : p ^ 2 * A ^ 2 * (R ^ 2 + Y ^ 2) = 2 * p * A * Y * R ^ 2 := by
      nlinarith [h1R, hq2]
    have h3' : p * A * (p * A * (R ^ 2 + Y ^ 2)) = p * A * (2 * Y * R ^ 2) := by
      nlinarith [h3]
    exact mul_left_cancel₀ (mul_ne_zero hp_ne hA0) h3'
  have h5 : q * (R ^ 2 + Y ^ 2) = 2 * Y ^ 2 := by
    have hq3 : (q * R ^ 2) * (R ^ 2 + Y ^ 2) = (p * A * Y) * (R ^ 2 + Y ^ 2) := by rw [hq]
    have h4Y : (p * A * Y) * (R ^ 2 + Y ^ 2) = (2 * Y * R ^ 2) * Y := by
      calc (p * A * Y) * (R ^ 2 + Y ^ 2) = Y * (p * A * (R ^ 2 + Y ^ 2)) := by ring
        _ = Y * (2 * Y * R ^ 2) := by rw [h4]
        _ = (2 * Y * R ^ 2) * Y := by ring
    have h6 : (q * (R ^ 2 + Y ^ 2)) * R ^ 2 = (2 * Y ^ 2) * R ^ 2 := by
      nlinarith [hq3, h4Y]
    exact mul_right_cancel₀ (ne_of_gt hR2) h6
  constructor
  · rw [eq_div_iff (by positivity)]
    nlinarith [h4]
  · rw [eq_div_iff (by positivity)]
    exact h5

/-- Metric data of the incircle at its touchpoints, for a triangle `s` with incenter `I` and
insphere `ω`. -/
lemma touchpoint_data (s : Affine.Triangle ℝ Pt) (I : Pt) (ω : EuclideanGeometry.Sphere Pt)
    (hI : s.incenter = I) (hω : s.insphere = ω) :
    dist (s.points 1) (s.touchpoint ∅ 0) = dist (s.points 1) (s.touchpoint ∅ 2) ∧
    dist (s.points 2) (s.touchpoint ∅ 0) = dist (s.points 2) (s.touchpoint ∅ 1) ∧
    dist (s.points 0) (s.touchpoint ∅ 1) = dist (s.points 0) (s.touchpoint ∅ 2) ∧
    dist I (s.touchpoint ∅ 0) = dist I (s.touchpoint ∅ 1) ∧
    dist I (s.touchpoint ∅ 1) = dist I (s.touchpoint ∅ 2) ∧
    0 < dist I (s.touchpoint ∅ 0) ∧
    0 < dist (s.points 1) (s.touchpoint ∅ 0) ∧
    0 < dist (s.touchpoint ∅ 0) (s.points 2) ∧
    inner ℝ (I -ᵥ (s.touchpoint ∅ 0)) (s.points 2 -ᵥ s.points 1) = 0 ∧
    dist (s.points 1) (s.points 2) =
      dist (s.points 1) (s.touchpoint ∅ 0) + dist (s.touchpoint ∅ 0) (s.points 2) ∧
    s.points 1 -ᵥ (s.touchpoint ∅ 0) =
      -(dist (s.points 1) (s.touchpoint ∅ 0) /
        dist (s.points 1) (s.points 2)) • (s.points 2 -ᵥ s.points 1) ∧
    s.points 2 -ᵥ (s.touchpoint ∅ 0) =
      (dist (s.touchpoint ∅ 0) (s.points 2) /
        dist (s.points 1) (s.points 2)) • (s.points 2 -ᵥ s.points 1) ∧
    (s.touchpoint ∅ 1) -ᵥ (s.touchpoint ∅ 0) =
      (2 * (dist (s.touchpoint ∅ 0) (s.points 2)) * (dist I (s.touchpoint ∅ 0)) ^ 2 /
        (((dist I (s.touchpoint ∅ 0)) ^ 2 + (dist (s.touchpoint ∅ 0) (s.points 2)) ^ 2) *
          (dist (s.points 1) (s.points 2)))) • (s.points 2 -ᵥ s.points 1) +
      (2 * (dist (s.touchpoint ∅ 0) (s.points 2)) ^ 2 /
        ((dist I (s.touchpoint ∅ 0)) ^ 2 + (dist (s.touchpoint ∅ 0) (s.points 2)) ^ 2)) •
          (I -ᵥ (s.touchpoint ∅ 0)) ∧
    (s.touchpoint ∅ 2) -ᵥ (s.touchpoint ∅ 0) =
      -(2 * (dist (s.points 1) (s.touchpoint ∅ 0)) * (dist I (s.touchpoint ∅ 0)) ^ 2 /
        (((dist I (s.touchpoint ∅ 0)) ^ 2 + (dist (s.points 1) (s.touchpoint ∅ 0)) ^ 2) *
          (dist (s.points 1) (s.points 2)))) • (s.points 2 -ᵥ s.points 1) +
      (2 * (dist (s.points 1) (s.touchpoint ∅ 0)) ^ 2 /
        ((dist I (s.touchpoint ∅ 0)) ^ 2 + (dist (s.points 1) (s.touchpoint ∅ 0)) ^ 2)) •
          (I -ᵥ (s.touchpoint ∅ 0)) := by
  classical
  set D := s.touchpoint ∅ 0 with hD
  set E := s.touchpoint ∅ 1 with hE
  set F := s.touchpoint ∅ 2 with hF
  have hface0 : Set.range (s.faceOpposite 0).points = ({s.points 1, s.points 2} : Set Pt) := by
    rw [Affine.Simplex.range_faceOpposite_points]
    ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      fin_cases i <;> simp_all
    · rintro (rfl | rfl)
      · exact ⟨1, by simp⟩
      · exact ⟨2, by simp⟩
  have hface1 : Set.range (s.faceOpposite 1).points = ({s.points 0, s.points 2} : Set Pt) := by
    rw [Affine.Simplex.range_faceOpposite_points]
    ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      fin_cases i <;> simp_all
    · rintro (rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨2, by simp⟩
  have hface2 : Set.range (s.faceOpposite 2).points = ({s.points 0, s.points 1} : Set Pt) := by
    rw [Affine.Simplex.range_faceOpposite_points]
    ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      fin_cases i <;> simp_all
    · rintro (rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
  have hline0 : affineSpan ℝ (Set.range (s.faceOpposite 0).points) =
      line[ℝ, s.points 1, s.points 2] := by rw [hface0]
  have hline1 : affineSpan ℝ (Set.range (s.faceOpposite 1).points) =
      line[ℝ, s.points 0, s.points 2] := by rw [hface1]
  have hline2 : affineSpan ℝ (Set.range (s.faceOpposite 2).points) =
      line[ℝ, s.points 0, s.points 1] := by rw [hface2]
  have hDmem : D ∈ line[ℝ, s.points 1, s.points 2] := by
    rw [← hline0, hD]
    exact s.touchpoint_mem_affineSpan ∅ 0
  have hEmem : E ∈ line[ℝ, s.points 0, s.points 2] := by
    rw [← hline1, hE]
    exact s.touchpoint_mem_affineSpan ∅ 1
  have hFmem : F ∈ line[ℝ, s.points 0, s.points 1] := by
    rw [← hline2, hF]
    exact s.touchpoint_mem_affineSpan ∅ 2
  have hωc : ω.center = I := by
    rw [← hω, Affine.Simplex.insphere_center, hI]
  have hDω : D ∈ ω := by
    rw [hD, ← hω]
    exact s.touchpoint_mem_insphere 0
  have hEω : E ∈ ω := by
    rw [hE, ← hω]
    exact s.touchpoint_mem_insphere 1
  have hFω : F ∈ ω := by
    rw [hF, ← hω]
    exact s.touchpoint_mem_insphere 2
  have hR0 : affineSpan ℝ (Set.range (s.faceOpposite 0).points) = ω.orthRadius D := by
    have h := Affine.Simplex.affineSpan_faceOpposite_eq_orthRadius_insphere (s := s) (i := 0)
    rw [hω, ← hD] at h
    exact h
  have hR1 : affineSpan ℝ (Set.range (s.faceOpposite 1).points) = ω.orthRadius E := by
    have h := Affine.Simplex.affineSpan_faceOpposite_eq_orthRadius_insphere (s := s) (i := 1)
    rw [hω, ← hE] at h
    exact h
  have hR2 : affineSpan ℝ (Set.range (s.faceOpposite 2).points) = ω.orthRadius F := by
    have h := Affine.Simplex.affineSpan_faceOpposite_eq_orthRadius_insphere (s := s) (i := 2)
    rw [hω, ← hF] at h
    exact h
  have hOC0 : line[ℝ, s.points 1, s.points 2] = ω.orthRadius D := by rw [← hline0, hR0]
  have hOC1 : line[ℝ, s.points 0, s.points 2] = ω.orthRadius E := by rw [← hline1, hR1]
  have hOC2 : line[ℝ, s.points 0, s.points 1] = ω.orthRadius F := by rw [← hline2, hR2]
  have htD : ω.IsTangentAt D (line[ℝ, s.points 1, s.points 2]) := by
    rw [hOC0]
    exact (EuclideanGeometry.Sphere.isTangentAt_orthRadius_iff_mem).2 hDω
  have htE : ω.IsTangentAt E (line[ℝ, s.points 0, s.points 2]) := by
    rw [hOC1]
    exact (EuclideanGeometry.Sphere.isTangentAt_orthRadius_iff_mem).2 hEω
  have htF : ω.IsTangentAt F (line[ℝ, s.points 0, s.points 1]) := by
    rw [hOC2]
    exact (EuclideanGeometry.Sphere.isTangentAt_orthRadius_iff_mem).2 hFω
  have hBF : dist (s.points 1) D = dist (s.points 1) F :=
    htD.dist_eq_of_mem_of_mem htF (left_mem_affineSpan_pair ℝ _ _)
      (right_mem_affineSpan_pair ℝ _ _)
  have hCD : dist (s.points 2) D = dist (s.points 2) E :=
    htD.dist_eq_of_mem_of_mem htE (right_mem_affineSpan_pair ℝ _ _)
      (right_mem_affineSpan_pair ℝ _ _)
  have hAE : dist (s.points 0) E = dist (s.points 0) F :=
    htE.dist_eq_of_mem_of_mem htF (left_mem_affineSpan_pair ℝ _ _)
      (left_mem_affineSpan_pair ℝ _ _)
  have hID : dist I D = s.inradius := by
    rw [← hI, hD]
    exact s.dist_incenter 0
  have hIE : dist I E = s.inradius := by
    rw [← hI, hE]
    exact s.dist_incenter 1
  have hIF : dist I F = s.inradius := by
    rw [← hI, hF]
    exact s.dist_incenter 2
  have hIDE : dist I D = dist I E := by rw [hID, hIE]
  have hIEF : dist I E = dist I F := by rw [hIE, hIF]
  have hIpos : 0 < dist I D := by rw [hID]; exact s.inradius_pos
  have ha : 0 < dist (s.points 1) (s.points 2) := by
    rw [dist_pos]
    exact s.independent.injective.ne (by decide : (1 : Fin 3) ≠ 2)
  have hfp0 : (s.faceOpposite 0).points 0 = s.points 1 := by
    rw [Affine.Simplex.faceOpposite_point_eq_point_succAbove]
    congr 1
  have hfp1 : (s.faceOpposite 0).points 1 = s.points 2 := by
    rw [Affine.Simplex.faceOpposite_point_eq_point_succAbove]
    congr 1
  have hDint : D ∈ (s.faceOpposite 0).interior :=
    s.touchpoint_empty_mem_interior_faceOpposite 0
  rw [Affine.Simplex.interior_eq_image_Ioo] at hDint
  obtain ⟨t, ht, hDt⟩ := hDint
  rw [hfp0, hfp1] at hDt
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 := ht.2
  have hDsub : D -ᵥ s.points 1 = t • (s.points 2 -ᵥ s.points 1) := by
    rw [← hDt, AffineMap.lineMap_vsub_left]
  have hBsub : s.points 1 -ᵥ D = -(t • (s.points 2 -ᵥ s.points 1)) := by
    rw [← neg_vsub_eq_vsub_rev D (s.points 1), hDsub]
  have hCsub : s.points 2 -ᵥ D = (1 - t) • (s.points 2 -ᵥ s.points 1) := by
    rw [← hDt,
      ← neg_vsub_eq_vsub_rev (AffineMap.lineMap (s.points 1) (s.points 2) t) (s.points 2),
      AffineMap.lineMap_vsub_right, ← neg_vsub_eq_vsub_rev (s.points 1) (s.points 2), smul_neg]
  have hBD : dist (s.points 1) D = t * dist (s.points 1) (s.points 2) := by
    rw [dist_eq_norm_vsub' V, hDsub, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
    congr 1
    exact (dist_eq_norm_vsub' V (s.points 1) (s.points 2)).symm
  have hDCsub : D -ᵥ s.points 2 = -((1 - t) • (s.points 2 -ᵥ s.points 1)) := by
    rw [← neg_vsub_eq_vsub_rev (s.points 2) D, hCsub]
  have hDC : dist D (s.points 2) = (1 - t) * dist (s.points 1) (s.points 2) := by
    rw [dist_eq_norm_vsub V, hDCsub, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by linarith : (0 : ℝ) < 1 - t)]
    congr 1
    exact (dist_eq_norm_vsub' V (s.points 1) (s.points 2)).symm
  have hBDpos : 0 < dist (s.points 1) D := by
    rw [hBD]
    exact mul_pos ht0 ha
  have hDCpos : 0 < dist D (s.points 2) := by
    rw [hDC]
    exact mul_pos (by linarith : (0 : ℝ) < 1 - t) ha
  have hBC : dist (s.points 1) (s.points 2) =
      dist (s.points 1) D + dist D (s.points 2) := by
    rw [hBD, hDC, ← add_mul, show t + (1 - t) = 1 by ring, one_mul]
  have hCorth : inner ℝ (s.points 2 -ᵥ D) (D -ᵥ I) = 0 := by
    have hC : s.points 2 ∈ ω.orthRadius D := by
      rw [← hOC0]
      exact right_mem_affineSpan_pair ℝ _ _
    have h := (EuclideanGeometry.Sphere.mem_orthRadius_iff_inner_left).1 hC
    rwa [hωc] at h
  have hBorth : inner ℝ (s.points 1 -ᵥ D) (D -ᵥ I) = 0 := by
    have hB : s.points 1 ∈ ω.orthRadius D := by
      rw [← hOC0]
      exact left_mem_affineSpan_pair ℝ _ _
    have h := (EuclideanGeometry.Sphere.mem_orthRadius_iff_inner_left).1 hB
    rwa [hωc] at h
  have hCBorth : inner ℝ (s.points 2 -ᵥ s.points 1) (D -ᵥ I) = 0 := by
    have h1 : s.points 2 -ᵥ s.points 1 =
        (s.points 2 -ᵥ D) - (s.points 1 -ᵥ D) :=
      (vsub_sub_vsub_cancel_right (s.points 2) (s.points 1) D).symm
    rw [h1, inner_sub_left, hCorth, hBorth, sub_zero]
  have h9 : inner ℝ (I -ᵥ D) (s.points 2 -ᵥ s.points 1) = 0 := by
    rw [inner_eq_zero_symm, ← neg_vsub_eq_vsub_rev D I, inner_neg_right, hCBorth, neg_zero]
  have hx : dist (s.points 1) D / dist (s.points 1) (s.points 2) = t := by
    rw [hBD]
    field_simp
  have h11 : s.points 1 -ᵥ D =
      -(dist (s.points 1) D / dist (s.points 1) (s.points 2)) •
        (s.points 2 -ᵥ s.points 1) := by
    rw [hx, ← neg_vsub_eq_vsub_rev D (s.points 1), hDsub]
    exact (neg_smul t (s.points 2 -ᵥ s.points 1)).symm
  have hy : dist D (s.points 2) / dist (s.points 1) (s.points 2) = 1 - t := by
    rw [hDC]
    field_simp
  have h12 : s.points 2 -ᵥ D =
      (dist D (s.points 2) / dist (s.points 1) (s.points 2)) •
        (s.points 2 -ᵥ s.points 1) := by
    rw [hy]
    exact hCsub
  have hEneD : E ≠ D := by
    have h := s.touchpoint_empty_injective.ne (by decide : (1 : Fin 3) ≠ 0)
    simpa [hE, hD] using h
  have hFneD : F ≠ D := by
    have h := s.touchpoint_empty_injective.ne (by decide : (2 : Fin 3) ≠ 0)
    simpa [hF, hD] using h
  have hEfinal : E -ᵥ D =
      (2 * (dist D (s.points 2)) * (dist I D) ^ 2 /
        (((dist I D) ^ 2 + (dist D (s.points 2)) ^ 2) *
          (dist (s.points 1) (s.points 2)))) • (s.points 2 -ᵥ s.points 1) +
      (2 * (dist D (s.points 2)) ^ 2 /
        ((dist I D) ^ 2 + (dist D (s.points 2)) ^ 2)) • (I -ᵥ D) := by
    set n := I -ᵥ D with hn
    set v := E -ᵥ D with hv
    have hu_ne : s.points 2 -ᵥ s.points 1 ≠ 0 := by
      rw [vsub_ne_zero]
      exact s.independent.injective.ne (by decide : (2 : Fin 3) ≠ 1)
    have hn_ne : n ≠ 0 := by
      rw [hn, vsub_ne_zero]
      exact dist_pos.mp hIpos
    have huv : inner ℝ (s.points 2 -ᵥ s.points 1) n = 0 := by
      rw [inner_eq_zero_symm, hn]
      exact h9
    have hnu : inner ℝ n (s.points 2 -ᵥ s.points 1) = 0 := by
      rw [inner_eq_zero_symm]
      exact huv
    have hspan := span_pair_eq_top hu_ne hn_ne huv
    have hv_mem : v ∈ Submodule.span ℝ ({s.points 2 -ᵥ s.points 1, n} : Set V) := by
      rw [hspan]
      exact Submodule.mem_top
    obtain ⟨p, q, hpq⟩ := Submodule.mem_span_pair.mp hv_mem
    have hvv : inner ℝ v v =
        p ^ 2 * inner ℝ (s.points 2 -ᵥ s.points 1) (s.points 2 -ᵥ s.points 1) +
          q ^ 2 * inner ℝ n n := by
      rw [← hpq]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        huv, hnu, mul_zero, add_zero, zero_add]
      ring
    have hvu : inner ℝ v (s.points 2 -ᵥ s.points 1) =
        p * inner ℝ (s.points 2 -ᵥ s.points 1) (s.points 2 -ᵥ s.points 1) := by
      rw [← hpq]
      simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right, hnu, mul_zero,
        add_zero, zero_add]
    have hvn : inner ℝ v n = q * inner ℝ n n := by
      rw [← hpq]
      simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right, huv, mul_zero,
        zero_add]
    have hU : inner ℝ (s.points 2 -ᵥ s.points 1) (s.points 2 -ᵥ s.points 1) =
        (dist (s.points 1) (s.points 2)) ^ 2 := by
      rw [real_inner_self_eq_norm_sq]
      congr 1
      exact (dist_eq_norm_vsub' V (s.points 1) (s.points 2)).symm
    have hN : inner ℝ n n = (dist I D) ^ 2 := by
      rw [real_inner_self_eq_norm_sq, hn]
      congr 1
      exact (dist_eq_norm_vsub V I D).symm
    have h1norm : ‖v - (s.points 2 -ᵥ D)‖ = ‖s.points 2 -ᵥ D‖ := by
      have hvc : v - (s.points 2 -ᵥ D) = E -ᵥ s.points 2 := by
        rw [hv]
        exact vsub_sub_vsub_cancel_right E (s.points 2) D
      have h1' : ‖v - (s.points 2 -ᵥ D)‖ = dist (s.points 2) E := by
        rw [hvc, dist_eq_norm_vsub' V]
      have h2' : ‖s.points 2 -ᵥ D‖ = dist D (s.points 2) := by
        rw [dist_comm D (s.points 2), dist_eq_norm_vsub V]
      rw [h1', h2', hCD.symm, dist_comm (s.points 2) D]
    have h2norm : ‖v - n‖ = ‖n‖ := by
      have hvn : v - n = E -ᵥ I := by
        rw [hv, hn]
        exact vsub_sub_vsub_cancel_right E I D
      have h1' : ‖v - n‖ = dist E I := by
        rw [hvn, dist_eq_norm_vsub V]
      have h2' : ‖n‖ = dist I D := by
        rw [hn, dist_eq_norm_vsub V]
      rw [h1', h2', dist_comm E I, hIDE]
    have hin1 : inner ℝ v v = 2 * inner ℝ v (s.points 2 -ᵥ D) := by
      have h := congrArg (fun r : ℝ => r ^ 2) h1norm
      rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq v,
        ← real_inner_self_eq_norm_sq (s.points 2 -ᵥ D)] at h
      linarith
    have hin2 : inner ℝ v v = 2 * inner ℝ v n := by
      have h := congrArg (fun r : ℝ => r ^ 2) h2norm
      rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq v,
        ← real_inner_self_eq_norm_sq n] at h
      linarith
    have he1 : p ^ 2 * (dist (s.points 1) (s.points 2)) ^ 2 + q ^ 2 * (dist I D) ^ 2 =
        2 * p * dist (s.points 1) (s.points 2) * dist D (s.points 2) := by
      rw [← hU, ← hN, ← hvv, hin1, h12, real_inner_smul_right, hvu, hU]
      field_simp
    have he2 : p ^ 2 * (dist (s.points 1) (s.points 2)) ^ 2 + q ^ 2 * (dist I D) ^ 2 =
        2 * q * (dist I D) ^ 2 := by
      rw [← hU, ← hN, ← hvv, hin2, hvn, hN]
      ring
    have hv_ne : v ≠ 0 := by
      intro h0
      apply hEneD
      rw [hv] at h0
      exact vsub_eq_zero_iff_eq.mp h0
    have hne : p ≠ 0 ∨ q ≠ 0 := by
      by_contra h
      push_neg at h
      obtain ⟨hp0, hq0⟩ := h
      apply hv_ne
      rw [← hpq, hp0, hq0, zero_smul, zero_smul, add_zero]
    obtain ⟨hp, hq⟩ := coeffs_solve ha hIpos (ne_of_gt hDCpos) hne he1 he2
    have hformula : v =
        (2 * (dist D (s.points 2)) * (dist I D) ^ 2 /
          (((dist I D) ^ 2 + (dist D (s.points 2)) ^ 2) *
            (dist (s.points 1) (s.points 2)))) • (s.points 2 -ᵥ s.points 1) +
        (2 * (dist D (s.points 2)) ^ 2 /
          ((dist I D) ^ 2 + (dist D (s.points 2)) ^ 2)) • n := by
      rw [← hpq, hp, hq]
    exact hformula

  have hFfinal : F -ᵥ D =
      -(2 * (dist (s.points 1) D) * (dist I D) ^ 2 /
        (((dist I D) ^ 2 + (dist (s.points 1) D) ^ 2) *
          (dist (s.points 1) (s.points 2)))) • (s.points 2 -ᵥ s.points 1) +
      (2 * (dist (s.points 1) D) ^ 2 /
        ((dist I D) ^ 2 + (dist (s.points 1) D) ^ 2)) • (I -ᵥ D) := by
    set n := I -ᵥ D with hn
    set v := F -ᵥ D with hv
    have hu_ne : s.points 2 -ᵥ s.points 1 ≠ 0 := by
      rw [vsub_ne_zero]
      exact s.independent.injective.ne (by decide : (2 : Fin 3) ≠ 1)
    have hn_ne : n ≠ 0 := by
      rw [hn, vsub_ne_zero]
      exact dist_pos.mp hIpos
    have huv : inner ℝ (s.points 2 -ᵥ s.points 1) n = 0 := by
      rw [inner_eq_zero_symm, hn]
      exact h9
    have hnu : inner ℝ n (s.points 2 -ᵥ s.points 1) = 0 := by
      rw [inner_eq_zero_symm]
      exact huv
    have hspan := span_pair_eq_top hu_ne hn_ne huv
    have hv_mem : v ∈ Submodule.span ℝ ({s.points 2 -ᵥ s.points 1, n} : Set V) := by
      rw [hspan]
      exact Submodule.mem_top
    obtain ⟨p, q, hpq⟩ := Submodule.mem_span_pair.mp hv_mem
    have hvv : inner ℝ v v =
        p ^ 2 * inner ℝ (s.points 2 -ᵥ s.points 1) (s.points 2 -ᵥ s.points 1) +
          q ^ 2 * inner ℝ n n := by
      rw [← hpq]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        huv, hnu, mul_zero, add_zero, zero_add]
      ring
    have hvu : inner ℝ v (s.points 2 -ᵥ s.points 1) =
        p * inner ℝ (s.points 2 -ᵥ s.points 1) (s.points 2 -ᵥ s.points 1) := by
      rw [← hpq]
      simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right, hnu, mul_zero,
        add_zero, zero_add]
    have hvn : inner ℝ v n = q * inner ℝ n n := by
      rw [← hpq]
      simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right, huv, mul_zero,
        zero_add]
    have hU : inner ℝ (s.points 2 -ᵥ s.points 1) (s.points 2 -ᵥ s.points 1) =
        (dist (s.points 1) (s.points 2)) ^ 2 := by
      rw [real_inner_self_eq_norm_sq]
      congr 1
      exact (dist_eq_norm_vsub' V (s.points 1) (s.points 2)).symm
    have hN : inner ℝ n n = (dist I D) ^ 2 := by
      rw [real_inner_self_eq_norm_sq, hn]
      congr 1
      exact (dist_eq_norm_vsub V I D).symm
    have h1norm : ‖v - (s.points 1 -ᵥ D)‖ = ‖s.points 1 -ᵥ D‖ := by
      have hvb : v - (s.points 1 -ᵥ D) = F -ᵥ s.points 1 := by
        rw [hv]
        exact vsub_sub_vsub_cancel_right F (s.points 1) D
      have h1' : ‖v - (s.points 1 -ᵥ D)‖ = dist F (s.points 1) := by
        rw [hvb, ← dist_eq_norm_vsub V F (s.points 1)]
      have h2' : ‖s.points 1 -ᵥ D‖ = dist (s.points 1) D := by
        rw [← dist_eq_norm_vsub V (s.points 1) D]
      rw [h1', h2', dist_comm F (s.points 1), hBF]
    have h2norm : ‖v - n‖ = ‖n‖ := by
      have hvn : v - n = F -ᵥ I := by
        rw [hv, hn]
        exact vsub_sub_vsub_cancel_right F I D
      have h1' : ‖v - n‖ = dist F I := by
        rw [hvn, dist_eq_norm_vsub V]
      have h2' : ‖n‖ = dist I D := by
        rw [hn, dist_eq_norm_vsub V]
      rw [h1', h2', dist_comm F I, hIF, hID]
    have hin1 : inner ℝ v v = 2 * inner ℝ v (s.points 1 -ᵥ D) := by
      have h := congrArg (fun r : ℝ => r ^ 2) h1norm
      rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq v,
        ← real_inner_self_eq_norm_sq (s.points 1 -ᵥ D)] at h
      linarith
    have hin2 : inner ℝ v v = 2 * inner ℝ v n := by
      have h := congrArg (fun r : ℝ => r ^ 2) h2norm
      rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq v,
        ← real_inner_self_eq_norm_sq n] at h
      linarith
    have he1 : p ^ 2 * (dist (s.points 1) (s.points 2)) ^ 2 + q ^ 2 * (dist I D) ^ 2 =
        2 * p * dist (s.points 1) (s.points 2) * (-(dist (s.points 1) D)) := by
      rw [← hU, ← hN, ← hvv, hin1, h11, real_inner_smul_right, hvu, hU]
      field_simp
    have he2 : p ^ 2 * (dist (s.points 1) (s.points 2)) ^ 2 + q ^ 2 * (dist I D) ^ 2 =
        2 * q * (dist I D) ^ 2 := by
      rw [← hU, ← hN, ← hvv, hin2, hvn, hN]
      ring
    have hv_ne : v ≠ 0 := by
      intro h0
      apply hFneD
      rw [hv] at h0
      exact vsub_eq_zero_iff_eq.mp h0
    have hne : p ≠ 0 ∨ q ≠ 0 := by
      by_contra h
      push_neg at h
      obtain ⟨hp0, hq0⟩ := h
      apply hv_ne
      rw [← hpq, hp0, hq0, zero_smul, zero_smul, add_zero]
    obtain ⟨hp, hq⟩ := coeffs_solve ha hIpos (by
      intro hc
      rw [neg_eq_zero] at hc
      linarith [hBDpos, hc]) hne he1 he2
    have hp' : p = -(2 * (dist (s.points 1) D) * (dist I D) ^ 2 /
        (((dist I D) ^ 2 + (dist (s.points 1) D) ^ 2) *
          (dist (s.points 1) (s.points 2)))) := by
      rw [hp]
      field_simp
    have hq' : q = 2 * (dist (s.points 1) D) ^ 2 /
        ((dist I D) ^ 2 + (dist (s.points 1) D) ^ 2) := by
      rw [hq]
      field_simp
    have hformula : v =
        -(2 * (dist (s.points 1) D) * (dist I D) ^ 2 /
          (((dist I D) ^ 2 + (dist (s.points 1) D) ^ 2) *
            (dist (s.points 1) (s.points 2)))) • (s.points 2 -ᵥ s.points 1) +
        (2 * (dist (s.points 1) D) ^ 2 /
          ((dist I D) ^ 2 + (dist (s.points 1) D) ^ 2)) • n := by
      rw [← hpq, hp', hq']
    exact hformula

  exact ⟨hBF, hCD, hAE, hIDE, hIEF, hIpos, hBDpos, hDCpos, h9, hBC, h11, h12, hEfinal,
    hFfinal⟩

end Submission.Obl.incircle_touchpoints

theorem Submission.incircle_touchpoints : ∀ {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt] [NormedAddTorsor V Pt] [Fact (Module.finrank ℝ V = 2)] (A B C I X Y : Pt) (ω : EuclideanGeometry.Sphere Pt) (T : Affine.Triangle ℝ Pt) (hABC : AffineIndependent ℝ ![A, B, C]), T = (⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ Pt) → T.incenter = I → T.insphere = ω → X ∈ line[ℝ, B, C] → X ≠ C → ω.IsTangent (AffineSubspace.mk' X (line[ℝ, A, C]).direction) → Y ∈ line[ℝ, B, C] → Y ≠ B → ω.IsTangent (AffineSubspace.mk' Y (line[ℝ, A, B]).direction) → dist B (T.touchpoint ∅ 0) = dist B (T.touchpoint ∅ 2) ∧ dist C (T.touchpoint ∅ 0) = dist C (T.touchpoint ∅ 1) ∧ dist A (T.touchpoint ∅ 1) = dist A (T.touchpoint ∅ 2) ∧ dist I (T.touchpoint ∅ 0) = dist I (T.touchpoint ∅ 1) ∧ dist I (T.touchpoint ∅ 1) = dist I (T.touchpoint ∅ 2) ∧ 0 < dist I (T.touchpoint ∅ 0) ∧ 0 < dist B (T.touchpoint ∅ 0) ∧ 0 < dist (T.touchpoint ∅ 0) C ∧ inner ℝ (I -ᵥ (T.touchpoint ∅ 0)) (C -ᵥ B) = 0 ∧ dist B C = dist B (T.touchpoint ∅ 0) + dist (T.touchpoint ∅ 0) C ∧ B -ᵥ (T.touchpoint ∅ 0) = -(dist B (T.touchpoint ∅ 0) / dist B C) • (C -ᵥ B) ∧ C -ᵥ (T.touchpoint ∅ 0) = (dist (T.touchpoint ∅ 0) C / dist B C) • (C -ᵥ B) ∧ (T.touchpoint ∅ 1) -ᵥ (T.touchpoint ∅ 0) = (2 * (dist (T.touchpoint ∅ 0) C) * (dist I (T.touchpoint ∅ 0))^2 / (((dist I (T.touchpoint ∅ 0))^2 + (dist (T.touchpoint ∅ 0) C)^2) * (dist B C))) • (C -ᵥ B) + (2 * (dist (T.touchpoint ∅ 0) C)^2 / ((dist I (T.touchpoint ∅ 0))^2 + (dist (T.touchpoint ∅ 0) C)^2)) • (I -ᵥ (T.touchpoint ∅ 0)) ∧ (T.touchpoint ∅ 2) -ᵥ (T.touchpoint ∅ 0) = -(2 * (dist B (T.touchpoint ∅ 0)) * (dist I (T.touchpoint ∅ 0))^2 / (((dist I (T.touchpoint ∅ 0))^2 + (dist B (T.touchpoint ∅ 0))^2) * (dist B C))) • (C -ᵥ B) + (2 * (dist B (T.touchpoint ∅ 0))^2 / ((dist I (T.touchpoint ∅ 0))^2 + (dist B (T.touchpoint ∅ 0))^2)) • (I -ᵥ (T.touchpoint ∅ 0)) := by
  intro V Pt _ _ _ _ _ A B C I X Y ω T hABC hT hI hω hX hXne hXt hY hYne hYt
  subst T
  have h := Submission.Obl.incircle_touchpoints.touchpoint_data (⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ Pt) I ω hI hω
  simpa using h
