import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.concyclic_of_power`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.concyclic_of_power`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/concyclic_of_power/`
belong to this obligation.
-/

open scoped EuclideanGeometry
open EuclideanGeometry
open scoped Module.Oriented.Arbitrary

theorem Submission.concyclic_of_power : ∀ {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt] [NormedAddTorsor V Pt] [Fact (Module.finrank ℝ V = 2)] {C D Q S T : Pt}, ¬ Collinear ℝ ({C, D, T} : Set Pt) → Q ∈ line[ℝ, C, T] → S ∈ line[ℝ, D, T] → dist T C * dist T Q = dist T D * dist T S → ((Sbtw ℝ C T Q ∧ Sbtw ℝ D T S) ∨ (Sbtw ℝ T C Q ∧ Sbtw ℝ T D S)) → EuclideanGeometry.Concyclic ({C, D, Q, S} : Set Pt) := by
  intro V Pt _ _ _ _ hfin C D Q S T hnc hQ hS hpow hord
  haveI : Fact (Module.finrank ℝ V = 2) := hfin
  haveI : Module.Finite ℝ V :=
    Module.finite_of_finrank_pos (by rw [hfin.out]; norm_num)
  have eCDT : ({C, D, T} : Set Pt) = {C, T, D} := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  rcases hord with ⟨hCTQ, hDTS⟩ | ⟨hTCQ, hTDS⟩
  · -- Case (a): `T` lies strictly between `C` and `Q`, and between `D` and `S`.
    have hp₁p₂ : ∠ C T Q = Real.pi := EuclideanGeometry.angle_eq_pi_iff_sbtw.mpr hCTQ
    have hp₃p₄ : ∠ D T S = Real.pi := EuclideanGeometry.angle_eq_pi_iff_sbtw.mpr hDTS
    have hdist : dist C T * dist Q T = dist D T * dist S T := by
      rw [dist_comm C T, dist_comm Q T, dist_comm D T, dist_comm S T]; exact hpow
    have hn : ¬ Collinear ℝ ({C, T, D} : Set Pt) := by
      rw [← eCDT]; exact hnc
    have hcosph : EuclideanGeometry.Cospherical ({C, Q, D, S} : Set Pt) :=
      EuclideanGeometry.cospherical_of_mul_dist_eq_mul_dist_of_angle_eq_pi hdist hp₁p₂ hp₃p₄ hn
    have eset : ({C, Q, D, S} : Set Pt) = {C, D, Q, S} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    exact ⟨eset ▸ hcosph, coplanar_of_fact_finrank_eq_two _⟩
  · -- Case (b): `C` lies strictly between `T` and `Q`, and `D` between `T` and `S`.
    -- Elementary consequences of the strict betweenness.
    have hTC_ne : T ≠ C := hTCQ.left_ne
    have hCT_ne : C ≠ T := hTCQ.ne_left
    have hQC : Q ≠ C := hTCQ.ne_right.symm
    have hQT : Q ≠ T := hTCQ.left_ne_right.symm
    have hDS : D ≠ S := hTDS.ne_right
    have hTS : T ≠ S := hTDS.left_ne_right
    have hDT_ne : D ≠ T := hTDS.ne_left
    have hST_ne : S ≠ T := hTDS.left_ne_right.symm
    have hcolQCT : Collinear ℝ ({Q, C, T} : Set Pt) := by
      have e : ({T, C, Q} : Set Pt) = {Q, C, T} := by
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      have h := hTCQ.wbtw.collinear
      rwa [e] at h
    have hcolDST : Collinear ℝ ({D, S, T} : Set Pt) := by
      have e : ({T, D, S} : Set Pt) = {D, S, T} := by
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      have h := hTDS.wbtw.collinear
      rwa [e] at h
    -- Non-collinearity of `S, T, Q`.
    have hncolSTQ : ¬ Collinear ℝ ({S, T, Q} : Set Pt) := by
      intro hcol
      have hST : S ≠ T := hST_ne
      have hQmem : Q ∈ line[ℝ, S, T] :=
        hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hST
      have hle : line[ℝ, S, T] ≤ line[ℝ, D, T] := by
        rw [affineSpan_le]
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with hx | hx
        · rw [hx]; exact hS
        · rw [hx]; exact right_mem_affineSpan_pair ℝ D T
      have hQDT : Q ∈ line[ℝ, D, T] := hle hQmem
      have eQT_C : line[ℝ, Q, T] = line[ℝ, C, T] :=
        affineSpan_pair_eq_of_left_mem_of_ne hQ hQT
      have eQT_D : line[ℝ, Q, T] = line[ℝ, D, T] :=
        affineSpan_pair_eq_of_left_mem_of_ne hQDT hQT
      have hDCT_mem : D ∈ line[ℝ, C, T] := by
        rw [← eQT_C, eQT_D]
        exact left_mem_affineSpan_pair ℝ D T
      have hcolDCT : Collinear ℝ ({D, C, T} : Set Pt) :=
        collinear_insert_of_mem_affineSpan_pair hDCT_mem
      have eDCT : ({D, C, T} : Set Pt) = {C, D, T} := by
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      exact hnc (eDCT ▸ hcolDCT)
    -- Non-collinearity of `Q, C, D`.
    have hncolQCD : ¬ Collinear ℝ ({Q, C, D} : Set Pt) := by
      intro hcol
      have hDmem : D ∈ line[ℝ, Q, C] :=
        hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hQC
      have eQC : line[ℝ, Q, C] = line[ℝ, C, T] :=
        affineSpan_pair_eq_of_mem_of_mem_of_ne hQ (left_mem_affineSpan_pair ℝ C T) hQC
      have hDCT_mem : D ∈ line[ℝ, C, T] := by
        rw [← eQC]
        exact hDmem
      have hcolDCT : Collinear ℝ ({D, C, T} : Set Pt) :=
        collinear_insert_of_mem_affineSpan_pair hDCT_mem
      have eDCT : ({D, C, T} : Set Pt) = {C, D, T} := by
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      exact hnc (eDCT ▸ hcolDCT)
    -- The oriented angle at `T` between the two lines.
    have hCTD : ∡ C T D = ∡ Q T S := by
      rw [hTCQ.oangle_eq_left, hTDS.oangle_eq_right]
    -- The power relation gives the side ratio between the two triangles.
    have hratio : dist C T * dist T Q = dist T D * dist S T := by
      rw [dist_comm C T, dist_comm S T]; exact hpow
    have hangle1 : ∠ C T D = ∠ S T Q := by
      calc ∠ C T D = ∠ Q T S :=
            EuclideanGeometry.angle_eq_of_oangle_eq hCTD hCT_ne hDT_ne hQT hST_ne
        _ = ∠ S T Q := EuclideanGeometry.angle_comm Q T S
    -- Similarity of the triangles `C T D` and `S T Q`.
    have hsim : Similar ![C, T, D] ![S, T, Q] :=
      EuclideanGeometry.similar_of_side_angle_side
        (by rw [← eCDT]; exact hnc) hncolSTQ hangle1 hratio
    have hDCT : ∠ D C T = ∠ Q S T := hsim.angle_eq_all.2.2
    -- The oriented angles at `C` and at `S` have opposite signs.
    have hsign : (∡ D C T).sign = -(∡ Q S T).sign := by
      rw [← oangle_rotate_sign D C T, ← oangle_rotate_sign Q S T, hCTD, oangle_rev Q T S,
        Real.Angle.sign_neg, neg_neg]
    have hangle : ∡ D C T = -∡ Q S T :=
      EuclideanGeometry.oangle_eq_neg_of_angle_eq_of_sign_eq_neg hDCT hsign
    -- Transport the angles along the two lines to the incident lines at `Q`.
    have hA : (2 : ℤ) • ∡ Q C D = (2 : ℤ) • ∡ T C D :=
      Collinear.two_zsmul_oangle_eq_left hcolQCT hQC hTC_ne
    have hB : (2 : ℤ) • ∡ Q S D = (2 : ℤ) • ∡ Q S T :=
      Collinear.two_zsmul_oangle_eq_right hcolDST hDS hTS
    have hC : (2 : ℤ) • ∡ T C D = (2 : ℤ) • ∡ Q S T := by
      rw [oangle_rev D C T, hangle]
      simp
    have h2z : (2 : ℤ) • ∡ Q C D = (2 : ℤ) • ∡ Q S D := by
      rw [hA, hC]
      exact hB.symm
    have hcon : EuclideanGeometry.Concyclic ({Q, C, S, D} : Set Pt) :=
      EuclideanGeometry.concyclic_of_two_zsmul_oangle_eq_of_not_collinear h2z hncolQCD
    have eset : ({Q, C, S, D} : Set Pt) = {C, D, Q, S} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rwa [eset] at hcon
