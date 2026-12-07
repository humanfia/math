import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

open scoped EuclideanGeometry Module.Oriented.Arbitrary
open Affine EuclideanGeometry Module

/-!
# `Submission.finish_concyclic`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.finish_concyclic`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/finish_concyclic/`
belong to this obligation.
-/

namespace Submission.Obl.finish_concyclic

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
  [NormedAddTorsor V Pt] [Fact (Module.finrank ℝ V = 2)] [Module.Oriented ℝ V (Fin 2)]

lemma sign_AQC_eq_sign_AEB {A B C E Q : Pt} (hBAQ : Sbtw ℝ B A Q)
    (hCE : line[ℝ, A, B].SSameSide C E) :
    (∡ A Q C).sign = (∡ A E B).sign := by
  have hCnot : C ∉ line[ℝ, A, B] := hCE.left_notMem
  have hCA : A ≠ C := fun h => hCnot (h ▸ left_mem_affineSpan_pair ℝ A B)
  let X := AffineEquiv.pointReflection ℝ A C
  have hXCA : Sbtw ℝ C A X := sbtw_pointReflection_of_ne ℝ hCA
  have h1 : ∡ A Q C = ∡ B Q C :=
    Sbtw.oangle_eq_left (p₁ := A) (p₁' := B) (p₂ := Q) (p₃ := C) hBAQ.symm
  have h2 : (∡ B X C).sign = (∡ B Q C).sign :=
    Sbtw.oangle_sign_eq_of_sbtw (p := A) (p₁ := B) (p₂ := C) (p₃ := Q) (p₄ := X) hBAQ hXCA
  have h3 : ∡ B X A = ∡ B X C :=
    Sbtw.oangle_eq_right (p₁ := B) (p₂ := X) (p₃ := A) (p₃' := C) hXCA.symm
  have hso : line[ℝ, A, B].SOppSide E X :=
    AffineSubspace.SSameSide.trans_sOppSide hCE.symm
      (AffineSubspace.sOppSide_pointReflection (left_mem_affineSpan_pair ℝ A B) hCnot)
  have h5 : (∡ A X B).sign = -(∡ A E B).sign :=
    AffineSubspace.SOppSide.oangle_sign_eq_neg (left_mem_affineSpan_pair ℝ A B)
      (right_mem_affineSpan_pair ℝ A B) hso
  have h4 : (∡ A X B).sign = -(∡ B X A).sign := by
    have h := oangle_swap₁₃_sign (p₁ := A) (p₂ := X) (p₃ := B)
    rw [← h, neg_neg]
  calc (∡ A Q C).sign = (∡ B Q C).sign := by rw [h1]
    _ = (∡ B X C).sign := h2.symm
    _ = (∡ B X A).sign := by rw [← h3]
    _ = -(∡ A X B).sign := by rw [h4, neg_neg]
    _ = -(-(∡ A E B).sign) := by rw [h5]
    _ = (∡ A E B).sign := neg_neg _

lemma sign_DSA_eq_sign_AEB {A B D E S : Pt} (hEAS : Sbtw ℝ E A S)
    (hBD : line[ℝ, A, E].SSameSide B D) :
    (∡ D S A).sign = (∡ A E B).sign := by
  have hDnot : D ∉ line[ℝ, A, E] := hBD.right_notMem
  have hAD : A ≠ D := fun h => hDnot (h ▸ left_mem_affineSpan_pair ℝ A E)
  let Y := AffineEquiv.pointReflection ℝ A D
  have hYDA : Sbtw ℝ D A Y := sbtw_pointReflection_of_ne ℝ hAD
  have h1 : ∡ D S A = ∡ D S E :=
    Sbtw.oangle_eq_right (p₁ := D) (p₂ := S) (p₃ := A) (p₃' := E) hEAS.symm
  have h2 : ∡ D S E = -∡ E S D := by
    rw [eq_neg_iff_add_eq_zero]
    exact oangle_add_oangle_rev D S E
  have h3 : (∡ E Y D).sign = (∡ E S D).sign :=
    Sbtw.oangle_sign_eq_of_sbtw (p := A) (p₁ := E) (p₂ := D) (p₃ := S) (p₄ := Y) hEAS hYDA
  have h4 : ∡ E Y A = ∡ E Y D :=
    Sbtw.oangle_eq_right (p₁ := E) (p₂ := Y) (p₃ := A) (p₃' := D) hYDA.symm
  have h5 : (∡ A Y E).sign = -(∡ E Y A).sign := by
    have h := oangle_swap₁₃_sign (p₁ := A) (p₂ := Y) (p₃ := E)
    rw [← h, neg_neg]
  have hso : line[ℝ, A, E].SOppSide B Y :=
    AffineSubspace.SSameSide.trans_sOppSide hBD
      (AffineSubspace.sOppSide_pointReflection (left_mem_affineSpan_pair ℝ A E) hDnot)
  have h6 : (∡ A Y E).sign = -(∡ A B E).sign :=
    AffineSubspace.SOppSide.oangle_sign_eq_neg (left_mem_affineSpan_pair ℝ A E)
      (right_mem_affineSpan_pair ℝ A E) hso
  have h7 : (∡ A B E).sign = -(∡ A E B).sign := by
    have h := oangle_swap₂₃_sign (p₁ := A) (p₂ := B) (p₃ := E)
    rw [← h, neg_neg]
  calc (∡ D S A).sign = (∡ D S E).sign := by rw [h1]
    _ = (-∡ E S D).sign := by rw [h2]
    _ = -(∡ E S D).sign := Real.Angle.sign_neg _
    _ = -(∡ E Y D).sign := by rw [h3]
    _ = -(∡ E Y A).sign := by rw [h4]
    _ = (∡ A Y E).sign := by rw [h5]
    _ = -(∡ A B E).sign := by rw [h6]
    _ = -(-(∡ A E B).sign) := by rw [h7]
    _ = (∡ A E B).sign := neg_neg _

end Submission.Obl.finish_concyclic

open Submission.Obl.finish_concyclic in
theorem Submission.finish_concyclic : ∀ {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt] [NormedAddTorsor V Pt] [Fact (Module.finrank ℝ V = 2)] {A B C D E T P Q R S : Pt}, ((line[ℝ, A, B]).SSameSide C D ∧ (line[ℝ, A, B]).SSameSide D E) → ((line[ℝ, B, C]).SSameSide D E ∧ (line[ℝ, B, C]).SSameSide E A) → ((line[ℝ, C, D]).SSameSide E A ∧ (line[ℝ, C, D]).SSameSide A B) → ((line[ℝ, D, E]).SSameSide A B ∧ (line[ℝ, D, E]).SSameSide B C) → ((line[ℝ, E, A]).SSameSide B C ∧ (line[ℝ, E, A]).SSameSide C D) → dist B C = dist D E → ((line[ℝ, A, B]).SSameSide T C ∧ (line[ℝ, B, C]).SSameSide T D ∧ (line[ℝ, C, D]).SSameSide T E ∧ (line[ℝ, D, E]).SSameSide T A ∧ (line[ℝ, E, A]).SSameSide T B) → dist T B = dist T D → dist T C = dist T E → EuclideanGeometry.angle A B T = EuclideanGeometry.angle T E A → P ∈ line[ℝ, A, B] → P ∈ line[ℝ, C, D] → Q ∈ line[ℝ, A, B] → Q ∈ line[ℝ, C, T] → Sbtw ℝ P B A → Sbtw ℝ B A Q → R ∈ line[ℝ, A, E] → R ∈ line[ℝ, C, D] → S ∈ line[ℝ, A, E] → S ∈ line[ℝ, D, T] → Sbtw ℝ R E A → Sbtw ℝ E A S → EuclideanGeometry.Concyclic ({C, D, Q, S} : Set Pt) → EuclideanGeometry.angle A Q C = EuclideanGeometry.angle D S A → EuclideanGeometry.Concyclic ({P, S, Q, R} : Set Pt) := by
  intro V Pt _ _ _ _ _ A B C D E T P Q R S convex_AB convex_BC convex_CD convex_DE convex_EA
    BC_eq_DE T_inside TB_eq_TD TC_eq_TE angle_ABT_eq_angle_TEA P_mem_AB P_mem_CD Q_mem_AB
    Q_mem_CT sbtw_P_B_A sbtw_B_A_Q R_mem_AE R_mem_CD S_mem_AE S_mem_DT sbtw_R_E_A sbtw_E_A_S
    hconcyc hangle
  -- the local orientation instance
  haveI : FiniteDimensional ℝ V :=
    FiniteDimensional.of_finrank_eq_succ (n := 1) (by simpa using Fact.out)
  haveI : Module.Oriented ℝ V (Fin 2) := inferInstance
  -- points off the two lines through A
  have hBnotAE : B ∉ line[ℝ, A, E] := by
    simpa only [AffineSubspace.affineSpan_pair_comm (k := ℝ) (p₁ := E) (p₂ := A)] using
      convex_EA.1.left_notMem
  have hDnotAE : D ∉ line[ℝ, A, E] := by
    simpa only [AffineSubspace.affineSpan_pair_comm (k := ℝ) (p₁ := E) (p₂ := A)] using
      convex_EA.2.right_notMem
  have hCnotAB : C ∉ line[ℝ, A, B] := convex_AB.1.left_notMem
  -- distinctness
  have hAQ : A ≠ Q := sbtw_B_A_Q.ne_right
  have hPAQ : Sbtw ℝ P A Q := sbtw_P_B_A.trans_expand_right sbtw_B_A_Q
  have hPQ : P ≠ Q := hPAQ.left_ne_right
  have hRAS : Sbtw ℝ R A S := sbtw_R_E_A.trans_expand_right sbtw_E_A_S
  have hRS : R ≠ S := hRAS.left_ne_right
  have hAS : A ≠ S := sbtw_E_A_S.ne_right
  have hRA : R ≠ A := sbtw_R_E_A.left_ne_right
  have hCQ : C ≠ Q := fun h => hCnotAB (h ▸ Q_mem_AB)
  have hDC : D ≠ C := fun h => convex_BC.1.left_notMem (h ▸ right_mem_affineSpan_pair ℝ B C)
  have hRD : R ≠ D := fun h => hDnotAE (h ▸ R_mem_AE)
  have hDS : D ≠ S := fun h => hDnotAE (h ▸ S_mem_AE)
  -- the lines AB and AE are distinct, so meet only at A
  have hlines : line[ℝ, A, B] ≠ line[ℝ, A, E] := by
    intro h
    exact hBnotAE (h ▸ right_mem_affineSpan_pair ℝ A B)
  have hmeet : ∀ {X : Pt}, X ∈ line[ℝ, A, B] → X ∈ line[ℝ, A, E] → X = A := by
    intro X hXAB hXAE
    by_contra hXA
    apply hlines
    have h1 : line[ℝ, A, X] = line[ℝ, A, B] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ A B) hXAB (Ne.symm hXA)
    have h2 : line[ℝ, A, X] = line[ℝ, A, E] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ A E) hXAE (Ne.symm hXA)
    rw [← h1, h2]
  have hSQ : S ≠ Q := fun h => hAS (hmeet (h ▸ Q_mem_AB) S_mem_AE).symm
  have hPR : P ≠ R := fun h => hRA (hmeet (h ▸ P_mem_AB) R_mem_AE)
  -- the hypothesis as an oriented-angle equality
  have hCE : line[ℝ, A, B].SSameSide C E := convex_AB.1.trans convex_AB.2
  have hBD : line[ℝ, A, E].SSameSide B D := by
    have h := convex_EA.1.trans convex_EA.2
    simpa only [AffineSubspace.affineSpan_pair_comm (k := ℝ) (p₁ := E) (p₂ := A)] using h
  have hsign : (∡ A Q C).sign = (∡ D S A).sign := by
    rw [sign_AQC_eq_sign_AEB sbtw_B_A_Q hCE, sign_DSA_eq_sign_AEB sbtw_E_A_S hBD]
  have hoangle : ∡ A Q C = ∡ D S A :=
    oangle_eq_of_angle_eq_of_sign_eq hangle hsign
  have h2zAQC : (2 : ℤ) • ∡ A Q C = (2 : ℤ) • ∡ D S A := by rw [hoangle]
  -- the directed angle chain
  have hA : (2 : ℤ) • ∡ P Q S = (2 : ℤ) • ∡ A Q S :=
    Collinear.two_zsmul_oangle_eq_left
      (collinear_triple_of_mem_affineSpan_pair (p₁ := P) (p₂ := Q) (p₃ := A) (p₄ := A) (p₅ := B)
        P_mem_AB Q_mem_AB (left_mem_affineSpan_pair ℝ A B))
      hPQ hAQ
  have hB : (2 : ℤ) • ∡ A Q S = (2 : ℤ) • ∡ A Q C + (2 : ℤ) • ∡ C Q S := by
    rw [← oangle_add (p₁ := A) (p₂ := C) (p₃ := S) (p := Q) hAQ hCQ hSQ, smul_add]
  have hC : (2 : ℤ) • ∡ C Q S = (2 : ℤ) • ∡ C D S := by
    have hc : Cospherical ({C, Q, D, S} : Set Pt) := by
      simpa only [Set.insert_comm] using hconcyc.Cospherical
    exact Cospherical.two_zsmul_oangle_eq hc hCQ.symm hSQ.symm hDC hDS
  have hE : (2 : ℤ) • ∡ C D S = (2 : ℤ) • ∡ R D S :=
    Collinear.two_zsmul_oangle_eq_left
      (collinear_triple_of_mem_affineSpan_pair (p₁ := C) (p₂ := D) (p₃ := R) (p₄ := C) (p₅ := D)
        (left_mem_affineSpan_pair ℝ C D) (right_mem_affineSpan_pair ℝ C D) R_mem_CD)
      hDC.symm hRD
  have hF : (2 : ℤ) • ∡ D S A = (2 : ℤ) • ∡ D S R :=
    Collinear.two_zsmul_oangle_eq_right
      (collinear_triple_of_mem_affineSpan_pair (p₁ := A) (p₂ := S) (p₃ := R) (p₄ := A) (p₅ := E)
        (left_mem_affineSpan_pair ℝ A E) S_mem_AE R_mem_AE)
      hAS hRS
  have hG : (2 : ℤ) • ∡ R D S + (2 : ℤ) • ∡ D S R = (2 : ℤ) • ∡ D R S := by
    have htri := oangle_add_oangle_add_oangle_eq_pi (p₁ := R) (p₂ := D) (p₃ := S) hRD.symm hDS.symm hRS
    have hrev := oangle_add_oangle_rev D R S
    have hsd : ∡ S R D = -∡ D R S := by
      rw [eq_neg_iff_add_eq_zero, add_comm]
      exact hrev
    rw [hsd] at htri
    have h1 : ∡ R D S + ∡ D S R = (Real.pi : Real.Angle) + ∡ D R S := by
      rw [← htri]; abel
    calc (2 : ℤ) • ∡ R D S + (2 : ℤ) • ∡ D S R
        = (2 : ℤ) • (∡ R D S + ∡ D S R) := by rw [smul_add]
      _ = (2 : ℤ) • ((Real.pi : Real.Angle) + ∡ D R S) := by rw [h1]
      _ = (2 : ℤ) • (Real.pi : Real.Angle) + (2 : ℤ) • ∡ D R S := by rw [smul_add]
      _ = 0 + (2 : ℤ) • ∡ D R S := by rw [Real.Angle.two_zsmul_coe_pi]
      _ = (2 : ℤ) • ∡ D R S := zero_add _
  have hH : (2 : ℤ) • ∡ D R S = (2 : ℤ) • ∡ P R S :=
    Collinear.two_zsmul_oangle_eq_left
      (collinear_triple_of_mem_affineSpan_pair (p₁ := D) (p₂ := R) (p₃ := P) (p₄ := C) (p₅ := D)
        (right_mem_affineSpan_pair ℝ C D) R_mem_CD P_mem_CD)
      hRD.symm hPR
  have hfinal : (2 : ℤ) • ∡ P Q S = (2 : ℤ) • ∡ P R S := by
    calc (2 : ℤ) • ∡ P Q S = (2 : ℤ) • ∡ A Q S := hA
      _ = (2 : ℤ) • ∡ A Q C + (2 : ℤ) • ∡ C Q S := hB
      _ = (2 : ℤ) • ∡ D S A + (2 : ℤ) • ∡ C D S := by rw [h2zAQC, hC]
      _ = (2 : ℤ) • ∡ D S R + (2 : ℤ) • ∡ R D S := by rw [hF, hE]
      _ = (2 : ℤ) • ∡ R D S + (2 : ℤ) • ∡ D S R := by rw [add_comm]
      _ = (2 : ℤ) • ∡ D R S := hG
      _ = (2 : ℤ) • ∡ P R S := hH
  -- non-collinearity of P, Q, S
  have hnc : ¬ Collinear ℝ ({P, Q, S} : Set Pt) := by
    intro hcol
    have hSline : S ∈ line[ℝ, P, Q] :=
      Collinear.mem_affineSpan_of_mem_of_ne hcol (by simp) (by simp) (by simp) hPQ
    have hPQline : line[ℝ, P, Q] = line[ℝ, A, B] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne P_mem_AB Q_mem_AB hPQ
    have hSAB : S ∈ line[ℝ, A, B] := hPQline ▸ hSline
    exact hAS (hmeet hSAB S_mem_AE).symm
  have hres : Concyclic ({P, Q, R, S} : Set Pt) :=
    concyclic_of_two_zsmul_oangle_eq_of_not_collinear hfinal hnc
  have hset : ({P, Q, R, S} : Set Pt) = {P, S, Q, R} := by
    ext x
    simp [Set.mem_insert_iff, or_comm, or_left_comm]
  rwa [hset] at hres
