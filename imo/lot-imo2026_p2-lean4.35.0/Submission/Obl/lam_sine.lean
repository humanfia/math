import Mathlib
import ChallengeDeps
import Submission.Obl.sine_rule_L
set_option linter.unusedVariables false
set_option autoImplicit false

open EuclideanGeometry
open scoped EuclideanGeometry
open Real

namespace Submission.Obl.lam_sine

lemma collinear_of_vsub_eq_smul {X Y Z : Plane} {r : ℝ}
    (h : Z -ᵥ X = r • (Y -ᵥ X)) : Collinear ℝ ({X, Y, Z} : Set Plane) := by
  rw [collinear_iff_of_mem (by simp : X ∈ ({X, Y, Z} : Set Plane))]
  refine ⟨Y -ᵥ X, ?_⟩
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨r, by rw [eq_vadd_iff_vsub_eq]; exact h⟩

lemma linearIndependent_pair_of_not_collinear {X Y Z : Plane}
    (h : ¬ Collinear ℝ ({X, Y, Z} : Set Plane)) :
    LinearIndependent ℝ ![Y -ᵥ X, Z -ᵥ X] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hYX : Y -ᵥ X ≠ 0 := by
    intro h0
    exact (ne₁₂_of_not_collinear h).symm (vsub_eq_zero_iff_eq.mp h0)
  have hg' : g 0 • (Y -ᵥ X) + g 1 • (Z -ᵥ X) = 0 := by simpa using hg
  have h1 : g 1 = 0 := by
    by_contra h1
    have hZ : Z -ᵥ X = (-g 0 / g 1) • (Y -ᵥ X) := by
      have h' : g 1 • (Z -ᵥ X) = (-g 0) • (Y -ᵥ X) := by
        have h2 : g 1 • (Z -ᵥ X) = -(g 0 • (Y -ᵥ X)) := by
          rw [eq_neg_iff_add_eq_zero, add_comm]; exact hg'
        rw [← neg_smul] at h2; exact h2
      calc Z -ᵥ X = (g 1)⁻¹ • (g 1 • (Z -ᵥ X)) := by
                rw [smul_smul, inv_mul_cancel₀ h1, one_smul]
        _ = (g 1)⁻¹ • ((-g 0) • (Y -ᵥ X)) := by rw [h']
        _ = (-g 0 / g 1) • (Y -ᵥ X) := by rw [smul_smul]; congr 1; ring
    exact h (collinear_of_vsub_eq_smul hZ)
  have h0 : g 0 = 0 := by
    have h' : g 0 • (Y -ᵥ X) = 0 := by rw [h1, zero_smul, add_zero] at hg'; exact hg'
    exact (smul_eq_zero.mp h').resolve_right hYX
  intro i
  fin_cases i
  · exact h0
  · exact h1

lemma not_collinear_swap12 {P Q R : Plane} (h : ¬ Collinear ℝ ({P, Q, R} : Set Plane)) :
    ¬ Collinear ℝ ({Q, P, R} : Set Plane) := by
  intro hc
  apply h
  have hset : ({P, Q, R} : Set Plane) = {Q, P, R} := by
    ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  rwa [hset]

lemma not_collinear_swap23 {P Q R : Plane} (h : ¬ Collinear ℝ ({P, Q, R} : Set Plane)) :
    ¬ Collinear ℝ ({P, R, Q} : Set Plane) := by
  intro hc
  apply h
  have hset : ({P, Q, R} : Set Plane) = {P, R, Q} := by
    ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  rwa [hset]

end Submission.Obl.lam_sine

namespace Submission.Obl.lam_sine

/-- A point that is a strict affine combination of three non-collinear points is not
collinear with the first two of them. -/
lemma not_collinear_fst_snd {X Y Z P : Plane}
    (hXYZ : ¬ Collinear ℝ ({X, Y, Z} : Set Plane))
    {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hsum : a + b + c = 1)
    (hP : P = a • X + b • Y + c • Z) :
    ¬ Collinear ℝ ({X, Y, P} : Set Plane) := by
  have hlin := linearIndependent_pair_of_not_collinear hXYZ
  intro hcol
  have hPX : P -ᵥ X = b • (Y -ᵥ X) + c • (Z -ᵥ X) := by
    rw [hP]
    have ha' : a = 1 - b - c := by linarith
    rw [ha']
    simp only [vsub_eq_sub]
    module
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (by simp : X ∈ ({X, Y, P} : Set Plane))).mp hcol
  obtain ⟨rY, hY⟩ := hv Y (by simp)
  obtain ⟨rP, hPv⟩ := hv P (by simp)
  have hrY : rY ≠ 0 := by
    intro h0
    have : Y = X := by rw [hY, h0, zero_smul, zero_vadd]
    exact (ne₁₂_of_not_collinear hXYZ) this.symm
  have hYv : Y -ᵥ X = rY • v := by rw [hY]; simp
  have hPv' : P -ᵥ X = rP • v := by rw [hPv]; simp
  have hrel : c • (Z -ᵥ X) = (rP / rY - b) • (Y -ᵥ X) := by
    have h1 : rP • v = b • (rY • v) + c • (Z -ᵥ X) := by rw [← hPv', hPX, hYv]
    have h2 : c • (Z -ᵥ X) = rP • v - b • (rY • v) := by rw [h1]; abel
    calc c • (Z -ᵥ X) = rP • v - b • (rY • v) := h2
      _ = (rP - b * rY) • v := by rw [smul_smul]; module
      _ = ((rP - b * rY) / rY) • (rY • v) := by rw [smul_smul, div_mul_cancel₀ _ hrY]
      _ = (rP / rY - b) • (Y -ᵥ X) := by rw [hYv]; congr 1; field_simp
  have hzero : (rP / rY - b) • (Y -ᵥ X) + (-c) • (Z -ᵥ X) = 0 := by
    rw [← hrel, ← add_smul]; simp
  have hcc := hlin.eq_zero_of_pair hzero
  exact hc.ne' (neg_eq_zero.mp hcc.2)

lemma not_collinear_fst_trd {X Y Z P : Plane}
    (hXYZ : ¬ Collinear ℝ ({X, Y, Z} : Set Plane))
    {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hsum : a + b + c = 1)
    (hP : P = a • X + b • Y + c • Z) :
    ¬ Collinear ℝ ({X, Z, P} : Set Plane) := by
  have hXZY : ¬ Collinear ℝ ({X, Z, Y} : Set Plane) := not_collinear_swap23 hXYZ
  have hP' : P = a • X + c • Z + b • Y := by rw [hP]; module
  exact not_collinear_fst_snd hXZY ha hc hb (by linarith) hP'

lemma not_collinear_snd_trd {X Y Z P : Plane}
    (hXYZ : ¬ Collinear ℝ ({X, Y, Z} : Set Plane))
    {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hsum : a + b + c = 1)
    (hP : P = a • X + b • Y + c • Z) :
    ¬ Collinear ℝ ({Y, Z, P} : Set Plane) := by
  have hYZX : ¬ Collinear ℝ ({Y, Z, X} : Set Plane) :=
    not_collinear_swap23 (not_collinear_swap12 hXYZ)
  have hP' : P = b • Y + c • Z + a • X := by rw [hP]; module
  exact not_collinear_fst_snd hYZX hb hc ha (by linarith) hP'

end Submission.Obl.lam_sine

open Submission.Obl.lam_sine in
theorem Submission.lam_sine : ∀ (A B C K L O M N : Plane), ¬ Collinear ℝ ({A, B, C} : Set Plane) → M = midpoint ℝ A B → N = midpoint ℝ A C → InsideTriangle B M C K → InsideTriangle B N C L → InsideAngle L B A K → InsideAngle A C K L → EuclideanGeometry.angle K B A = EuclideanGeometry.angle A C L → IsCircumcentre A K L O → dist A B ≠ dist A C → 2 * dist C L * Real.sin (EuclideanGeometry.angle A B L) = dist A C * Real.sin (EuclideanGeometry.angle K B L) → 2 * dist B K * Real.sin (EuclideanGeometry.angle A C K) = dist A B * Real.sin (EuclideanGeometry.angle L C K) → (dist A K * Real.sin (EuclideanGeometry.angle K B A + EuclideanGeometry.angle B A K) = dist A B * Real.sin (EuclideanGeometry.angle K B A) ∧ dist A L * Real.sin (EuclideanGeometry.angle A C L + EuclideanGeometry.angle C A L) = dist A C * Real.sin (EuclideanGeometry.angle A C L) ∧ dist A C * Real.sin (EuclideanGeometry.angle A C B) = dist A B * Real.sin (EuclideanGeometry.angle A B C) ∧ EuclideanGeometry.angle K A L + EuclideanGeometry.angle B A K + EuclideanGeometry.angle C A L = EuclideanGeometry.angle B A C ∧ EuclideanGeometry.angle B A C + EuclideanGeometry.angle A B C + EuclideanGeometry.angle A C B = Real.pi ∧ dist A K * Real.sin (EuclideanGeometry.angle K A L) * Real.cos (EuclideanGeometry.angle A L K) = (dist A L - dist A K * Real.cos (EuclideanGeometry.angle K A L)) * Real.sin (EuclideanGeometry.angle A L K)) := by
  intro A B C K L O M N hABC hM hN hKtri hLtri hKa hLa h1 hO hne hE2 hE3
  -- distinctness
  have hAB : A ≠ B := ne₁₂_of_not_collinear hABC
  have hBA : B ≠ A := hAB.symm
  have hBAC : ¬ Collinear ℝ ({B, A, C} : Set Plane) := not_collinear_swap12 hABC
  have hACB : ¬ Collinear ℝ ({A, C, B} : Set Plane) := not_collinear_swap23 hABC
  have hCAB : ¬ Collinear ℝ ({C, A, B} : Set Plane) := not_collinear_swap12 hACB
  have hAC : A ≠ C := ne₁₂_of_not_collinear hACB
  have hCA : C ≠ A := hAC.symm
  have hBC : B ≠ C := by
    have h : ¬ Collinear ℝ ({B, C, A} : Set Plane) :=
      not_collinear_swap23 (not_collinear_swap12 hABC)
    exact ne₁₂_of_not_collinear h
  -- affine coordinates of K and L in ABC
  obtain ⟨ka, kb, kc, hka, hkb, hkc, hksum, hKrep⟩ := hKtri
  obtain ⟨la, lb, lc, hla, hlb, hlc, hlsume, hLrep⟩ := hLtri
  have hKABC : K = (kb * 2⁻¹) • A + (ka + kb * 2⁻¹) • B + kc • C := by
    rw [hKrep, hM, midpoint_eq_smul_add, invOf_eq_inv]
    module
  have hLABC : L = (lb * 2⁻¹) • A + la • B + (lb * 2⁻¹ + lc) • C := by
    rw [hLrep, hN, midpoint_eq_smul_add, invOf_eq_inv, smul_add]
    module
  -- non-collinearity of the relevant triples
  have hsumK : (kb * 2⁻¹) + (ka + kb * 2⁻¹) + kc = 1 := by linarith
  have hKposA : 0 < kb * 2⁻¹ := by positivity
  have hKposB : 0 < ka + kb * 2⁻¹ := by positivity
  have hK_reord : K = (ka + kb * 2⁻¹) • B + (kb * 2⁻¹) • A + kc • C := by
    rw [hKABC]; module
  have hBAK : ¬ Collinear ℝ ({B, A, K} : Set Plane) :=
    not_collinear_fst_snd hBAC hKposB hKposA hkc (by linarith) hK_reord
  have hBCK : ¬ Collinear ℝ ({B, C, K} : Set Plane) :=
    not_collinear_fst_trd hBAC hKposB hKposA hkc (by linarith) hK_reord
  have hL_reord : L = la • B + (lb * 2⁻¹) • A + (lb * 2⁻¹ + lc) • C := by rw [hLABC]; module
  have hsumL : la + (lb * 2⁻¹) + (lb * 2⁻¹ + lc) = 1 := by linarith
  have hLposA : 0 < la := hla
  have hLposB : 0 < lb * 2⁻¹ := by positivity
  have hLposC : 0 < lb * 2⁻¹ + lc := by positivity
  have hBAL : ¬ Collinear ℝ ({B, A, L} : Set Plane) :=
    not_collinear_fst_snd hBAC hLposA hLposB hLposC hsumL hL_reord
  have hBCL : ¬ Collinear ℝ ({B, C, L} : Set Plane) :=
    not_collinear_fst_trd hBAC hLposA hLposB hLposC hsumL hL_reord
  have hAKne : A ≠ K := ne₂₃_of_not_collinear hBAK
  have hALne : A ≠ L := ne₂₃_of_not_collinear hBAL
  have hBKne : B ≠ K := ne₁₃_of_not_collinear hBAK
  have hCLne : C ≠ L := ne₂₃_of_not_collinear hBCL
  refine ⟨?f1, ?f2, ?f3, ?f4, ?f5, ?f6⟩
  · -- fact 1
    have hS5 : dist B K * Real.sin (∠ K B A + ∠ B A K) = dist A B * Real.sin (∠ B A K) := by
      have hsumABK : ∠ A B K + ∠ B K A + ∠ K A B = π :=
        angle_add_angle_add_angle_eq_pi (p₁ := A) (p₂ := B) (p₃ := K) hBA
      have hBKA : (∠ B K A) = π - ∠ K B A - ∠ B A K := by
        rw [show (∠ A B K) = ∠ K B A from EuclideanGeometry.angle_comm A B K,
            show (∠ K A B) = ∠ B A K from EuclideanGeometry.angle_comm K A B] at hsumABK
        linarith [hsumABK]
      have hsinBKA : Real.sin (∠ B K A) = Real.sin (∠ K B A + ∠ B A K) := by
        rw [hBKA, show π - ∠ K B A - ∠ B A K = π - (∠ K B A + ∠ B A K) by ring,
            Real.sin_pi_sub]
      have h := law_sin (p₁ := K) (p₂ := A) (p₃ := B)
      rw [show (∠ K A B) = ∠ B A K from EuclideanGeometry.angle_comm K A B, hsinBKA] at h
      linarith [h]
    have hi1 : dist B K * Real.sin (∠ K B A) = dist A K * Real.sin (∠ B A K) := by
      have h := law_sin (p₁ := A) (p₂ := B) (p₃ := K)
      rw [show (∠ A B K) = ∠ K B A from EuclideanGeometry.angle_comm A B K,
          show (∠ K A B) = ∠ B A K from EuclideanGeometry.angle_comm K A B,
          dist_comm K A] at h
      linarith [h]
    have hBK : dist B K ≠ 0 := dist_ne_zero.mpr hBKne
    have hmul : dist B K * (dist A K * Real.sin (∠ K B A + ∠ B A K) - dist A B * Real.sin (∠ K B A)) = 0 := by
      linear_combination dist A K * hS5 - dist A B * hi1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hBK)
  · -- fact 2
    have hS6 : dist C L * Real.sin (∠ A C L + ∠ C A L) = dist A C * Real.sin (∠ C A L) := by
      have hsumACL : ∠ A C L + ∠ C L A + ∠ L A C = π :=
        angle_add_angle_add_angle_eq_pi (p₁ := A) (p₂ := C) (p₃ := L) hCA
      have hCLA : (∠ C L A) = π - ∠ A C L - ∠ C A L := by
        rw [show (∠ L A C) = ∠ C A L from EuclideanGeometry.angle_comm L A C] at hsumACL
        linarith [hsumACL]
      have hsinCLA : Real.sin (∠ C L A) = Real.sin (∠ A C L + ∠ C A L) := by
        rw [hCLA, show π - ∠ A C L - ∠ C A L = π - (∠ A C L + ∠ C A L) by ring,
            Real.sin_pi_sub]
      have h := law_sin (p₁ := L) (p₂ := A) (p₃ := C)
      rw [show (∠ L A C) = ∠ C A L from EuclideanGeometry.angle_comm L A C, hsinCLA] at h
      linarith [h]
    have hi2 : dist C L * Real.sin (∠ A C L) = dist A L * Real.sin (∠ C A L) := by
      have h := law_sin (p₁ := A) (p₂ := C) (p₃ := L)
      rw [show (∠ L A C) = ∠ C A L from EuclideanGeometry.angle_comm L A C,
          dist_comm L A] at h
      linarith [h]
    have hCL : dist C L ≠ 0 := dist_ne_zero.mpr hCLne
    have hmul : dist C L * (dist A L * Real.sin (∠ A C L + ∠ C A L) - dist A C * Real.sin (∠ A C L)) = 0 := by
      linear_combination dist A L * hS6 - dist A C * hi2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hCL)
  · -- fact 3
    have h := law_sin (p₁ := B) (p₂ := C) (p₃ := A)
    rw [show (∠ B C A) = ∠ A C B from EuclideanGeometry.angle_comm B C A,
        dist_comm C A] at h
    linarith [h]
  · -- fact 4
    obtain ⟨ss, tt, hss, htt, hKdec⟩ := hKa
    obtain ⟨ss', tt', hss', htt', hLdec⟩ := hLa
    have hsubK : ka = 1 - kb - kc := by linarith
    have hsubL : la = 1 - lb - lc := by linarith
    have hKA_ABC : K - A = (ka + kb * 2⁻¹) • (B - A) + kc • (C - A) := by
      rw [hKABC, hsubK]; module
    have hLA_ABC : L - A = la • (B - A) + (lb * 2⁻¹ + lc) • (C - A) := by
      rw [hLABC, hsubL]; module
    have hKB : K - B = (kb * 2⁻¹) • (A - B) + kc • (C - B) := by
      rw [hKABC, hsubK]; module
    have hLB : L - B = (lb * 2⁻¹) • (A - B) + (lb * 2⁻¹ + lc) • (C - B) := by
      rw [hLABC, hsubL]; module
    have hLC : L - C = (lb * 2⁻¹) • (A - C) + la • (B - C) := by
      rw [hLABC, hsubL]; module
    have hKC : K - C = (kb * 2⁻¹) • (A - C) + (ka + kb * 2⁻¹) • (B - C) := by
      rw [hKABC, hsubK]; module
    -- coefficient identity from hKa
    have hKdec' : (kb * 2⁻¹) • (A - B) + kc • (C - B)
        = ss • ((lb * 2⁻¹) • (A - B) + (lb * 2⁻¹ + lc) • (C - B)) + tt • (A - B) := by
      rw [← hKB, hKdec, hLB]
    have e1 : ((kb * 2⁻¹) - (ss * (lb * 2⁻¹) + tt)) • (A - B)
        + (kc - ss * (lb * 2⁻¹ + lc)) • (C - B) = 0 := by
      rw [sub_smul, sub_smul]
      have h3 : (kb * 2⁻¹) • (A - B) + kc • (C - B)
          = (ss * (lb * 2⁻¹) + tt) • (A - B) + (ss * (lb * 2⁻¹ + lc)) • (C - B) := by
        rw [hKdec']; module
      have h4 : (kb * 2⁻¹) • (A - B) + kc • (C - B)
          - ((ss * (lb * 2⁻¹) + tt) • (A - B) + (ss * (lb * 2⁻¹ + lc)) • (C - B)) = 0 := by
        rw [h3]; abel
      convert h4 using 2 <;> abel
    have hlinB : LinearIndependent ℝ ![A - B, C - B] := by
      simpa only [vsub_eq_sub] using linearIndependent_pair_of_not_collinear hBAC
    have hcoefK := hlinB.eq_zero_of_pair e1
    have hssC : ss * (lb * 2⁻¹ + lc) = kc := by linarith [hcoefK.2]
    have httpos : 0 < (kb * 2⁻¹) - ss * (lb * 2⁻¹) := by linarith [hcoefK.1, htt]
    have hI : (kb * 2⁻¹) * (lb * 2⁻¹ + lc) > kc * (lb * 2⁻¹) := by
      have hmul : 0 < ((kb * 2⁻¹) - ss * (lb * 2⁻¹)) * (lb * 2⁻¹ + lc) :=
        mul_pos httpos hLposC
      have h2 : ((kb * 2⁻¹) - ss * (lb * 2⁻¹)) * (lb * 2⁻¹ + lc)
          = (kb * 2⁻¹) * (lb * 2⁻¹ + lc) - kc * (lb * 2⁻¹) := by
        linear_combination -(lb * 2⁻¹) * hssC
      linarith [hmul, h2]
    -- coefficient identity from hLa
    have hLdec' : (lb * 2⁻¹) • (A - C) + la • (B - C)
        = ss' • (A - C) + tt' • ((kb * 2⁻¹) • (A - C) + (ka + kb * 2⁻¹) • (B - C)) := by
      rw [← hLC, hLdec, hKC]
    have e2 : ((lb * 2⁻¹) - (ss' + tt' * (kb * 2⁻¹))) • (A - C)
        + (la - tt' * (ka + kb * 2⁻¹)) • (B - C) = 0 := by
      rw [sub_smul, sub_smul]
      have h3 : (lb * 2⁻¹) • (A - C) + la • (B - C)
          = (ss' + tt' * (kb * 2⁻¹)) • (A - C) + (tt' * (ka + kb * 2⁻¹)) • (B - C) := by
        rw [hLdec']; module
      have h4 : (lb * 2⁻¹) • (A - C) + la • (B - C)
          - ((ss' + tt' * (kb * 2⁻¹)) • (A - C) + (tt' * (ka + kb * 2⁻¹)) • (B - C)) = 0 := by
        rw [h3]; abel
      convert h4 using 2 <;> abel
    have hlinC : LinearIndependent ℝ ![A - C, B - C] := by
      simpa only [vsub_eq_sub] using linearIndependent_pair_of_not_collinear hCAB
    have hcoefL := hlinC.eq_zero_of_pair e2
    have htt'B : tt' * (ka + kb * 2⁻¹) = la := by linarith [hcoefL.2]
    have hss'pos : 0 < (lb * 2⁻¹) - tt' * (kb * 2⁻¹) := by linarith [hcoefL.1, hss']
    have hII : (lb * 2⁻¹) * (ka + kb * 2⁻¹) > la * (kb * 2⁻¹) := by
      have hmul : 0 < ((lb * 2⁻¹) - tt' * (kb * 2⁻¹)) * (ka + kb * 2⁻¹) :=
        mul_pos hss'pos hKposB
      have h2 : ((lb * 2⁻¹) - tt' * (kb * 2⁻¹)) * (ka + kb * 2⁻¹)
          = (lb * 2⁻¹) * (ka + kb * 2⁻¹) - la * (kb * 2⁻¹) := by
        linear_combination -(kb * 2⁻¹) * htt'B
      linarith [hmul, h2]
    -- the chain of ratios
    have hkB : 0 < ka + kb * 2⁻¹ := hKposB
    have hkA : 0 < kb * 2⁻¹ := hKposA
    have hlC : 0 < lb * 2⁻¹ + lc := hLposC
    have hkC : 0 < kc := hkc
    have hlB : 0 < la := hla
    have hchain1 : la / (ka + kb * 2⁻¹) < (lb * 2⁻¹) / (kb * 2⁻¹) := by
      rw [div_lt_div_iff₀ hkB hkA]; linarith [hII]
    have hchain2 : (lb * 2⁻¹) / (kb * 2⁻¹) < (lb * 2⁻¹ + lc) / kc := by
      rw [div_lt_div_iff₀ hkA hkC]; linarith [hI]
    have hgoal_ineq : la * kc < (lb * 2⁻¹ + lc) * (ka + kb * 2⁻¹) := by
      have h3 := lt_trans hchain1 hchain2
      rw [div_lt_div_iff₀ hkB hkC] at h3
      linarith [h3]
    -- K is inside the angle B A L
    have hp : 0 < (ka + kb * 2⁻¹) - (kc / (lb * 2⁻¹ + lc)) * la := by
      have hkey : (kc / (lb * 2⁻¹ + lc)) * la = kc * la / (lb * 2⁻¹ + lc) := by
        field_simp
      rw [hkey, sub_pos, div_lt_iff₀ hlC]
      linarith [hgoal_ineq]
    have hInside : InsideAngle B A L K := by
      refine ⟨(ka + kb * 2⁻¹) - (kc / (lb * 2⁻¹ + lc)) * la,
        kc / (lb * 2⁻¹ + lc), hp, div_pos hkC hlC, ?_⟩
      rw [hKA_ABC, hLA_ABC]
      have hq : kc / (lb * 2⁻¹ + lc) * (lb * 2⁻¹ + lc) = kc := by field_simp
      rw [smul_add, smul_smul, smul_smul, hq]
      module
    have hBAL_split := Submission.Obl.sine_rule_L.angle_eq_add_of_insideAngle
      (X := B) (Y := A) (Z := L) (P := K) hALne.symm hInside
    -- L is inside the angle B A C
    have hInsideL : InsideAngle B A C L := by
      refine ⟨la, lb * 2⁻¹ + lc, hla, hLposC, ?_⟩
      rw [hLABC, hsubL]; module
    have hBAC_split := Submission.Obl.sine_rule_L.angle_eq_add_of_insideAngle
      (X := B) (Y := A) (Z := C) (P := L) hCA hInsideL
    -- assemble
    have hcomm : (∠ L A C) = ∠ C A L := EuclideanGeometry.angle_comm L A C
    linarith [hBAL_split, hBAC_split, hcomm]
  · -- fact 5
    have h := angle_add_angle_add_angle_eq_pi (p₁ := C) (p₂ := A) (p₃ := B) hAC
    rwa [show (∠ C A B) = ∠ B A C from EuclideanGeometry.angle_comm C A B,
        show (∠ B C A) = ∠ A C B from EuclideanGeometry.angle_comm B C A] at h
  · -- fact 6
    have hsinLam : Real.sin (∠ A L K) * dist L K = Real.sin (∠ K A L) * dist A K := by
      have h := law_sin (p₁ := A) (p₂ := L) (p₃ := K)
      rwa [dist_comm K A] at h
    have hcosLam : dist A K * dist A K = dist A L * dist A L + dist L K * dist L K - 2 * dist A L * dist L K * Real.cos (∠ A L K) := by
      have h := law_cos (p₁ := A) (p₂ := L) (p₃ := K)
      rw [dist_comm K L] at h
      simpa only [pow_two] using h
    have hcosMu : dist L K * dist L K = dist A K * dist A K + dist A L * dist A L - 2 * dist A K * dist A L * Real.cos (∠ K A L) := by
      have h := law_cos (p₁ := K) (p₂ := A) (p₃ := L)
      rw [dist_comm K A, dist_comm L A, dist_comm K L] at h
      simpa only [pow_two] using h
    have hAL0 : dist A L ≠ 0 := dist_ne_zero.mpr hALne
    have step1 : dist A K * Real.sin (∠ K A L) * Real.cos (∠ A L K)
        = Real.sin (∠ A L K) * dist L K * Real.cos (∠ A L K) := by
      linear_combination (-Real.cos (∠ A L K)) * hsinLam
    have step2 : Real.sin (∠ A L K) * dist L K * Real.cos (∠ A L K)
        = Real.sin (∠ A L K) * ((dist A L * dist A L + dist L K * dist L K - dist A K * dist A K) / (2 * dist A L)) := by
      have h2 : 2 * dist A L * dist L K * Real.cos (∠ A L K)
          = dist A L * dist A L + dist L K * dist L K - dist A K * dist A K := by
        linarith [hcosLam]
      have h2' : dist L K * Real.cos (∠ A L K)
          = (dist A L * dist A L + dist L K * dist L K - dist A K * dist A K) / (2 * dist A L) := by
        field_simp
        linarith [h2]
      calc Real.sin (∠ A L K) * dist L K * Real.cos (∠ A L K)
          = Real.sin (∠ A L K) * (dist L K * Real.cos (∠ A L K)) := by ring
        _ = Real.sin (∠ A L K) * ((dist A L * dist A L + dist L K * dist L K - dist A K * dist A K) / (2 * dist A L)) := by
            rw [h2']
    have step3 : Real.sin (∠ A L K) * ((dist A L * dist A L + dist L K * dist L K - dist A K * dist A K) / (2 * dist A L))
        = (dist A L - dist A K * Real.cos (∠ K A L)) * Real.sin (∠ A L K) := by
      have h3 : dist A L * dist A L + dist L K * dist L K - dist A K * dist A K
          = 2 * dist A L * (dist A L - dist A K * Real.cos (∠ K A L)) := by
        linear_combination hcosMu
      rw [h3]
      field_simp
    exact step1.trans (step2.trans step3)
