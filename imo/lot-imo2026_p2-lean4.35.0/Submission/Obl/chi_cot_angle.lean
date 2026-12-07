import Mathlib
import ChallengeDeps
import Submission.Obl.sine_rule_L
set_option linter.unusedVariables false
set_option autoImplicit false

open EuclideanGeometry
open scoped EuclideanGeometry
open Real

namespace Submission.Obl.chi_cot_angle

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

end Submission.Obl.chi_cot_angle

namespace Submission.Obl.chi_cot_angle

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

end Submission.Obl.chi_cot_angle


open Submission.Obl.chi_cot_angle in
theorem Submission.chi_cot_angle : ∀ (A B C K L O M N : Plane), ¬ Collinear ℝ ({A, B, C} : Set Plane) → M = midpoint ℝ A B → N = midpoint ℝ A C → InsideTriangle B M C K → InsideTriangle B N C L → InsideAngle L B A K → InsideAngle A C K L → EuclideanGeometry.angle K B A = EuclideanGeometry.angle A C L → IsCircumcentre A K L O → dist A B ≠ dist A C → 2 * dist C L * Real.sin (EuclideanGeometry.angle A B L) = dist A C * Real.sin (EuclideanGeometry.angle K B L) → 2 * dist B K * Real.sin (EuclideanGeometry.angle A C K) = dist A B * Real.sin (EuclideanGeometry.angle L C K) → dist A L * Real.sin (EuclideanGeometry.angle K A L) * Real.cos (EuclideanGeometry.angle A K L) = (dist A K - dist A L * Real.cos (EuclideanGeometry.angle K A L)) * Real.sin (EuclideanGeometry.angle A K L) := by
  intro A B C K L O M N hABC hM hN hKtri hLtri hKa hLa h1 hO hne hE2 hE3
  obtain ⟨ka, kb, kc, hka, hkb, hkc, hksum, hKrep⟩ := hKtri
  have hKABC : K = (kb * 2⁻¹) • A + (ka + kb * 2⁻¹) • B + kc • C := by
    rw [hKrep, hM, midpoint_eq_smul_add, invOf_eq_inv]
    module
  have hABK : ¬ Collinear ℝ ({A, B, K} : Set Plane) := by
    have hKpos1 : 0 < kb * 2⁻¹ := by positivity
    have hKpos2 : 0 < ka + kb * 2⁻¹ := by positivity
    have hsumK : (kb * 2⁻¹) + (ka + kb * 2⁻¹) + kc = 1 := by linarith
    exact not_collinear_fst_snd hABC hKpos1 hKpos2 hkc hsumK hKABC
  have hAKne : A ≠ K := ne₁₃_of_not_collinear hABK
  have hsinChi : Real.sin (∠ A K L) * dist L K = Real.sin (∠ K A L) * dist A L := by
    have h := law_sin (p₁ := A) (p₂ := K) (p₃ := L)
    rw [EuclideanGeometry.angle_comm L A K, dist_comm L A, dist_comm K L] at h
    exact h
  have hcosChi : dist A L * dist A L = dist A K * dist A K + dist L K * dist L K - 2 * dist A K * dist L K * Real.cos (∠ A K L) := by
    have h := law_cos (p₁ := A) (p₂ := K) (p₃ := L)
    simpa only [pow_two] using h
  have hcosMu : dist L K * dist L K = dist A K * dist A K + dist A L * dist A L - 2 * dist A K * dist A L * Real.cos (∠ K A L) := by
    have h := law_cos (p₁ := K) (p₂ := A) (p₃ := L)
    rw [dist_comm K A, dist_comm L A, dist_comm K L] at h
    simpa only [pow_two] using h
  have hAK0 : dist A K ≠ 0 := dist_ne_zero.mpr hAKne
  have step1 : dist A L * Real.sin (∠ K A L) * Real.cos (∠ A K L)
      = Real.sin (∠ A K L) * dist L K * Real.cos (∠ A K L) := by
    linear_combination (-Real.cos (∠ A K L)) * hsinChi
  have step2 : Real.sin (∠ A K L) * dist L K * Real.cos (∠ A K L)
      = Real.sin (∠ A K L) * ((dist A K * dist A K + dist L K * dist L K - dist A L * dist A L) / (2 * dist A K)) := by
    have h2 : 2 * dist A K * dist L K * Real.cos (∠ A K L)
        = dist A K * dist A K + dist L K * dist L K - dist A L * dist A L := by
      linarith [hcosChi]
    have h2' : dist L K * Real.cos (∠ A K L)
        = (dist A K * dist A K + dist L K * dist L K - dist A L * dist A L) / (2 * dist A K) := by
      field_simp
      linarith [h2]
    calc Real.sin (∠ A K L) * dist L K * Real.cos (∠ A K L)
        = Real.sin (∠ A K L) * (dist L K * Real.cos (∠ A K L)) := by ring
      _ = Real.sin (∠ A K L) * ((dist A K * dist A K + dist L K * dist L K - dist A L * dist A L) / (2 * dist A K)) := by
          rw [h2']
  have step3 : Real.sin (∠ A K L) * ((dist A K * dist A K + dist L K * dist L K - dist A L * dist A L) / (2 * dist A K))
      = (dist A K - dist A L * Real.cos (∠ K A L)) * Real.sin (∠ A K L) := by
    have h3 : dist A K * dist A K + dist L K * dist L K - dist A L * dist A L
        = 2 * dist A K * (dist A K - dist A L * Real.cos (∠ K A L)) := by
      linear_combination hcosMu
    rw [h3]
    field_simp
  exact step1.trans (step2.trans step3)
