import Mathlib
import ChallengeDeps
import Submission.Obl.iso_angle_conv
import Submission.Obl.lensM_position
import Submission.Obl.lam_sine
set_option linter.unusedVariables false

/-!
# `Submission.dagger_sines`

The six sines of the configuration are non-zero: `sin ∠ACB`, `sin (∠KBA + ∠CAL)`,
`sin ∠ALK`, `sin ∠LCK`, `sin ∠AKL` and `sin ∠KBL`.
-/

open EuclideanGeometry
open scoped EuclideanGeometry

namespace Submission.Obl.dagger_sines

/-- A cyclic permutation of a collinear triple is collinear. -/
lemma collinear_cycle' {P Q R : Plane} (h : Collinear ℝ ({P, Q, R} : Set Plane)) :
    Collinear ℝ ({Q, R, P} : Set Plane) := by
  have heq : ({Q, R, P} : Set Plane) = {P, Q, R} := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rwa [heq]

end Submission.Obl.dagger_sines

theorem Submission.dagger_sines : ∀ (A B C K L O M N : Plane), ¬ Collinear ℝ ({A, B, C} : Set Plane) → M = midpoint ℝ A B → N = midpoint ℝ A C → InsideTriangle B M C K → InsideTriangle B N C L → InsideAngle L B A K → InsideAngle A C K L → EuclideanGeometry.angle K B A = EuclideanGeometry.angle A C L → IsCircumcentre A K L O → Real.sin (EuclideanGeometry.angle A C B) ≠ 0 ∧ Real.sin (EuclideanGeometry.angle K B A + EuclideanGeometry.angle C A L) ≠ 0 ∧ Real.sin (EuclideanGeometry.angle A L K) ≠ 0 ∧ Real.sin (EuclideanGeometry.angle L C K) ≠ 0 ∧ Real.sin (EuclideanGeometry.angle A K L) ≠ 0 ∧ Real.sin (EuclideanGeometry.angle K B L) ≠ 0 := by
  intro A B C K L O M N hABC hM hN hK hL hKa hLa h1 hO
  -- `K` and `L` as strictly positive affine combinations of `A`, `B`, `C`
  obtain ⟨aK, bK, cK, haK, hbK, hcK, hsumK, hKrepr⟩ :=
    Submission.Obl.iso_angle_conv.insideTriangle_of_inside_midpoint hM hK
  obtain ⟨aL, bL, cL, haL, hbL, hcL, hsumL, hLrepr⟩ :=
    Submission.Obl.iso_angle_conv.insideTriangle_of_inside_midpoint_right hN hL
  have hAC : A ≠ C := ne₁₃_of_not_collinear hABC
  refine ⟨?h1', ?h2', ?h3', ?h4', ?h5', ?h6'⟩
  · -- (1) `sin ∠ACB ≠ 0`
    have hACB : ¬ Collinear ℝ ({A, C, B} : Set Plane) :=
      Submission.Obl.lam_sine.not_collinear_swap23 hABC
    exact sin_ne_zero_of_not_collinear hACB
  · -- (2) `sin (∠KBA + ∠CAL) ≠ 0`
    have hACB : ¬ Collinear ℝ ({A, C, B} : Set Plane) :=
      Submission.Obl.lam_sine.not_collinear_swap23 hABC
    have hACL : ¬ Collinear ℝ ({A, C, L} : Set Plane) :=
      Submission.Obl.lam_sine.not_collinear_fst_snd hACB haL hcL hbL (by linarith)
        (by rw [hLrepr]; module)
    have hCLA : ¬ Collinear ℝ ({C, L, A} : Set Plane) :=
      Submission.Obl.lam_sine.not_collinear_swap23
        (Submission.Obl.lam_sine.not_collinear_swap12 hACL)
    have hsinCLA : Real.sin (∠ C L A) ≠ 0 := sin_ne_zero_of_not_collinear hCLA
    have hsumACL :=
      EuclideanGeometry.angle_add_angle_add_angle_eq_pi (p₁ := A) (p₂ := C) (p₃ := L) hAC.symm
    have hCLAeq : ∠ C L A = Real.pi - (∠ A C L + ∠ C A L) := by
      rw [EuclideanGeometry.angle_comm L A C] at hsumACL
      linarith
    have hsin2 : Real.sin (∠ A C L + ∠ C A L) = Real.sin (∠ C L A) := by
      rw [hCLAeq, Real.sin_pi_sub]
    rw [h1, hsin2]
    exact hsinCLA
  · -- (3) `sin ∠ALK ≠ 0`
    have hACK0 : ¬ Collinear ℝ ({A, C, K} : Set Plane) :=
      Submission.Obl.lam_sine.not_collinear_fst_trd hABC haK hbK hcK hsumK hKrepr
    have hAKC : ¬ Collinear ℝ ({A, K, C} : Set Plane) :=
      Submission.Obl.lam_sine.not_collinear_swap23 hACK0
    -- `L` strictly inside the triangle `A K C`
    have hAKCL : InsideTriangle A K C L :=
      Submission.Obl.lensM_position.insideTriangle_AKC hABC hM hN hK hL hKa hLa
    obtain ⟨a1, b1, c1, ha1, hb1, hc1, hsum1, hrepr1⟩ := hAKCL
    have hAKL : ¬ Collinear ℝ ({A, K, L} : Set Plane) :=
      Submission.Obl.lam_sine.not_collinear_fst_snd hAKC ha1 hb1 hc1 hsum1 hrepr1
    apply sin_ne_zero_of_not_collinear
    exact Submission.Obl.lam_sine.not_collinear_swap23 hAKL
  · -- (4) `sin ∠LCK ≠ 0`
    have hACK0 : ¬ Collinear ℝ ({A, C, K} : Set Plane) :=
      Submission.Obl.lam_sine.not_collinear_fst_trd hABC haK hbK hcK hsumK hKrepr
    have hAKC : ¬ Collinear ℝ ({A, K, C} : Set Plane) :=
      Submission.Obl.lam_sine.not_collinear_swap23 hACK0
    have hAKCL : InsideTriangle A K C L :=
      Submission.Obl.lensM_position.insideTriangle_AKC hABC hM hN hK hL hKa hLa
    obtain ⟨a1, b1, c1, ha1, hb1, hc1, hsum1, hrepr1⟩ := hAKCL
    have hCKA : ¬ Collinear ℝ ({C, K, A} : Set Plane) :=
      Submission.Obl.lam_sine.not_collinear_swap12
        (Submission.Obl.lam_sine.not_collinear_swap23
          (Submission.Obl.lam_sine.not_collinear_swap12 hAKC))
    have hrepr1' : L = c1 • C + b1 • K + a1 • A := by rw [hrepr1]; module
    have hCKL : ¬ Collinear ℝ ({C, K, L} : Set Plane) :=
      Submission.Obl.lam_sine.not_collinear_fst_snd hCKA hc1 hb1 ha1 (by linarith) hrepr1'
    apply sin_ne_zero_of_not_collinear
    exact Submission.Obl.lam_sine.not_collinear_swap12
      (Submission.Obl.lam_sine.not_collinear_swap23 hCKL)
  · -- (5) `sin ∠AKL ≠ 0`
    have hACK0 : ¬ Collinear ℝ ({A, C, K} : Set Plane) :=
      Submission.Obl.lam_sine.not_collinear_fst_trd hABC haK hbK hcK hsumK hKrepr
    have hAKC : ¬ Collinear ℝ ({A, K, C} : Set Plane) :=
      Submission.Obl.lam_sine.not_collinear_swap23 hACK0
    have hAKCL : InsideTriangle A K C L :=
      Submission.Obl.lensM_position.insideTriangle_AKC hABC hM hN hK hL hKa hLa
    obtain ⟨a1, b1, c1, ha1, hb1, hc1, hsum1, hrepr1⟩ := hAKCL
    have hAKL : ¬ Collinear ℝ ({A, K, L} : Set Plane) :=
      Submission.Obl.lam_sine.not_collinear_fst_snd hAKC ha1 hb1 hc1 hsum1 hrepr1
    exact sin_ne_zero_of_not_collinear hAKL
  · -- (6) `sin ∠KBL ≠ 0`
    have hABL : ¬ Collinear ℝ ({A, B, L} : Set Plane) :=
      Submission.Obl.lam_sine.not_collinear_fst_snd hABC haL hbL hcL hsumL hLrepr
    have hBL : B ≠ L := ne₂₃_of_not_collinear hABL
    apply sin_ne_zero_of_not_collinear
    intro hcol
    have hcol' : Collinear ℝ ({B, L, K} : Set Plane) :=
      Submission.Obl.dagger_sines.collinear_cycle' hcol
    obtain ⟨r, hr⟩ :=
      (Submission.Obl.iso_angle_conv.collinear_iff_exists_smul_vadd (X := B) (Y := L) hBL).mp hcol'
    have hKB : K - B = r • (L - B) := by
      have h' : K -ᵥ B = r • (L -ᵥ B) := by rw [hr]; simp
      simpa only [vsub_eq_sub] using h'
    obtain ⟨s, t, hs, ht, hKa_eq⟩ := hKa
    have hkey : t • (A - B) = (r - s) • (L - B) := by
      calc t • (A - B) = (s • (L - B) + t • (A - B)) - s • (L - B) := by abel
        _ = r • (L - B) - s • (L - B) := by rw [← hKa_eq, hKB]
        _ = (r - s) • (L - B) := by rw [sub_smul]
    have hAexp : A - B = ((r - s) / t) • (L - B) := by
      calc A - B = t⁻¹ • (t • (A - B)) := by
              rw [smul_smul, inv_mul_cancel₀ (ne_of_gt ht), one_smul]
        _ = t⁻¹ • ((r - s) • (L - B)) := by rw [hkey]
        _ = ((r - s) / t) • (L - B) := by rw [smul_smul, div_eq_inv_mul]
    have hA'' : A = ((r - s) / t) • (L - B) + B := sub_eq_iff_eq_add.mp hAexp
    have hcol2 : Collinear ℝ ({B, L, A} : Set Plane) :=
      (Submission.Obl.iso_angle_conv.collinear_iff_exists_smul_vadd (X := B) (Y := L) hBL).mpr
        ⟨(r - s) / t, by simpa [vsub_eq_sub, vadd_eq_add] using hA''⟩
    exact hABL (Submission.Obl.dagger_sines.collinear_cycle'
      (Submission.Obl.dagger_sines.collinear_cycle' hcol2))
