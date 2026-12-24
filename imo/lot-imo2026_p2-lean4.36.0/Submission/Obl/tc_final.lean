import Mathlib
import ChallengeDeps
import Submission.Obl.sine_rule_K
import Submission.Obl.sine_rule_L
import Submission.Obl.iso_side_order
import Submission.Obl.iso_angle_conv
import Submission.Obl.iso_dist_eq
set_option linter.unusedVariables false

/-!
# `Submission.tc_final`

From the reduced identity (†) and the sine-rule data, derive the target identity

`AB²·sin(∠ALK−∠LCK)·sin(∠KBA+∠KBL)·sin∠AKL
   = AC²·sin(∠AKL−∠KBL)·sin(∠KBA+∠LCK)·sin∠ALK`.

The proof rewrites (†) with the sine rules in `ABC`, `ABK`, `ACL`, `AKL` and the
two metric hypotheses `E2`, `E3`, and then does the algebraic elimination.
-/

open EuclideanGeometry
open scoped EuclideanGeometry

namespace Submission.Obl.tc_final

/-- Swap the first two entries of a non-collinear triple. -/
lemma nc_swap12 {P Q R : Plane} (h : ¬ Collinear ℝ ({P, Q, R} : Set Plane)) :
    ¬ Collinear ℝ ({Q, P, R} : Set Plane) := by
  have hset : ({Q, P, R} : Set Plane) = {P, Q, R} := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  rwa [hset]

/-- Eliminate the sines of `∠ABC`, `∠ACB` between the law of sines in `ABC`
and the reduced identity (†). -/
lemma dagger_to_key {sβ sγ p q Slu sz Cχz su b c : ℝ}
    (hsβ : sβ ≠ 0)
    (hG1 : b * sγ = c * sβ)
    (hDag : sγ * p * Slu * sz = sβ * q * Cχz * su) :
    c * p * Slu * sz = b * q * Cχz * su := by
  have h1 : c * sβ * p * Slu * sz = b * sβ * q * Cχz * su := by
    calc c * sβ * p * Slu * sz = b * sγ * p * Slu * sz := by rw [← hG1]
      _ = b * (sγ * p * Slu * sz) := by ring
      _ = b * (sβ * q * Cχz * su) := by rw [hDag]
      _ = b * sβ * q * Cχz * su := by ring
  have h2 : sβ * (c * p * Slu * sz) = sβ * (b * q * Cχz * su) := by
    linear_combination h1
  exact mul_left_cancel₀ hsβ h2

/-- The algebraic core: from the four sine-rule relations, the two metric
relations and the reduced identity in eliminated form, deduce the target. -/
lemma final_algebra {b c p q P Q Llam Cχ sz su Slu Cχz Sz Su BK CL : ℝ}
    (hb : b ≠ 0) (hc : c ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0)
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hLlam : Llam ≠ 0)
    (hBK : BK * P = c * p) (hCL : CL * Q = b * q)
    (hE2 : 2 * CL * Sz = b * sz) (hE3 : 2 * BK * Su = c * su)
    (hchi : Cχ * c * Q = Llam * b * P)
    (hkey : c * p * Slu * sz = b * q * Cχz * su) :
    c ^ 2 * Slu * Sz * Cχ = b ^ 2 * Cχz * Su * Llam := by
  have hCL0 : CL ≠ 0 := by
    rintro rfl
    exact (mul_ne_zero hb hq) (by simpa using hCL.symm)
  have hBK0 : BK ≠ 0 := by
    rintro rfl
    exact (mul_ne_zero hc hp) (by simpa using hBK.symm)
  have h2CL : (2 * CL) ≠ 0 := mul_ne_zero two_ne_zero hCL0
  have h2BK : (2 * BK) ≠ 0 := mul_ne_zero two_ne_zero hBK0
  have hSzdiv : Sz = b * sz / (2 * CL) := by
    rw [eq_div_iff h2CL]; linear_combination hE2
  have hSudiv : Su = c * su / (2 * BK) := by
    rw [eq_div_iff h2BK]; linear_combination hE3
  have hBKdiv : BK = c * p / P := by
    rw [eq_div_iff hP]; linear_combination hBK
  have hCLdiv : CL = b * q / Q := by
    rw [eq_div_iff hQ]; linear_combination hCL
  have hChidiv : Cχ = Llam * (b * P) / (c * Q) := by
    rw [eq_div_iff (mul_ne_zero hc hQ)]; linear_combination hchi
  rw [hSzdiv, hSudiv, hBKdiv, hCLdiv, hChidiv]
  field_simp [hb, hc, hp, hq, hP, hQ, hLlam]
  linear_combination hkey

end Submission.Obl.tc_final

theorem Submission.tc_final : ∀ (A B C K L O M N : Plane), ¬ Collinear ℝ ({A, B, C} : Set Plane) → M = midpoint ℝ A B → N = midpoint ℝ A C → InsideTriangle B M C K → InsideTriangle B N C L → InsideAngle L B A K → InsideAngle A C K L → EuclideanGeometry.angle K B A = EuclideanGeometry.angle A C L → IsCircumcentre A K L O → dist A B ≠ dist A C → 2 * dist C L * Real.sin (EuclideanGeometry.angle A B L) = dist A C * Real.sin (EuclideanGeometry.angle K B L) → 2 * dist B K * Real.sin (EuclideanGeometry.angle A C K) = dist A B * Real.sin (EuclideanGeometry.angle L C K) → Real.sin (EuclideanGeometry.angle A C B) * Real.sin (EuclideanGeometry.angle B A K) * Real.sin (EuclideanGeometry.angle A L K - EuclideanGeometry.angle L C K) * Real.sin (EuclideanGeometry.angle K B L) = Real.sin (EuclideanGeometry.angle A B C) * Real.sin (EuclideanGeometry.angle C A L) * Real.sin (EuclideanGeometry.angle A K L - EuclideanGeometry.angle K B L) * Real.sin (EuclideanGeometry.angle L C K) → dist A B ^ 2 * Real.sin (EuclideanGeometry.angle A L K - EuclideanGeometry.angle L C K) * Real.sin (EuclideanGeometry.angle K B A + EuclideanGeometry.angle K B L) * Real.sin (EuclideanGeometry.angle A K L) = dist A C ^ 2 * Real.sin (EuclideanGeometry.angle A K L - EuclideanGeometry.angle K B L) * Real.sin (EuclideanGeometry.angle K B A + EuclideanGeometry.angle L C K) * Real.sin (EuclideanGeometry.angle A L K) := by
  intro A B C K L O M N hABC hM hN hK hL hKa hLa h1 hO hne hE2 hE3 hDag
  -- ## Nondegeneracy and affine representations of `K` and `L`
  obtain ⟨hAB, hAC, hBC⟩ := Submission.Obl.iso_angle_conv.ne_of_not_collinear_abc hABC
  obtain ⟨aK, bK, cK, haK, hbK, hcK, hsumK, hKrepr⟩ :=
    Submission.Obl.iso_angle_conv.insideTriangle_of_inside_midpoint hM hK
  obtain ⟨aL, bL, cL, haL, hbL, hcL, hsumL, hLrepr⟩ :=
    Submission.Obl.iso_angle_conv.insideTriangle_of_inside_midpoint_right hN hL
  have ncolABK : ¬ Collinear ℝ ({A, B, K} : Set Plane) :=
    Submission.Obl.iso_angle_conv.not_collinear_of_affine_comb hABC hsumK (ne_of_gt hcK) hKrepr
  have ncolACB : ¬ Collinear ℝ ({A, C, B} : Set Plane) :=
    Submission.Obl.iso_angle_conv.not_collinear_swap hABC
  have hKrepr' : K = aK • A + cK • C + bK • B := by rw [hKrepr]; module
  have hsumK' : aK + cK + bK = 1 := by linarith
  have ncolACK : ¬ Collinear ℝ ({A, C, K} : Set Plane) :=
    Submission.Obl.iso_angle_conv.not_collinear_of_affine_comb ncolACB hsumK' (ne_of_gt hbK) hKrepr'
  have hLrepr' : L = aL • A + cL • C + bL • B := by rw [hLrepr]; module
  have hsumL' : aL + cL + bL = 1 := by linarith
  have ncolACL : ¬ Collinear ℝ ({A, C, L} : Set Plane) :=
    Submission.Obl.iso_angle_conv.not_collinear_of_affine_comb ncolACB hsumL' (ne_of_gt hbL) hLrepr'
  have hAK : A ≠ K := ne₁₃_of_not_collinear ncolABK
  have hBK : B ≠ K := ne₂₃_of_not_collinear ncolABK
  have hAL : A ≠ L := ne₁₃_of_not_collinear ncolACL
  have hCL : C ≠ L := ne₂₃_of_not_collinear ncolACL
  -- ## The triangle `A B K`: angle sum and the two sine rules
  have hsumABK :=
    EuclideanGeometry.angle_add_angle_add_angle_eq_pi (p₁ := A) (p₂ := B) (p₃ := K) hAB.symm
  have hBKA : ∠ B K A = Real.pi - (∠ K B A + ∠ B A K) := by
    rw [EuclideanGeometry.angle_comm A B K, EuclideanGeometry.angle_comm K A B] at hsumABK
    linarith
  have hsinBKA : Real.sin (∠ B K A) = Real.sin (∠ K B A + ∠ B A K) := by
    rw [hBKA, Real.sin_pi_sub]
  have hSRK_BK : dist B K * Real.sin (∠ K B A + ∠ B A K) = dist A B * Real.sin (∠ B A K) := by
    have hs := EuclideanGeometry.sin_angle_mul_dist_eq_sin_angle_mul_dist K A B
    rw [EuclideanGeometry.angle_comm K A B] at hs
    rw [hsinBKA] at hs
    rw [mul_comm (Real.sin (∠ B A K)) (dist A B),
        mul_comm (Real.sin (∠ K B A + ∠ B A K)) (dist B K)] at hs
    exact hs.symm
  have hSRK_AK : dist A K * Real.sin (∠ K B A + ∠ B A K) = dist A B * Real.sin (∠ K B A) := by
    have hs := EuclideanGeometry.sin_angle_mul_dist_eq_sin_angle_mul_dist B K A
    rw [hsinBKA, EuclideanGeometry.angle_comm A B K, dist_comm K A] at hs
    rw [mul_comm (Real.sin (∠ K B A)) (dist A B),
        mul_comm (Real.sin (∠ K B A + ∠ B A K)) (dist A K)] at hs
    exact hs
  -- ## The triangle `A C L`: angle sum and the two sine rules
  have hsumACL :=
    EuclideanGeometry.angle_add_angle_add_angle_eq_pi (p₁ := A) (p₂ := C) (p₃ := L) hAC.symm
  have hCLA : ∠ C L A = Real.pi - (∠ A C L + ∠ C A L) := by
    rw [EuclideanGeometry.angle_comm L A C] at hsumACL
    linarith
  have hsinCLA : Real.sin (∠ C L A) = Real.sin (∠ A C L + ∠ C A L) := by
    rw [hCLA, Real.sin_pi_sub]
  have hSRL_CL : dist C L * Real.sin (∠ A C L + ∠ C A L) = dist A C * Real.sin (∠ C A L) := by
    have hs := EuclideanGeometry.sin_angle_mul_dist_eq_sin_angle_mul_dist L A C
    rw [EuclideanGeometry.angle_comm L A C] at hs
    rw [hsinCLA] at hs
    rw [mul_comm (Real.sin (∠ C A L)) (dist A C),
        mul_comm (Real.sin (∠ A C L + ∠ C A L)) (dist C L)] at hs
    exact hs.symm
  have hSRL_AL : dist A L * Real.sin (∠ A C L + ∠ C A L) = dist A C * Real.sin (∠ A C L) := by
    have hs := EuclideanGeometry.sin_angle_mul_dist_eq_sin_angle_mul_dist C L A
    rw [hsinCLA, dist_comm L A] at hs
    rw [mul_comm (Real.sin (∠ A C L)) (dist A C),
        mul_comm (Real.sin (∠ A C L + ∠ C A L)) (dist A L)] at hs
    exact hs
  -- replace `∠ACL` by `∠KBA` using `h1`
  have hSRL_CL' : dist C L * Real.sin (∠ K B A + ∠ C A L) = dist A C * Real.sin (∠ C A L) := by
    rw [h1]; exact hSRL_CL
  have hSRL_AL' : dist A L * Real.sin (∠ K B A + ∠ C A L) = dist A C * Real.sin (∠ K B A) := by
    rw [h1]; exact hSRL_AL
  -- ## The triangle `A K L`: the sine rule
  have hSAKL : Real.sin (∠ A L K) * dist A L = Real.sin (∠ A K L) * dist A K := by
    have hs := EuclideanGeometry.sin_angle_mul_dist_eq_sin_angle_mul_dist K L A
    rwa [EuclideanGeometry.angle_comm K L A, dist_comm L A] at hs
  -- ## The triangle `A B C`: the sine rule
  have hG1 : dist A C * Real.sin (∠ A C B) = dist A B * Real.sin (∠ A B C) := by
    have hs := EuclideanGeometry.sin_angle_mul_dist_eq_sin_angle_mul_dist B C A
    rw [EuclideanGeometry.angle_comm B C A, dist_comm C A] at hs
    rw [mul_comm (Real.sin (∠ A C B)) (dist A C),
        mul_comm (Real.sin (∠ A B C)) (dist A B)] at hs
    exact hs
  -- ## The angle additions coming from the inside-angle hypotheses
  have hABL : ∠ A B L = ∠ K B A + ∠ K B L := by
    have e := Submission.Obl.sine_rule_L.angle_eq_add_of_insideAngle
      (X := L) (Y := B) (Z := A) (P := K) hAB hKa
    rw [EuclideanGeometry.angle_comm A B L, e, EuclideanGeometry.angle_comm L B K, add_comm]
  have hACK : ∠ A C K = ∠ A C L + ∠ L C K :=
    Submission.Obl.sine_rule_K.angle_eq_add_of_inside (X := A) (Y := C) (Z := K) (P := L) hAC hLa
  -- ## The metric hypotheses in sine-of-sum form
  have hE2' : 2 * dist C L * Real.sin (∠ K B A + ∠ K B L) = dist A C * Real.sin (∠ K B L) := by
    rw [← hABL]
    exact hE2
  have hsinACK : Real.sin (∠ K B A + ∠ L C K) = Real.sin (∠ A C K) := by
    rw [hACK, h1]
  have hE3' : 2 * dist B K * Real.sin (∠ K B A + ∠ L C K) = dist A B * Real.sin (∠ L C K) := by
    rw [hsinACK]
    exact hE3
  -- ## Positivity of the sines that we divide by
  have ncolBAK : ¬ Collinear ℝ ({B, A, K} : Set Plane) :=
    Submission.Obl.tc_final.nc_swap12 ncolABK
  have ncolBKA : ¬ Collinear ℝ ({B, K, A} : Set Plane) :=
    Submission.Obl.iso_dist_eq.triperm ncolABK
  have ncolCAL : ¬ Collinear ℝ ({C, A, L} : Set Plane) :=
    Submission.Obl.tc_final.nc_swap12 ncolACL
  have ncolCLA : ¬ Collinear ℝ ({C, L, A} : Set Plane) :=
    Submission.Obl.iso_dist_eq.triperm ncolACL
  have hppos : 0 < Real.sin (∠ B A K) := sin_pos_of_not_collinear ncolBAK
  have hqpos : 0 < Real.sin (∠ C A L) := sin_pos_of_not_collinear ncolCAL
  have hPpos : 0 < Real.sin (∠ K B A + ∠ B A K) := by
    rw [← hsinBKA]
    exact sin_pos_of_not_collinear ncolBKA
  have hQpos : 0 < Real.sin (∠ K B A + ∠ C A L) := by
    have hsin : Real.sin (∠ C L A) = Real.sin (∠ K B A + ∠ C A L) := by
      rw [hsinCLA, h1]
    rw [← hsin]
    exact sin_pos_of_not_collinear ncolCLA
  -- ## The crossed relation between `AK`, `AL` and the sines
  have hcross : dist A C * dist A K * Real.sin (∠ K B A + ∠ B A K)
      = dist A B * dist A L * Real.sin (∠ K B A + ∠ C A L) := by
    have h1' : dist A C * (dist A K * Real.sin (∠ K B A + ∠ B A K))
        = dist A C * (dist A B * Real.sin (∠ K B A)) := by rw [hSRK_AK]
    have h2' : dist A B * (dist A L * Real.sin (∠ K B A + ∠ C A L))
        = dist A B * (dist A C * Real.sin (∠ K B A)) := by rw [hSRL_AL']
    linear_combination h1' - h2'
  -- ## `sin ∠AKL · c · Q = sin ∠ALK · b · P`
  have hchi : Real.sin (∠ A K L) * dist A B * Real.sin (∠ K B A + ∠ C A L)
      = Real.sin (∠ A L K) * dist A C * Real.sin (∠ K B A + ∠ B A K) := by
    have hAL0 : dist A L ≠ 0 := dist_ne_zero.mpr hAL
    have hmul : (Real.sin (∠ A L K) * dist A C * Real.sin (∠ K B A + ∠ B A K)) * dist A L
        = (Real.sin (∠ A K L) * dist A B * Real.sin (∠ K B A + ∠ C A L)) * dist A L := by
      calc (Real.sin (∠ A L K) * dist A C * Real.sin (∠ K B A + ∠ B A K)) * dist A L
          = (Real.sin (∠ A L K) * dist A L) * (dist A C * Real.sin (∠ K B A + ∠ B A K)) := by ring
        _ = (Real.sin (∠ A K L) * dist A K) * (dist A C * Real.sin (∠ K B A + ∠ B A K)) := by
              rw [hSAKL]
        _ = Real.sin (∠ A K L) * (dist A C * dist A K * Real.sin (∠ K B A + ∠ B A K)) := by ring
        _ = Real.sin (∠ A K L) * (dist A B * dist A L * Real.sin (∠ K B A + ∠ C A L)) := by
              rw [hcross]
        _ = (Real.sin (∠ A K L) * dist A B * Real.sin (∠ K B A + ∠ C A L)) * dist A L := by ring
    exact (mul_right_cancel₀ hAL0 hmul).symm
  -- ## Eliminate `∠ABC`, `∠ACB` from the reduced identity
  have hsβ : Real.sin (∠ A B C) ≠ 0 :=
    ne_of_gt (sin_pos_of_not_collinear hABC)
  have hkey : dist A B * Real.sin (∠ B A K) * Real.sin (∠ A L K - ∠ L C K)
        * Real.sin (∠ K B L)
      = dist A C * Real.sin (∠ C A L) * Real.sin (∠ A K L - ∠ K B L)
        * Real.sin (∠ L C K) :=
    Submission.Obl.tc_final.dagger_to_key (sβ := Real.sin (∠ A B C))
      (sγ := Real.sin (∠ A C B)) (p := Real.sin (∠ B A K)) (q := Real.sin (∠ C A L))
      (Slu := Real.sin (∠ A L K - ∠ L C K)) (sz := Real.sin (∠ K B L))
      (Cχz := Real.sin (∠ A K L - ∠ K B L)) (su := Real.sin (∠ L C K))
      (b := dist A C) (c := dist A B) hsβ hG1 hDag
  -- ## The goal
  have hb0 : dist A C ≠ 0 := dist_ne_zero.mpr hAC
  have hc0 : dist A B ≠ 0 := dist_ne_zero.mpr hAB
  by_cases hLlam : Real.sin (∠ A L K) = 0
  · -- degenerate case: both sides vanish
    have hCchi0 : Real.sin (∠ A K L) = 0 := by
      have hprod : Real.sin (∠ A K L) * (dist A B * Real.sin (∠ K B A + ∠ C A L)) = 0 := by
        have h := hchi
        rw [hLlam] at h
        simpa [mul_assoc] using h
      rcases mul_eq_zero.mp hprod with h | h
      · exact h
      · exact absurd h (mul_ne_zero hc0 (ne_of_gt hQpos))
    rw [hCchi0, hLlam]
    ring
  · -- nondegenerate case: the algebraic elimination
    exact Submission.Obl.tc_final.final_algebra
      (b := dist A C) (c := dist A B) (p := Real.sin (∠ B A K)) (q := Real.sin (∠ C A L))
      (P := Real.sin (∠ K B A + ∠ B A K)) (Q := Real.sin (∠ K B A + ∠ C A L))
      (Llam := Real.sin (∠ A L K)) (Cχ := Real.sin (∠ A K L))
      (sz := Real.sin (∠ K B L)) (su := Real.sin (∠ L C K))
      (Slu := Real.sin (∠ A L K - ∠ L C K)) (Cχz := Real.sin (∠ A K L - ∠ K B L))
      (Sz := Real.sin (∠ K B A + ∠ K B L)) (Su := Real.sin (∠ K B A + ∠ L C K))
      (BK := dist B K) (CL := dist C L)
      hb0 hc0 (ne_of_gt hppos) (ne_of_gt hqpos) (ne_of_gt hPpos) (ne_of_gt hQpos) hLlam
      hSRK_BK hSRL_CL' hE2' hE3' hchi hkey
