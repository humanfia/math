import Mathlib
import ChallengeDeps
import Submission.Obl.iso_angle_conv
import Submission.Obl.iso_side_order
import Submission.Obl.sine_rule_K
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

/-!
# `Submission.lensM_position` (offered by session x0050, taken from obligation o010 `pow_M`)

`L` lies strictly inside the triangle `A K C`, from the four inside hypotheses alone.
Proved on branch `x0050` as `Submission.Obl.pow_M.insideTriangle_AKC`.
-/

open EuclideanGeometry
open scoped EuclideanGeometry

namespace Submission.Obl.lensM_position

lemma insideTriangle_AKC {A B C K L M N : Plane}
    (hABC : ¬ Collinear ℝ ({A, B, C} : Set Plane))
    (hM : M = midpoint ℝ A B) (hN : N = midpoint ℝ A C)
    (hK : InsideTriangle B M C K) (hL : InsideTriangle B N C L)
    (hKa : InsideAngle L B A K) (hLa : InsideAngle A C K L) :
    InsideTriangle A K C L := by
  obtain ⟨aK, bK, cK, haK, hbK, hcK, hsumK, hKrepr⟩ :=
    Submission.Obl.iso_angle_conv.insideTriangle_of_inside_midpoint hM hK
  obtain ⟨aL, bL, cL, haL, hbL, hcL, hsumL, hLrepr⟩ :=
    Submission.Obl.iso_angle_conv.insideTriangle_of_inside_midpoint_right hN hL
  -- `L - C` and `K - C` in the basis `(A - C, B - C)`
  have hLmC : L - C = aL • (A - C) + bL • (B - C) := by
    have hc : cL = 1 - aL - bL := by linarith
    calc L - C = (aL • A + bL • B + cL • C) - C := by rw [hLrepr]
      _ = aL • (A - C) + bL • (B - C) := by rw [hc]; module
  have hKmC : K - C = aK • (A - C) + bK • (B - C) := by
    have hc : cK = 1 - aK - bK := by linarith
    calc K - C = (aK • A + bK • B + cK • C) - C := by rw [hKrepr]
      _ = aK • (A - C) + bK • (B - C) := by rw [hc]; module
  -- from `L` inside the angle `A C K`: the coefficients `s, t`
  obtain ⟨s, t, hs, ht, hLrel⟩ := hLa
  have hzero : aL • (A - C) + bL • (B - C) -
      (s • (A - C) + t • (aK • (A - C) + bK • (B - C))) = 0 := by
    rw [← hLmC, ← hKmC, ← hLrel]
    abel
  have hdiff : (aL - s - t * aK) • (A - C) + (bL - t * bK) • (B - C) = 0 := by
    rw [← hzero]
    module
  have hind := Submission.Obl.iso_side_order.coeffs_eq_zero_of_smul_add_smul_eq_zero
    (Submission.Obl.iso_angle_conv.not_collinear_swap hABC) hdiff
  have hbt : bL = t * bK := by linarith [hind.2]
  have hat : aL = s + t * aK := by linarith [hind.1]
  -- the first ratio inequality
  have h1 : aL * bK > bL * aK := by
    calc aL * bK = (s + t * aK) * bK := by rw [hat]
      _ = s * bK + t * aK * bK := by ring
      _ > 0 + t * aK * bK := by nlinarith [mul_pos hs hbK]
      _ = bL * aK := by rw [hbt]; ring
  -- `K - B` and `L - B` in the basis `(A - B, C - B)`
  have hKmB : K - B = aK • (A - B) + cK • (C - B) := by
    have hb : bK = 1 - aK - cK := by linarith
    calc K - B = (aK • A + bK • B + cK • C) - B := by rw [hKrepr]
      _ = aK • (A - B) + cK • (C - B) := by rw [hb]; module
  have hLmB : L - B = aL • (A - B) + cL • (C - B) := by
    have hb : bL = 1 - aL - cL := by linarith
    calc L - B = (aL • A + bL • B + cL • C) - B := by rw [hLrepr]
      _ = aL • (A - B) + cL • (C - B) := by rw [hb]; module
  -- from `K` inside the angle `L B A`: the coefficients `s', t'`
  obtain ⟨s', t', hs', ht', hKrel⟩ := hKa
  have hzero' : aK • (A - B) + cK • (C - B) -
      (s' • (aL • (A - B) + cL • (C - B)) + t' • (A - B)) = 0 := by
    rw [← hKmB, ← hLmB, ← hKrel]
    abel
  have hdiff' : (aK - s' * aL - t') • (A - B) + (cK - s' * cL) • (C - B) = 0 := by
    rw [← hzero']
    module
  have hind' := Submission.Obl.iso_side_order.coeffs_eq_zero_of_smul_add_smul_eq_zero
    hABC hdiff'
  have hceq : cK = s' * cL := by linarith [hind'.2]
  have haeq : aK = s' * aL + t' := by linarith [hind'.1]
  -- the second ratio inequality
  have h2 : aK * cL > cK * aL := by
    calc aK * cL = (s' * aL + t') * cL := by rw [haeq]
      _ = s' * aL * cL + t' * cL := by ring
      _ > s' * aL * cL + 0 := by nlinarith [mul_pos ht' hcL]
      _ = cK * aL := by rw [hceq]; ring
  -- the product chain
  have hm1 : aL * bK * cL > bL * aK * cL := by nlinarith [h1, hcL]
  have hm2 : aK * cL * bL > cK * aL * bL := by nlinarith [h2, hbL]
  have hkey : aL * bK * cL > aL * bL * cK := by nlinarith [hm1, hm2]
  have hgoal : bK * cL > bL * cK := by
    by_contra hle
    push Not at hle
    have hpos : 0 < aL * (bK * cL - bL * cK) := by nlinarith [hkey]
    have hnonpos : aL * (bK * cL - bL * cK) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt haL) (by linarith)
    linarith
  -- `s + t < 1`
  have hst : s + t < 1 := by
    have hkey2 : (s + t) * bK = bK - (bK * cL - bL * cK) := by
      have hsa : s = aL - t * aK := by linarith [hat]
      have hbb : bL = t * bK := hbt
      have haa : aL = 1 - bL - cL := by linarith
      have hkk : aK = 1 - bK - cK := by linarith
      calc (s + t) * bK = (aL - t * aK + t) * bK := by rw [hsa]
        _ = aL * bK - (t * bK) * aK + t * bK := by ring
        _ = aL * bK - bL * aK + bL := by rw [hbb]
        _ = (1 - bL - cL) * bK - bL * (1 - bK - cK) + bL := by rw [haa, hkk]
        _ = bK - (bK * cL - bL * cK) := by ring
    have hkey3 : (s + t) * bK < 1 * bK := by
      rw [hkey2]
      nlinarith [hgoal]
    by_contra hle
    push Not at hle
    have hmono : 1 * bK ≤ (s + t) * bK := mul_le_mul_of_nonneg_right hle (le_of_lt hbK)
    linarith
  refine ⟨s, t, 1 - s - t, hs, ht, by linarith, by ring, ?_⟩
  have h := congrArg (fun P => P + C) hLrel
  simp only [sub_add_cancel] at h
  rw [h]
  simp only [smul_sub, sub_smul]
  module

end Submission.Obl.lensM_position

theorem Submission.lensM_position : ∀ (A B C K L M N : Plane), ¬ Collinear ℝ ({A, B, C} : Set Plane) → M = midpoint ℝ A B → N = midpoint ℝ A C → InsideTriangle B M C K → InsideTriangle B N C L → InsideAngle L B A K → InsideAngle A C K L → InsideTriangle A K C L := by
  intro A B C K L M N hABC hM hN hK hL hKa hLa
  exact Submission.Obl.lensM_position.insideTriangle_AKC hABC hM hN hK hL hKa hLa
