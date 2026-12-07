import Mathlib
import ChallengeDeps
import Submission.Obl.sine_rule_K
import Submission.Obl.iso_side_order
set_option linter.unusedVariables false

/-!
# `Submission.tc_cot_relations`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.tc_cot_relations`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/tc_cot_relations/`
belong to this obligation.
-/

open EuclideanGeometry
open scoped EuclideanGeometry

namespace Submission.Obl.tc_cot_relations

/-- Algebraic core of the two cotangent relations.  If `b ≠ 0` and the angles
`x, a, u` satisfy the sine-rule relation `b * sin (x + a) = c * sin a` and the
metric relation `2 * b * sin (x + u) = c * sin u`, then in division-free form
`cot a = cot x + 2 * cot u`. -/
lemma cot_relation_of_sin_rules {b c x a u : ℝ} (hb : b ≠ 0)
    (hsin : b * Real.sin (x + a) = c * Real.sin a)
    (hmetric : 2 * b * Real.sin (x + u) = c * Real.sin u) :
    Real.cos a * Real.sin x * Real.sin u =
      Real.sin a * Real.cos x * Real.sin u + 2 * Real.sin a * Real.sin x * Real.cos u := by
  -- Eliminate `b` and `c` between the two relations.
  have key : Real.sin (x + a) * Real.sin u = 2 * Real.sin (x + u) * Real.sin a := by
    have h : b * (Real.sin (x + a) * Real.sin u) =
        b * (2 * Real.sin (x + u) * Real.sin a) := by
      calc b * (Real.sin (x + a) * Real.sin u)
          = (b * Real.sin (x + a)) * Real.sin u := by ring
        _ = (c * Real.sin a) * Real.sin u := by rw [hsin]
        _ = (c * Real.sin u) * Real.sin a := by ring
        _ = (2 * b * Real.sin (x + u)) * Real.sin a := by rw [← hmetric]
        _ = b * (2 * Real.sin (x + u) * Real.sin a) := by ring
    exact mul_left_cancel₀ hb h
  -- Expand the two sine additions and compare.
  rw [Real.sin_add, Real.sin_add] at key
  linear_combination key

end Submission.Obl.tc_cot_relations

theorem Submission.tc_cot_relations : ∀ (A B C K L O M N : Plane), ¬ Collinear ℝ ({A, B, C} : Set Plane) → M = midpoint ℝ A B → N = midpoint ℝ A C → InsideTriangle B M C K → InsideTriangle B N C L → InsideAngle L B A K → InsideAngle A C K L → EuclideanGeometry.angle K B A = EuclideanGeometry.angle A C L → IsCircumcentre A K L O → dist A B ≠ dist A C → 2 * dist C L * Real.sin (EuclideanGeometry.angle A B L) = dist A C * Real.sin (EuclideanGeometry.angle K B L) → 2 * dist B K * Real.sin (EuclideanGeometry.angle A C K) = dist A B * Real.sin (EuclideanGeometry.angle L C K) → (Real.cos (EuclideanGeometry.angle B A K) * Real.sin (EuclideanGeometry.angle K B A) * Real.sin (EuclideanGeometry.angle L C K) = Real.sin (EuclideanGeometry.angle B A K) * Real.cos (EuclideanGeometry.angle K B A) * Real.sin (EuclideanGeometry.angle L C K) + 2 * Real.sin (EuclideanGeometry.angle B A K) * Real.sin (EuclideanGeometry.angle K B A) * Real.cos (EuclideanGeometry.angle L C K)) ∧ (Real.cos (EuclideanGeometry.angle C A L) * Real.sin (EuclideanGeometry.angle A C L) * Real.sin (EuclideanGeometry.angle K B L) = Real.sin (EuclideanGeometry.angle C A L) * Real.cos (EuclideanGeometry.angle A C L) * Real.sin (EuclideanGeometry.angle K B L) + 2 * Real.sin (EuclideanGeometry.angle C A L) * Real.sin (EuclideanGeometry.angle A C L) * Real.cos (EuclideanGeometry.angle K B L)) := by
  intro A B C K L O M N hABC hM hN hK hL hKa hLa h1 hO hne hE2 hE3
  -- ## The vertices of `A B C` are pairwise different
  have hAB : A ≠ B := ne₁₂_of_not_collinear hABC
  have hAC : A ≠ C := ne₁₃_of_not_collinear hABC
  have hABC' : ¬ Collinear ℝ ({B, C, A} : Set Plane) := by
    have hset : ({B, C, A} : Set Plane) = {A, B, C} := by
      ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rwa [hset]
  -- ## `K` is inside the angle `∠ A B C`, hence `K ≠ B`
  have hKB_CBM : InsideAngle C B M K :=
    Submission.Obl.iso_side_order.insideTriangle_insideAngle_fst hK
  have hMB : M - B = (2 : ℝ)⁻¹ • (A - B) :=
    Submission.Obl.iso_side_order.midpoint_sub_left hM
  have hK_ABC : InsideAngle A B C K := by
    obtain ⟨s, t, hs, ht, hrep⟩ := hKB_CBM
    refine ⟨t * (2 : ℝ)⁻¹, s, by positivity, hs, ?_⟩
    rw [hrep, hMB]
    module
  have hKB : K ≠ B := by
    obtain ⟨s, t, hs, ht, hrep⟩ := hK_ABC
    intro h
    have h0 : s • (A - B) + t • (C - B) = 0 := by rw [← hrep, h]; simp
    have := (Submission.Obl.iso_side_order.coeffs_eq_zero_of_smul_add_smul_eq_zero hABC h0).1
    linarith
  have hBK : B ≠ K := hKB.symm
  -- ## `L` is inside the angle `∠ A B C` (whence `L ≠ B`) and in `∠ B C A` (whence `C ≠ L`)
  have hLB_CBN : InsideAngle C B N L :=
    Submission.Obl.iso_side_order.insideTriangle_insideAngle_fst hL
  have hLC_BCN : InsideAngle B C N L :=
    Submission.Obl.iso_side_order.insideTriangle_insideAngle_trd hL
  have hNB : N - B = (2 : ℝ)⁻¹ • (A - B) + (2 : ℝ)⁻¹ • (C - B) := by
    have h2 : (⅟2 : ℝ) = (2 : ℝ)⁻¹ := invOf_eq_inv 2
    rw [hN, midpoint_eq_smul_add, h2]
    module
  have hNC : N - C = (2 : ℝ)⁻¹ • (A - C) := by
    have h2 : (⅟2 : ℝ) = (2 : ℝ)⁻¹ := invOf_eq_inv 2
    rw [hN, midpoint_eq_smul_add, h2]
    module
  have hL_ABC : InsideAngle A B C L := by
    obtain ⟨s, t, hs, ht, hrep⟩ := hLB_CBN
    refine ⟨t * (2 : ℝ)⁻¹, s + t * (2 : ℝ)⁻¹, by positivity, by positivity, ?_⟩
    rw [hrep, hNB]
    module
  have hL_BCA : InsideAngle B C A L := by
    obtain ⟨s, t, hs, ht, hrep⟩ := hLC_BCN
    refine ⟨s, t * (2 : ℝ)⁻¹, hs, by positivity, ?_⟩
    rw [hrep, hNC]
    module
  have hLB : L ≠ B := by
    obtain ⟨s, t, hs, ht, hrep⟩ := hL_ABC
    intro h
    have h0 : s • (A - B) + t • (C - B) = 0 := by rw [← hrep, h]; simp
    have := (Submission.Obl.iso_side_order.coeffs_eq_zero_of_smul_add_smul_eq_zero hABC h0).1
    linarith
  have hCL : C ≠ L := by
    obtain ⟨s, t, hs, ht, hrep⟩ := hL_BCA
    intro h
    have h0 : s • (B - C) + t • (A - C) = 0 := by rw [← hrep, h]; simp
    have := (Submission.Obl.iso_side_order.coeffs_eq_zero_of_smul_add_smul_eq_zero hABC' h0).1
    linarith
  -- ## K-side: the sine rule in the triangle `A B K`
  have hsumABK :=
    EuclideanGeometry.angle_add_angle_add_angle_eq_pi (p₁ := A) (p₂ := B) (p₃ := K) hAB.symm
  have hBKA : ∠ B K A = Real.pi - (∠ K B A + ∠ B A K) := by
    rw [EuclideanGeometry.angle_comm A B K, EuclideanGeometry.angle_comm K A B] at hsumABK
    linarith
  have hsinBKA : Real.sin (∠ B K A) = Real.sin (∠ K B A + ∠ B A K) := by
    rw [hBKA, Real.sin_pi_sub]
  have hSRK : dist B K * Real.sin (∠ K B A + ∠ B A K) = dist A B * Real.sin (∠ B A K) := by
    have hs := EuclideanGeometry.sin_angle_mul_dist_eq_sin_angle_mul_dist K A B
    rw [EuclideanGeometry.angle_comm K A B] at hs
    rw [hsinBKA] at hs
    rw [mul_comm (Real.sin (∠ B A K)) (dist A B),
        mul_comm (Real.sin (∠ K B A + ∠ B A K)) (dist B K)] at hs
    exact hs.symm
  -- ## K-side: `∠ A C K = ∠ K B A + ∠ L C K`, so `E3` has the required shape
  have hACKadd : ∠ A C K = ∠ A C L + ∠ L C K :=
    Submission.Obl.sine_rule_K.angle_eq_add_of_inside hAC hLa
  have hsinACK : Real.sin (∠ A C K) = Real.sin (∠ K B A + ∠ L C K) := by
    rw [hACKadd, ← h1]
  have hE3' : 2 * dist B K * Real.sin (∠ K B A + ∠ L C K) = dist A B * Real.sin (∠ L C K) := by
    rw [← hsinACK]
    exact hE3
  have hKcot := Submission.Obl.tc_cot_relations.cot_relation_of_sin_rules
    (b := dist B K) (c := dist A B) (x := ∠ K B A) (a := ∠ B A K) (u := ∠ L C K)
    (dist_ne_zero.mpr hBK) hSRK hE3'
  -- ## L-side: the sine rule in the triangle `A C L`
  have hsumACL :=
    EuclideanGeometry.angle_add_angle_add_angle_eq_pi (p₁ := A) (p₂ := C) (p₃ := L) hAC.symm
  have hCLA : ∠ C L A = Real.pi - (∠ A C L + ∠ C A L) := by
    rw [EuclideanGeometry.angle_comm L A C] at hsumACL
    linarith
  have hsinCLA : Real.sin (∠ C L A) = Real.sin (∠ A C L + ∠ C A L) := by
    rw [hCLA, Real.sin_pi_sub]
  have hSRL : dist C L * Real.sin (∠ A C L + ∠ C A L) = dist A C * Real.sin (∠ C A L) := by
    have hs := EuclideanGeometry.sin_angle_mul_dist_eq_sin_angle_mul_dist L A C
    rw [EuclideanGeometry.angle_comm L A C] at hs
    rw [hsinCLA] at hs
    rw [mul_comm (Real.sin (∠ C A L)) (dist A C),
        mul_comm (Real.sin (∠ A C L + ∠ C A L)) (dist C L)] at hs
    exact hs.symm
  -- ## L-side: `∠ A B L = ∠ A C L + ∠ K B L`, so `E2` has the required shape
  have hABL : ∠ A B L = ∠ K B L + ∠ K B A := by
    have e3 : ∠ L B A = ∠ L B K + ∠ K B A :=
      Submission.Obl.sine_rule_K.angle_eq_add_of_inside hLB hKa
    rw [angle_comm A B L, ← angle_comm L B K]
    exact e3
  have hsinABL : Real.sin (∠ A B L) = Real.sin (∠ A C L + ∠ K B L) := by
    rw [hABL, ← h1, add_comm]
  have hE2' : 2 * dist C L * Real.sin (∠ A C L + ∠ K B L) = dist A C * Real.sin (∠ K B L) := by
    rw [← hsinABL]
    exact hE2
  have hLcot := Submission.Obl.tc_cot_relations.cot_relation_of_sin_rules
    (b := dist C L) (c := dist A C) (x := ∠ A C L) (a := ∠ C A L) (u := ∠ K B L)
    (dist_ne_zero.mpr hCL) hSRL hE2'
  exact ⟨hKcot, hLcot⟩
