import Mathlib
import ChallengeDeps
import Submission.Obl.iso_side_order
import Submission.Obl.sine_rule_K
set_option linter.unusedVariables false

/-!
# `Submission.tc_keq_leq`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.tc_keq_leq`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/tc_keq_leq/`
belong to this obligation.
-/

open EuclideanGeometry
open Real
open scoped EuclideanGeometry

namespace Submission.Obl.tc_keq_leq

/-- `InsideAngle` is symmetric in its two spanning rays. -/
lemma insideAngle_swap {X Y Z P : Plane} (h : InsideAngle X Y Z P) : InsideAngle Z Y X P := by
  obtain ⟨s, t, hs, ht, hrep⟩ := h
  exact ⟨t, s, ht, hs, by rw [hrep, add_comm]⟩

/-- If `K` lies inside the triangle `B M C` and `M` is the midpoint of `A B`, then the ray
`B K` lies inside the angle `A B C`. -/
lemma insideAngle_ABC_of_insideTriangle_BMC {A B C M K : Plane}
    (hM : M = midpoint ℝ A B) (h : InsideTriangle B M C K) : InsideAngle A B C K := by
  obtain ⟨s, t, hs, ht, hrep⟩ :=
    Submission.Obl.iso_side_order.insideTriangle_insideAngle_fst h
  have hMB : M - B = (2 : ℝ)⁻¹ • (A - B) :=
    Submission.Obl.iso_side_order.midpoint_sub_left hM
  refine ⟨t * (2 : ℝ)⁻¹, s, by positivity, hs, ?_⟩
  rw [hrep, hMB]
  module

/-- If `K` lies inside the triangle `B M C` and `M` is the midpoint of `A B`, then the ray
`C K` lies inside the angle `B C A`. -/
lemma insideAngle_BCA_of_insideTriangle_BMC {A B C M K : Plane}
    (hM : M = midpoint ℝ A B) (h : InsideTriangle B M C K) : InsideAngle B C A K := by
  obtain ⟨s, t, hs, ht, hrep⟩ :=
    Submission.Obl.iso_side_order.insideTriangle_insideAngle_trd h
  have hMC : M - C = (2 : ℝ)⁻¹ • (A - C) + (2 : ℝ)⁻¹ • (B - C) := by
    have h2 : (⅟2 : ℝ) = (2 : ℝ)⁻¹ := invOf_eq_inv 2
    rw [hM, midpoint_eq_smul_add, h2]
    module
  refine ⟨s + t * (2 : ℝ)⁻¹, t * (2 : ℝ)⁻¹, by positivity, by positivity, ?_⟩
  rw [hrep, hMC]
  module

/-- If `L` lies inside the triangle `B N C` and `N` is the midpoint of `A C`, then the ray
`B L` lies inside the angle `A B C`. -/
lemma insideAngle_ABC_of_insideTriangle_BNC {A B C N L : Plane}
    (hN : N = midpoint ℝ A C) (h : InsideTriangle B N C L) : InsideAngle A B C L := by
  obtain ⟨s, t, hs, ht, hrep⟩ :=
    Submission.Obl.iso_side_order.insideTriangle_insideAngle_fst h
  have hNB : N - B = (2 : ℝ)⁻¹ • (A - B) + (2 : ℝ)⁻¹ • (C - B) := by
    have h2 : (⅟2 : ℝ) = (2 : ℝ)⁻¹ := invOf_eq_inv 2
    rw [hN, midpoint_eq_smul_add, h2]
    module
  refine ⟨t * (2 : ℝ)⁻¹, s + t * (2 : ℝ)⁻¹, by positivity, by positivity, ?_⟩
  rw [hrep, hNB]
  module

/-- If `L` lies inside the triangle `B N C` and `N` is the midpoint of `A C`, then the ray
`C L` lies inside the angle `B C A`. -/
lemma insideAngle_BCA_of_insideTriangle_BNC {A B C N L : Plane}
    (hN : N = midpoint ℝ A C) (h : InsideTriangle B N C L) : InsideAngle B C A L := by
  obtain ⟨s, t, hs, ht, hrep⟩ :=
    Submission.Obl.iso_side_order.insideTriangle_insideAngle_trd h
  have hNC : N - C = (2 : ℝ)⁻¹ • (A - C) := by
    have h2 : (⅟2 : ℝ) = (2 : ℝ)⁻¹ := invOf_eq_inv 2
    rw [hN, midpoint_eq_smul_add, h2]
    module
  refine ⟨s, t * (2 : ℝ)⁻¹, hs, by positivity, ?_⟩
  rw [hrep, hNC]
  module

end Submission.Obl.tc_keq_leq

theorem Submission.tc_keq_leq : ∀ (A B C K L O M N : Plane), ¬ Collinear ℝ ({A, B, C} : Set Plane) → M = midpoint ℝ A B → N = midpoint ℝ A C → InsideTriangle B M C K → InsideTriangle B N C L → InsideAngle L B A K → InsideAngle A C K L → EuclideanGeometry.angle K B A = EuclideanGeometry.angle A C L → IsCircumcentre A K L O → dist A B ≠ dist A C → 2 * dist C L * Real.sin (EuclideanGeometry.angle A B L) = dist A C * Real.sin (EuclideanGeometry.angle K B L) → 2 * dist B K * Real.sin (EuclideanGeometry.angle A C K) = dist A B * Real.sin (EuclideanGeometry.angle L C K) → 2 * Real.sin (EuclideanGeometry.angle B A C) * Real.sin (EuclideanGeometry.angle A C B - EuclideanGeometry.angle K B A - EuclideanGeometry.angle L C K) * Real.sin (EuclideanGeometry.angle K B A + EuclideanGeometry.angle L C K) = Real.sin (EuclideanGeometry.angle A C B) * Real.sin (EuclideanGeometry.angle L C K) * Real.sin (EuclideanGeometry.angle B A C + 2 * EuclideanGeometry.angle K B A + EuclideanGeometry.angle L C K) ∧ 2 * Real.sin (EuclideanGeometry.angle B A C) * Real.sin (EuclideanGeometry.angle A B C - EuclideanGeometry.angle A C L - EuclideanGeometry.angle K B L) * Real.sin (EuclideanGeometry.angle A C L + EuclideanGeometry.angle K B L) = Real.sin (EuclideanGeometry.angle A B C) * Real.sin (EuclideanGeometry.angle K B L) * Real.sin (EuclideanGeometry.angle B A C + 2 * EuclideanGeometry.angle A C L + EuclideanGeometry.angle K B L) := by
  intro A B C K L O M N hABC hM hN hK hL hKa hLa h1 hO hne hE2 hE3
  -- the two halves use the same angle variable `∠KBA` on both sides
  rw [← h1]
  have hAB : A ≠ B := ne₁₂_of_not_collinear hABC
  have hAC : A ≠ C := ne₁₃_of_not_collinear hABC
  have hBC : B ≠ C := ne₂₃_of_not_collinear hABC
  -- ## The vertices `A, B, C` and the interior rays at `B` and at `C`
  have hK_ABC : InsideAngle A B C K :=
    Submission.Obl.tc_keq_leq.insideAngle_ABC_of_insideTriangle_BMC hM hK
  have hK_BCA : InsideAngle B C A K :=
    Submission.Obl.tc_keq_leq.insideAngle_BCA_of_insideTriangle_BMC hM hK
  have hL_ABC : InsideAngle A B C L :=
    Submission.Obl.tc_keq_leq.insideAngle_ABC_of_insideTriangle_BNC hN hL
  have hL_BCA : InsideAngle B C A L :=
    Submission.Obl.tc_keq_leq.insideAngle_BCA_of_insideTriangle_BNC hN hL
  -- ## The angle splittings
  have e1 : ∠ A B C = ∠ A B K + ∠ K B C :=
    Submission.Obl.sine_rule_K.angle_eq_add_of_inside hAB hK_ABC
  have e4 : ∠ B C A = ∠ B C K + ∠ K C A :=
    Submission.Obl.sine_rule_K.angle_eq_add_of_inside hBC hK_BCA
  have e6 : ∠ A C K = ∠ A C L + ∠ L C K :=
    Submission.Obl.sine_rule_K.angle_eq_add_of_inside hAC hLa
  have e2 : ∠ A B C = ∠ A B L + ∠ L B C :=
    Submission.Obl.sine_rule_K.angle_eq_add_of_inside hAB hL_ABC
  have e5 : ∠ B C A = ∠ B C L + ∠ L C A :=
    Submission.Obl.sine_rule_K.angle_eq_add_of_inside hBC hL_BCA
  have e3 : ∠ A B L = ∠ A B K + ∠ K B L :=
    Submission.Obl.sine_rule_K.angle_eq_add_of_inside hAB
      (Submission.Obl.tc_keq_leq.insideAngle_swap hKa)
  -- ## The sums of the angles of the triangles `A B C`, `B C K` and `B C L`
  have hsumABC : ∠ B A C + ∠ A C B + ∠ A B C = π := by
    have h := angle_add_angle_add_angle_eq_pi (p₁ := B) (p₂ := A) (p₃ := C) hAB
    rwa [angle_comm C B A] at h
  have hsumBCK : ∠ B C K + ∠ C K B + ∠ K B C = π :=
    angle_add_angle_add_angle_eq_pi (p₁ := B) (p₂ := C) (p₃ := K) hBC.symm
  have hsumBCL : ∠ B C L + ∠ C L B + ∠ L B C = π :=
    angle_add_angle_add_angle_eq_pi (p₁ := B) (p₂ := C) (p₃ := L) hBC.symm
  -- ## The angles of `B C K` and `B C L`
  have hACK : ∠ A C K = ∠ K B A + ∠ L C K := by
    rw [← h1] at e6
    exact e6
  have hKBC : ∠ K B C = ∠ A B C - ∠ K B A := by
    rw [angle_comm A B K] at e1
    linarith [e1]
  have hBCK : ∠ B C K = ∠ A C B - ∠ K B A - ∠ L C K := by
    rw [angle_comm B C A, angle_comm K C A, hACK] at e4
    linarith [e4]
  have hLBC : ∠ L B C = ∠ A B C - ∠ K B A - ∠ K B L := by
    rw [angle_comm A B K] at e3
    rw [e3] at e2
    linarith [e2]
  have hBCL : ∠ B C L = ∠ A C B - ∠ K B A := by
    rw [angle_comm B C A, angle_comm L C A, ← h1] at e5
    linarith [e5]
  have hBKC : ∠ B K C = ∠ B A C + 2 * ∠ K B A + ∠ L C K := by
    rw [angle_comm B K C]
    linarith [hsumBCK, hsumABC, hKBC, hBCK]
  have hBLC : ∠ B L C = ∠ B A C + 2 * ∠ K B A + ∠ K B L := by
    rw [angle_comm B L C]
    linarith [hsumBCL, hsumABC, hLBC, hBCL]
  -- ## The sine rules
  have hsinABC_K : Real.sin (∠ B A C) * dist A B = Real.sin (∠ A C B) * dist B C := by
    have h := law_sin (p₁ := C) (p₂ := A) (p₃ := B)
    rw [angle_comm C A B, angle_comm B C A] at h
    exact h
  have hsinBCK : Real.sin (∠ B A C + 2 * ∠ K B A + ∠ L C K) * dist B K
      = Real.sin (∠ A C B - ∠ K B A - ∠ L C K) * dist B C := by
    have h := law_sin (p₁ := C) (p₂ := K) (p₃ := B)
    rw [angle_comm C K B, hBKC, hBCK, dist_comm K B] at h
    exact h
  have hsinABC_L : Real.sin (∠ B A C) * dist A C = Real.sin (∠ A B C) * dist B C := by
    have h := law_sin (p₁ := B) (p₂ := A) (p₃ := C)
    rw [angle_comm C B A, dist_comm C B] at h
    exact h
  have hsinBCL : Real.sin (∠ B A C + 2 * ∠ K B A + ∠ K B L) * dist C L
      = Real.sin (∠ A B C - ∠ K B A - ∠ K B L) * dist B C := by
    have h := law_sin (p₁ := B) (p₂ := L) (p₃ := C)
    rw [hBLC, angle_comm C B L, hLBC, dist_comm L C, dist_comm C B] at h
    exact h
  -- ## The two equations
  constructor
  · -- the `K`-equation, from `E3` and the sine rules in `A B C` and `B C K`
    have hE3' : 2 * dist B K * Real.sin (∠ K B A + ∠ L C K) = dist A B * Real.sin (∠ L C K) := by
      rw [← hACK]
      exact hE3
    have hkey : dist B C * (2 * Real.sin (∠ B A C) *
          Real.sin (∠ A C B - ∠ K B A - ∠ L C K) * Real.sin (∠ K B A + ∠ L C K))
        = dist B C * (Real.sin (∠ A C B) * Real.sin (∠ L C K) *
          Real.sin (∠ B A C + 2 * ∠ K B A + ∠ L C K)) := by
      linear_combination
        (Real.sin (∠ B A C) * Real.sin (∠ B A C + 2 * ∠ K B A + ∠ L C K)) * hE3'
        - (2 * Real.sin (∠ B A C) * Real.sin (∠ K B A + ∠ L C K)) * hsinBCK
        + (Real.sin (∠ L C K) * Real.sin (∠ B A C + 2 * ∠ K B A + ∠ L C K)) * hsinABC_K
    exact mul_left_cancel₀ (dist_pos.mpr hBC).ne' hkey
  · -- the `L`-equation, from `E2` and the sine rules in `A B C` and `B C L`
    have hE2' : 2 * dist C L * Real.sin (∠ K B A + ∠ K B L) = dist A C * Real.sin (∠ K B L) := by
      rw [angle_comm A B K] at e3
      rw [e3] at hE2
      exact hE2
    have hkey : dist B C * (2 * Real.sin (∠ B A C) *
          Real.sin (∠ A B C - ∠ K B A - ∠ K B L) * Real.sin (∠ K B A + ∠ K B L))
        = dist B C * (Real.sin (∠ A B C) * Real.sin (∠ K B L) *
          Real.sin (∠ B A C + 2 * ∠ K B A + ∠ K B L)) := by
      linear_combination
        (Real.sin (∠ B A C) * Real.sin (∠ B A C + 2 * ∠ K B A + ∠ K B L)) * hE2'
        - (2 * Real.sin (∠ B A C) * Real.sin (∠ K B A + ∠ K B L)) * hsinBCL
        + (Real.sin (∠ K B L) * Real.sin (∠ B A C + 2 * ∠ K B A + ∠ K B L)) * hsinABC_L
    exact mul_left_cancel₀ (dist_pos.mpr hBC).ne' hkey
