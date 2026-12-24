import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false
set_option maxHeartbeats 100000

/-!
# `Submission.powN_circle_criterion`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.powN_circle_criterion`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/powN_circle_criterion/`
belong to this obligation.
-/

open scoped RealInnerProductSpace Module.Oriented.Arbitrary
open Module

namespace Submission.Obl.powN_circle_criterion

noncomputable section

local instance factFinrankPlane : Fact (finrank ℝ Plane = 2) := ⟨by simp [Plane]⟩

variable {o : Orientation ℝ Plane (Fin 2)}

/-! ## Bilinearity of the area form -/

lemma areaForm_add_left (x y z : Plane) :
    o.areaForm (x + y) z = o.areaForm x z + o.areaForm y z := by simp

lemma areaForm_sub_left (x y z : Plane) :
    o.areaForm (x - y) z = o.areaForm x z - o.areaForm y z := by simp

lemma areaForm_neg_left (x y : Plane) : o.areaForm (-x) y = -o.areaForm x y := by simp

lemma areaForm_add_right (x y z : Plane) :
    o.areaForm x (y + z) = o.areaForm x y + o.areaForm x z := by simp

lemma areaForm_sub_right (x y z : Plane) :
    o.areaForm x (y - z) = o.areaForm x y - o.areaForm x z := by simp

lemma areaForm_neg_right (x y : Plane) : o.areaForm x (-y) = -o.areaForm x y := by simp

/-- `ω (-a - b) (a - b) = 2 ω a b`. -/
lemma areaForm_neg_sub_sub (a b : Plane) :
    o.areaForm (-a - b) (a - b) = 2 * o.areaForm a b := by
  rw [areaForm_sub_left, areaForm_sub_right, areaForm_sub_right, areaForm_neg_left,
    areaForm_neg_left, o.areaForm_apply_self, o.areaForm_apply_self, o.areaForm_swap b a]
  ring

/-- `⟪-a - b, a - b⟫ = ‖b‖ ^ 2 - ‖a‖ ^ 2`. -/
lemma inner_neg_sub_sub (a b : Plane) : ⟪-a - b, a - b⟫ = ‖b‖ ^ 2 - ‖a‖ ^ 2 := by
  rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_neg_left, inner_neg_left,
    real_inner_comm b a, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring

/-- `⟪c • x - z, y⟫ = c * ⟪x, y⟫ - ⟪z, y⟫`. -/
lemma inner_smul_sub (c : ℝ) (x z y : Plane) :
    ⟪c • x - z, y⟫ = c * ⟪x, y⟫ - ⟪z, y⟫ := by
  rw [inner_sub_left, real_inner_smul_left]

/-- In a two-dimensional oriented inner product space, a vector whose area form with a nonzero
vector vanishes is a multiple of it. -/
lemma exists_smul_of_areaForm_eq_zero {v x : Plane} (hv : v ≠ 0)
    (h : o.areaForm v x = 0) : ∃ c : ℝ, x = c • v := by
  let b := o.basisRightAngleRotation v hv
  have hb0 : b 0 = v := by simp [b]
  have hb1 : b 1 = o.rightAngleRotation v := by simp [b]
  have hJ : o.areaForm v (o.rightAngleRotation v) = ‖v‖ ^ 2 := by
    rw [o.areaForm_rightAngleRotation_right, real_inner_self_eq_norm_sq]
  have hω : o.areaForm v x = b.repr x 1 * ‖v‖ ^ 2 := by
    conv_lhs => rw [← b.sum_repr x]
    rw [Fin.sum_univ_two, map_add, map_smul, map_smul, hb0, hb1,
      o.areaForm_apply_self, hJ]
    ring
  have hv2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  have hb1z : b.repr x 1 = 0 := by
    rw [hω] at h
    rcases mul_eq_zero.1 h with h' | h'
    · exact h'
    · exact absurd h' hv2
  refine ⟨b.repr x 0, ?_⟩
  conv_lhs => rw [← b.sum_repr x]
  rw [Fin.sum_univ_two, hb1z, hb0]
  simp

/-! ## The sine and cosine of an angle, multiplied by the two sides -/

lemma sin_angle_mul_dist_mul_dist (P Q R : Plane) :
    Real.sin (EuclideanGeometry.angle P Q R) * (dist P Q * dist R Q)
      = |o.areaForm (P - Q) (R - Q)| := by
  have h : EuclideanGeometry.angle P Q R = InnerProductGeometry.angle (P - Q) (R - Q) := by
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub]
  rw [h, dist_eq_norm, dist_eq_norm, InnerProductGeometry.sin_angle_mul_norm_mul_norm]
  have hsq : ⟪P - Q, P - Q⟫ * ⟪R - Q, R - Q⟫ - ⟪P - Q, R - Q⟫ * ⟪P - Q, R - Q⟫
      = o.areaForm (P - Q) (R - Q) ^ 2 := by
    rw [real_inner_self_eq_norm_sq (P - Q), real_inner_self_eq_norm_sq (R - Q)]
    have hh := o.inner_sq_add_areaForm_sq (P - Q) (R - Q)
    nlinarith [hh]
  rw [← Real.sqrt_sq_eq_abs (o.areaForm (P - Q) (R - Q)), hsq]

lemma cos_angle_mul_dist_mul_dist (P Q R : Plane) :
    Real.cos (EuclideanGeometry.angle P Q R) * (dist P Q * dist R Q)
      = ⟪P - Q, R - Q⟫ := by
  have h : EuclideanGeometry.angle P Q R = InnerProductGeometry.angle (P - Q) (R - Q) := by
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub]
  rw [h, dist_eq_norm, dist_eq_norm, InnerProductGeometry.cos_angle_mul_norm_mul_norm]

end

end Submission.Obl.powN_circle_criterion

open Submission.Obl.powN_circle_criterion

theorem Submission.powN_circle_criterion : ∀ (A K L N O : Plane), ¬ Collinear ℝ ({A, K, L} : Set Plane) → dist O A = dist O K → dist O A = dist O L → (affineSpan ℝ ({A, L} : Set Plane)).SOppSide N K → EuclideanGeometry.angle A N L + EuclideanGeometry.angle A K L > Real.pi → dist O N < dist O A := by
  intro A K L N O hncol hOK hOL hside hangle
  haveI : Fact (finrank ℝ Plane = 2) := ⟨by simp [Plane]⟩
  let o : Orientation ℝ Plane (Fin 2) := Module.Oriented.positiveOrientation
  -- ## Setup
  set m : Plane := midpoint ℝ A L with hm_def
  set v : Plane := L - m with hv_def
  set n : Plane := N - m with hn_def
  set k : Plane := K - m with hk_def
  set oo : Plane := O - m with hoo_def
  have hAL : A ≠ L := by
    intro h
    apply hncol
    rw [← h]
    simpa using (collinear_pair (k := ℝ) K A : Collinear ℝ ({K, A} : Set Plane))
  have hAm : A - m = -v := by
    rw [hv_def, hm_def]
    have hl := left_vsub_midpoint (R := ℝ) A L
    have hr := right_vsub_midpoint (R := ℝ) A L
    rw [vsub_eq_sub] at hl hr
    rw [hl, hr]
    simp only [vsub_eq_sub]
    rw [← neg_sub L A, smul_neg]
  have hAeq : A = m - v := by
    calc A = (A - m) + m := by abel
      _ = -v + m := by rw [hAm]
      _ = m - v := by abel
  have hLeq : L = m + v := by rw [hv_def]; abel
  have hNeq : N = m + n := by rw [hn_def]; abel
  have hKeq : K = m + k := by rw [hk_def]; abel
  have hOeq : O = m + oo := by rw [hoo_def]; abel
  have hv_eq : v = (⅟2 : ℝ) • (L - A) := by
    rw [hv_def, hm_def]
    have hr := right_vsub_midpoint (R := ℝ) A L
    simpa only [vsub_eq_sub] using hr
  have hvne : v ≠ 0 := by
    rw [hv_eq]
    have hLA : L - A ≠ 0 := by
      intro h
      exact hAL (sub_eq_zero.mp h).symm
    exact smul_ne_zero (by norm_num) hLA
  -- ## Distances rewritten in terms of `v`, `n`, `k`, `oo`
  have hAO : dist O A = ‖v + oo‖ := by
    rw [dist_eq_norm, hOeq, hAeq]; congr 1; abel
  have hLO : dist O L = ‖v - oo‖ := by
    rw [dist_eq_norm, hOeq, hLeq]
    have h' : (m + oo) - (m + v) = -(v - oo) := by abel
    rw [h', norm_neg]
  have hNO : dist O N = ‖n - oo‖ := by
    rw [dist_eq_norm, hOeq, hNeq]
    have h' : (m + oo) - (m + n) = -(n - oo) := by abel
    rw [h', norm_neg]
  have hKO : dist O K = ‖k - oo‖ := by
    rw [dist_eq_norm, hOeq, hKeq]
    have h' : (m + oo) - (m + k) = -(k - oo) := by abel
    rw [h', norm_neg]
  -- `O` lies on the perpendicular bisector of `AL`
  have hvo : ⟪v, oo⟫ = 0 := by
    have h1 : ‖v + oo‖ = ‖v - oo‖ := by rw [← hAO, ← hLO, hOL]
    have h2 := congrArg (· ^ 2) h1
    have e1 : ‖v + oo‖ ^ 2 = ‖v‖ ^ 2 + 2 * ⟪v, oo⟫ + ‖oo‖ ^ 2 := norm_add_sq_real v oo
    have e2 : ‖v - oo‖ ^ 2 = ‖v‖ ^ 2 - 2 * ⟪v, oo⟫ + ‖oo‖ ^ 2 := norm_sub_sq_real v oo
    linarith
  have hov : ⟪oo, v⟫ = 0 := by rwa [real_inner_comm]
  -- `K` lies on the circle
  have hKc : ‖k - oo‖ = ‖v + oo‖ := by rw [← hKO, ← hAO, hOK]
  have hKrel : ‖k‖ ^ 2 - ‖v‖ ^ 2 = 2 * ⟪k, oo⟫ := by
    have h2 := congrArg (· ^ 2) hKc
    have e1 : ‖k - oo‖ ^ 2 = ‖k‖ ^ 2 - 2 * ⟪k, oo⟫ + ‖oo‖ ^ 2 := norm_sub_sq_real k oo
    have e2 : ‖v + oo‖ ^ 2 = ‖v‖ ^ 2 + 2 * ⟪v, oo⟫ + ‖oo‖ ^ 2 := norm_add_sq_real v oo
    linarith
  -- ## The line `AL`
  have hALd : ⟪A - L, oo⟫ = 0 := by
    have h2 : A - L = -(2 : ℝ) • v := by
      rw [hv_eq, smul_smul]
      norm_num
    rw [h2, inner_smul_left, hvo, mul_zero]
  have hdir : (affineSpan ℝ ({A, L} : Set Plane)).direction
      = Submodule.span ℝ ({A - L} : Set Plane) := by
    rw [direction_affineSpan, vectorSpan_pair, vsub_eq_sub]
  have hmem_line : ∀ p ∈ affineSpan ℝ ({A, L} : Set Plane), ⟪p - m, oo⟫ = 0 := by
    intro p hp
    have hpm : p - A ∈ (affineSpan ℝ ({A, L} : Set Plane)).direction :=
      AffineSubspace.vsub_mem_direction hp
        (subset_affineSpan ℝ ({A, L} : Set Plane) (by simp : A ∈ ({A, L} : Set Plane)))
    rw [hdir] at hpm
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hpm
    have h1 : p - m = c • (A - L) - v := by
      rw [show p = (p - A) + A by abel, ← hc, hAeq]
      abel
    rw [h1, inner_smul_sub c (A - L) v oo, hALd, hvo, mul_zero, zero_sub]
    ring
  -- ## Nondegeneracy of the area form
  have hvn : o.areaForm v n ≠ 0 := by
    intro h
    obtain ⟨c, hc⟩ := exists_smul_of_areaForm_eq_zero hvne h
    apply hside.2.1
    have hNA : N - A = (c + 1) • v := by
      have h' : N - A = n + v := by rw [hNeq, hAeq]; abel
      rw [h', hc, add_smul, one_smul]
    have hv_span : v ∈ Submodule.span ℝ ({A - L} : Set Plane) := by
      have h1 : A - L ∈ Submodule.span ℝ ({A - L} : Set Plane) :=
        Submodule.subset_span (by simp)
      have h2 : -(A - L) ∈ Submodule.span ℝ ({A - L} : Set Plane) := Submodule.neg_mem _ h1
      rw [hv_eq, ← neg_sub A L]
      exact Submodule.smul_mem _ _ h2
    have hdirA : N - A ∈ (affineSpan ℝ ({A, L} : Set Plane)).direction := by
      rw [hdir, hNA]
      exact Submodule.smul_mem _ _ hv_span
    have hAN : N = (N - A) + A := by abel
    rw [hAN]
    simpa [vadd_eq_add] using
      AffineSubspace.vadd_mem_of_mem_direction hdirA
        (subset_affineSpan ℝ ({A, L} : Set Plane) (by simp : A ∈ ({A, L} : Set Plane)))
  have hvk : o.areaForm v k ≠ 0 := by
    intro h
    obtain ⟨c, hc⟩ := exists_smul_of_areaForm_eq_zero hvne h
    apply hside.2.2
    have hKA : K - A = (c + 1) • v := by
      have h' : K - A = k + v := by rw [hKeq, hAeq]; abel
      rw [h', hc, add_smul, one_smul]
    have hv_span : v ∈ Submodule.span ℝ ({A - L} : Set Plane) := by
      have h1 : A - L ∈ Submodule.span ℝ ({A - L} : Set Plane) :=
        Submodule.subset_span (by simp)
      have h2 : -(A - L) ∈ Submodule.span ℝ ({A - L} : Set Plane) := Submodule.neg_mem _ h1
      rw [hv_eq, ← neg_sub A L]
      exact Submodule.smul_mem _ _ h2
    have hdirA : K - A ∈ (affineSpan ℝ ({A, L} : Set Plane)).direction := by
      rw [hdir, hKA]
      exact Submodule.smul_mem _ _ hv_span
    have hAK : K = (K - A) + A := by abel
    rw [hAK]
    simpa [vadd_eq_add] using
      AffineSubspace.vadd_mem_of_mem_direction hdirA
        (subset_affineSpan ℝ ({A, L} : Set Plane) (by simp : A ∈ ({A, L} : Set Plane)))
  -- ## The area form relation
  have hrel : ∀ x : Plane, o.areaForm v x * ‖oo‖ ^ 2 = o.areaForm v oo * ⟪oo, x⟫ := by
    intro x
    have h := o.inner_mul_areaForm_sub oo v x
    have h1 : o.areaForm oo v = -o.areaForm v oo := by
      rw [o.areaForm_swap v oo]; ring
    rw [hov, h1] at h
    have h' : o.areaForm v oo * ⟪oo, x⟫ = ‖oo‖ ^ 2 * o.areaForm v x := by simpa using h
    rw [h']
    ring
  -- ## The angles
  set th : ℝ := EuclideanGeometry.angle A N L with hth
  set ch : ℝ := EuclideanGeometry.angle A K L with hch
  set B1 : ℝ := ‖n‖ ^ 2 - ‖v‖ ^ 2 with hB1
  set B2 : ℝ := ‖k‖ ^ 2 - ‖v‖ ^ 2 with hB2
  have hB2rel : B2 = 2 * ⟪k, oo⟫ := by rw [hB2]; exact hKrel
  have hdistAN : 0 < dist A N := by
    rw [dist_pos]
    intro h
    apply hside.2.1
    rw [← h]
    exact subset_affineSpan ℝ ({A, L} : Set Plane) (by simp : A ∈ ({A, L} : Set Plane))
  have hdistLN : 0 < dist L N := by
    rw [dist_pos]
    intro h
    apply hside.2.1
    rw [← h]
    exact subset_affineSpan ℝ ({A, L} : Set Plane) (by simp : L ∈ ({A, L} : Set Plane))
  have hdistAK : 0 < dist A K := by
    rw [dist_pos]
    intro h
    apply hside.2.2
    rw [← h]
    exact subset_affineSpan ℝ ({A, L} : Set Plane) (by simp : A ∈ ({A, L} : Set Plane))
  have hdistLK : 0 < dist L K := by
    rw [dist_pos]
    intro h
    apply hside.2.2
    rw [← h]
    exact subset_affineSpan ℝ ({A, L} : Set Plane) (by simp : L ∈ ({A, L} : Set Plane))
  have hcosN : Real.cos th * (dist A N * dist L N) = B1 := by
    rw [hth, hB1, cos_angle_mul_dist_mul_dist]
    have h1 : A - N = -v - n := by rw [hAeq, hNeq]; abel
    have h2 : L - N = v - n := by rw [hLeq, hNeq]; abel
    rw [h1, h2]
    exact inner_neg_sub_sub v n
  have hcosK : Real.cos ch * (dist A K * dist L K) = B2 := by
    rw [hch, hB2, cos_angle_mul_dist_mul_dist]
    have h1 : A - K = -v - k := by rw [hAeq, hKeq]; abel
    have h2 : L - K = v - k := by rw [hLeq, hKeq]; abel
    rw [h1, h2]
    exact inner_neg_sub_sub v k
  have hsinN : Real.sin th * (dist A N * dist L N) = 2 * |o.areaForm v n| := by
    rw [hth, sin_angle_mul_dist_mul_dist (o := o)]
    have h1 : A - N = -v - n := by rw [hAeq, hNeq]; abel
    have h2 : L - N = v - n := by rw [hLeq, hNeq]; abel
    rw [h1, h2, areaForm_neg_sub_sub (o := o) v n, abs_mul]
    norm_num
  have hsinK : Real.sin ch * (dist A K * dist L K) = 2 * |o.areaForm v k| := by
    rw [hch, sin_angle_mul_dist_mul_dist (o := o)]
    have h1 : A - K = -v - k := by rw [hAeq, hKeq]; abel
    have h2 : L - K = v - k := by rw [hLeq, hKeq]; abel
    rw [h1, h2, areaForm_neg_sub_sub (o := o) v k, abs_mul]
    norm_num
  -- ## `θ` and `χ` lie in `(0, π)`
  have hsinNpos : Real.sin th > 0 := by
    have hANLN : 0 < dist A N * dist L N := mul_pos hdistAN hdistLN
    have h2 : 0 < 2 * |o.areaForm v n| := by
      have h3 : 0 < |o.areaForm v n| := abs_pos.mpr hvn
      linarith
    have hdiv : Real.sin th = (2 * |o.areaForm v n|) / (dist A N * dist L N) := by
      rw [eq_div_iff (ne_of_gt hANLN)]
      linarith [hsinN]
    rw [hdiv]
    positivity
  have hsinKpos : Real.sin ch > 0 := by
    have hAKLK : 0 < dist A K * dist L K := mul_pos hdistAK hdistLK
    have h2 : 0 < 2 * |o.areaForm v k| := by
      have h3 : 0 < |o.areaForm v k| := abs_pos.mpr hvk
      linarith
    have hdiv : Real.sin ch = (2 * |o.areaForm v k|) / (dist A K * dist L K) := by
      rw [eq_div_iff (ne_of_gt hAKLK)]
      linarith [hsinK]
    rw [hdiv]
    positivity
  have hth_le : th ≤ Real.pi := by
    rw [hth, EuclideanGeometry.angle]
    exact InnerProductGeometry.angle_le_pi _ _
  have hch_le : ch ≤ Real.pi := by
    rw [hch, EuclideanGeometry.angle]
    exact InnerProductGeometry.angle_le_pi _ _
  have hth_lt : th < Real.pi := by
    rcases lt_or_eq_of_le hth_le with h | h
    · exact h
    · rw [h] at hsinNpos
      rw [Real.sin_pi] at hsinNpos
      linarith
  have hch_lt : ch < Real.pi := by
    rcases lt_or_eq_of_le hch_le with h | h
    · exact h
    · rw [h] at hsinKpos
      rw [Real.sin_pi] at hsinKpos
      linarith
  have hsinneg : Real.sin (th + ch) < 0 := by
    have h1 : 0 < 2 * Real.pi - (th + ch) := by linarith
    have h2 : 2 * Real.pi - (th + ch) < Real.pi := by linarith
    have h3 := Real.sin_pos_of_pos_of_lt_pi h1 h2
    rw [Real.sin_two_pi_sub] at h3
    linarith
  -- ## The sine-sum identity
  have hsinSum : Real.sin (th + ch) * (dist A N * dist L N * (dist A K * dist L K))
      = 2 * (|o.areaForm v n| * B2 + B1 * |o.areaForm v k|) := by
    rw [Real.sin_add]
    calc (Real.sin th * Real.cos ch + Real.cos th * Real.sin ch)
          * (dist A N * dist L N * (dist A K * dist L K))
        = (Real.sin th * (dist A N * dist L N)) * (Real.cos ch * (dist A K * dist L K))
          + (Real.cos th * (dist A N * dist L N)) * (Real.sin ch * (dist A K * dist L K)) := by
          ring
      _ = 2 * (|o.areaForm v n| * B2 + B1 * |o.areaForm v k|) := by
          rw [hsinN, hcosN, hcosK, hsinK]
          ring
  have hdistpos : 0 < dist A N * dist L N * (dist A K * dist L K) := by positivity
  have hcore : 2 * (|o.areaForm v n| * B2 + B1 * |o.areaForm v k|) < 0 := by
    rw [← hsinSum]
    exact mul_neg_of_neg_of_pos hsinneg hdistpos
  -- ## The goal from `B1 - 2⟪n,oo⟫ < 0`
  have goal_of_target : B1 - 2 * ⟪n, oo⟫ < 0 → dist O N < dist O A := by
    intro h
    have h2 : ‖n - oo‖ ^ 2 < ‖v + oo‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_add_sq_real]
      rw [hB1] at h
      linarith
    have h3 : ‖n - oo‖ < ‖v + oo‖ := by
      have h4 := abs_lt_of_sq_lt_sq h2 (norm_nonneg (v + oo))
      rwa [abs_of_nonneg (norm_nonneg (n - oo))] at h4
    calc dist O N = ‖n - oo‖ := hNO
      _ < ‖v + oo‖ := h3
      _ = dist O A := hAO.symm
  by_cases hoo0 : oo = 0
  · -- ## Case `O` is the midpoint of `AL`
    have hB2z : B2 = 0 := by rw [hB2rel, hoo0]; simp
    rw [hB2z] at hcore
    simp only [mul_zero, zero_add] at hcore
    have h2 : 0 < |o.areaForm v k| := abs_pos.mpr hvk
    have h3 : B1 * |o.areaForm v k| < 0 := by linarith [hcore]
    have hB1neg : B1 < 0 := by
      rcases mul_neg_iff.1 h3 with ⟨h4, h5⟩ | ⟨h4, _⟩
      · exact absurd h5 (not_lt.mpr (le_of_lt h2))
      · exact h4
    apply goal_of_target
    have hz : ⟪n, oo⟫ = 0 := by rw [hoo0, inner_zero_right]
    rw [hz, mul_zero, sub_zero]
    exact hB1neg
  · -- ## Case `oo ≠ 0`
    have hvv : o.areaForm v oo ≠ 0 := by
      intro h
      obtain ⟨c, hc⟩ := exists_smul_of_areaForm_eq_zero hvne h
      rw [hc] at hvo
      simp only [inner_smul_right, real_inner_self_eq_norm_sq] at hvo
      have hv2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hvne)
      have hc0 : c = 0 := by
        rcases mul_eq_zero.1 hvo with h' | h'
        · exact h'
        · exact absurd h' hv2
      rw [hc0, zero_smul] at hc
      exact hoo0 hc
    -- `⟪n,oo⟫ ≠ 0`
    have hn0 : ⟪n, oo⟫ ≠ 0 := by
      intro h
      have hn0' : ⟪oo, n⟫ = 0 := by rwa [real_inner_comm] at h
      have h1 := hrel n
      rw [hn0', mul_zero] at h1
      have hoo2 : ‖oo‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hoo0)
      have hz : o.areaForm v n = 0 := by
        rcases mul_eq_zero.1 h1 with h' | h'
        · exact h'
        · exact absurd h' hoo2
      exact hvn hz
    -- the sign from `SOppSide`
    obtain ⟨p₁, hp₁, p₂, hp₂, hray⟩ := hside.1
    simp only [vsub_eq_sub] at hray
    have hnp₁ : N - p₁ ≠ 0 := by
      intro h
      apply hside.2.1
      have h' : N = p₁ := by rw [← sub_eq_zero]; exact h
      rw [h']; exact hp₁
    have hp₂K : p₂ - K ≠ 0 := by
      intro h
      apply hside.2.2
      have h' : p₂ = K := by rw [← sub_eq_zero]; exact h
      rw [← h']; exact hp₂
    obtain ⟨r, hr, hreq⟩ := hray.exists_pos_left hnp₁ hp₂K
    have hsign : ⟪n, oo⟫ * ⟪k, oo⟫ < 0 := by
      have e1 : ⟪p₂ - K, oo⟫ = -⟪k, oo⟫ := by
        rw [show p₂ - K = (p₂ - m) - k by rw [hk_def]; abel]
        rw [inner_sub_left, hmem_line p₂ hp₂, zero_sub]
      have e2 : ⟪N - p₁, oo⟫ = ⟪n, oo⟫ := by
        rw [show N - p₁ = n - (p₁ - m) by rw [hn_def]; abel]
        rw [inner_sub_left, hmem_line p₁ hp₁, sub_zero]
      have e3 : ⟪p₂ - K, oo⟫ = r * ⟪N - p₁, oo⟫ := by
        rw [← hreq, real_inner_smul_left]
      rw [e1, e2] at e3
      have hkval : ⟪k, oo⟫ = -r * ⟪n, oo⟫ := by linarith only [e3]
      have hsq : 0 < ⟪n, oo⟫ * ⟪n, oo⟫ := mul_self_pos.mpr hn0
      have hrpos : 0 < r := hr
      rw [hkval]
      have hrr : ⟪n, oo⟫ * (-r * ⟪n, oo⟫) = -r * (⟪n, oo⟫ * ⟪n, oo⟫) := by ring
      rw [hrr]
      exact mul_neg_of_neg_of_pos (by linarith only [hrpos]) hsq
    -- absolute-value identities from `hrel`
    have hA1 : |o.areaForm v n| * ‖oo‖ ^ 2 = |o.areaForm v oo| * |⟪oo, n⟫| := by
      have h := congrArg abs (hrel n)
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖oo‖)] at h
      exact h
    have hA2 : |o.areaForm v k| * ‖oo‖ ^ 2 = |o.areaForm v oo| * |⟪oo, k⟫| := by
      have h := congrArg abs (hrel k)
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖oo‖)] at h
      exact h
    have hWpos : 0 < |o.areaForm v oo| := abs_pos.mpr hvv
    have hk0 : ⟪k, oo⟫ ≠ 0 := by
      intro h
      rw [h, mul_zero] at hsign
      exact lt_irrefl _ hsign
    have hQpos : 0 < |⟪oo, k⟫| := by
      rw [abs_pos]
      rwa [real_inner_comm]
    -- the algebra
    have hident : 2 * (|o.areaForm v n| * B2 + B1 * |o.areaForm v k|) * ‖oo‖ ^ 2
        = 2 * |o.areaForm v oo| * |⟪oo, k⟫| * (B1 - 2 * ⟪n, oo⟫) := by
      have hkey : |⟪oo, n⟫| * (2 * ⟪k, oo⟫) + B1 * |⟪oo, k⟫|
          = |⟪oo, k⟫| * (B1 - 2 * ⟪n, oo⟫) := by
        have hs : ⟪oo, n⟫ * ⟪oo, k⟫ < 0 := by
          have h1 : ⟪oo, n⟫ = ⟪n, oo⟫ := (real_inner_comm oo n).symm
          have h2 : ⟪oo, k⟫ = ⟪k, oo⟫ := (real_inner_comm oo k).symm
          rw [h1, h2]
          exact hsign
        have hk2 : ⟪k, oo⟫ = ⟪oo, k⟫ := (real_inner_comm k oo).symm
        have hn2 : ⟪n, oo⟫ = ⟪oo, n⟫ := (real_inner_comm n oo).symm
        rcases mul_neg_iff.1 hs with ⟨hn, hk⟩ | ⟨hn, hk⟩
        · rw [abs_of_pos hn, abs_of_neg hk, hk2, hn2]
          ring
        · rw [abs_of_neg hn, abs_of_pos hk, hk2, hn2]
          ring
      rw [hB2rel]
      calc 2 * (|o.areaForm v n| * (2 * ⟪k, oo⟫) + B1 * |o.areaForm v k|) * ‖oo‖ ^ 2
          = 2 * ((|o.areaForm v n| * ‖oo‖ ^ 2) * (2 * ⟪k, oo⟫)
              + B1 * (|o.areaForm v k| * ‖oo‖ ^ 2)) := by ring
        _ = 2 * ((|o.areaForm v oo| * |⟪oo, n⟫|) * (2 * ⟪k, oo⟫)
              + B1 * (|o.areaForm v oo| * |⟪oo, k⟫|)) := by rw [hA1, hA2]
        _ = 2 * (|o.areaForm v oo| * (|⟪oo, n⟫| * (2 * ⟪k, oo⟫) + B1 * |⟪oo, k⟫|)) := by
              ring
        _ = 2 * |o.areaForm v oo| * |⟪oo, k⟫| * (B1 - 2 * ⟪n, oo⟫) := by
              rw [hkey]; ring
    have htarget : B1 - 2 * ⟪n, oo⟫ < 0 := by
      have hpos : 0 < 2 * |o.areaForm v oo| * |⟪oo, k⟫| := by positivity
      have hoo2 : 0 < ‖oo‖ ^ 2 := by positivity
      have ha : (2 * (|o.areaForm v n| * B2 + B1 * |o.areaForm v k|)) * ‖oo‖ ^ 2 < 0 :=
        mul_neg_of_neg_of_pos hcore hoo2
      rw [hident] at ha
      rcases mul_neg_iff.1 ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h2
      · exact absurd hpos (not_lt.mpr (le_of_lt h1))
    exact goal_of_target htarget
