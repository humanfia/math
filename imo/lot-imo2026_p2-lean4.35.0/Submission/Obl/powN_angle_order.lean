import Mathlib
import ChallengeDeps
import Submission.Obl.iso_angle_conv
import Submission.Obl.iso_side_order
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

/-!
# `Submission.powN_angle_order`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.powN_angle_order`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/powN_angle_order/`
belong to this obligation.
-/

open EuclideanGeometry
open scoped EuclideanGeometry

namespace Submission.Obl.powN_angle_order

/-- Comparing coefficients in the basis of edge directions `A - B`, `C - B`. -/
lemma coeff_eq_of_eq_smul_add {A B C : Plane}
    (hABC : ¬ Collinear ℝ ({A, B, C} : Set Plane))
    {x1 y1 x2 y2 : ℝ}
    (h : x1 • (A - B) + y1 • (C - B) = x2 • (A - B) + y2 • (C - B)) :
    x1 = x2 ∧ y1 = y2 := by
  have h0 : (x1 - x2) • (A - B) + (y1 - y2) • (C - B) = 0 := by
    have h' : (x1 - x2) • (A - B) + (y1 - y2) • (C - B)
        = (x1 • (A - B) + y1 • (C - B)) - (x2 • (A - B) + y2 • (C - B)) := by
      module
    rw [h', h, sub_self]
  obtain ⟨h1, h2⟩ :=
    Submission.Obl.iso_side_order.coeffs_eq_zero_of_smul_add_smul_eq_zero hABC h0
  exact ⟨by linarith, by linarith⟩

end Submission.Obl.powN_angle_order

theorem Submission.powN_angle_order : ∀ (A B C K L O M N : Plane), ¬ Collinear ℝ ({A, B, C} : Set Plane) → M = midpoint ℝ A B → N = midpoint ℝ A C → InsideTriangle B M C K → InsideTriangle B N C L → InsideAngle L B A K → InsideAngle A C K L → EuclideanGeometry.angle K B A = EuclideanGeometry.angle A C L → IsCircumcentre A K L O → dist A B ≠ dist A C → 2 * dist C L * Real.sin (EuclideanGeometry.angle A B L) = dist A C * Real.sin (EuclideanGeometry.angle K B L) → 2 * dist B K * Real.sin (EuclideanGeometry.angle A C K) = dist A B * Real.sin (EuclideanGeometry.angle L C K) → EuclideanGeometry.angle K B L < EuclideanGeometry.angle A K L := by
  intro A B C K L O M N hABC hM hN hK hL hKa hLa hangleeq hO hne hE2 hE3
  -- ## Barycentric data
  obtain ⟨α, β, γ, hα, hβ, hγ, hsumK, hKexp⟩ := hK
  obtain ⟨a, b, c, ha, hb, hc, hsumL, hLexp⟩ := hL
  obtain ⟨s, t, hs, ht, hKaexp⟩ := hKa
  obtain ⟨s', t', hs', ht', hLaexp⟩ := hLa
  have hα' : α = 1 - β - γ := by linarith
  have hc' : c = 1 - a - b := by linarith
  have hMB : M - B = (2:ℝ)⁻¹ • (A - B) := Submission.Obl.iso_side_order.midpoint_sub_left hM
  have hNC : N - C = (2:ℝ)⁻¹ • (A - C) := Submission.Obl.iso_side_order.midpoint_sub_left hN
  have hM' : M = B + (2:ℝ)⁻¹ • (A - B) := by rw [← hMB]; abel
  have hN' : N = C + (2:ℝ)⁻¹ • (A - C) := by rw [← hNC]; abel
  -- ## `K` and `L` in the affine frame `(A, B, C)`
  have hKaff : K = (β * (2:ℝ)⁻¹) • A + (α + β * (2:ℝ)⁻¹) • B + γ • C := by
    rw [hKexp, hM']
    module
  have hLaff : L = (b * (2:ℝ)⁻¹) • A + a • B + (c + b * (2:ℝ)⁻¹) • C := by
    rw [hLexp, hN']
    module
  -- ## Edge-difference forms
  have hKB : K - B = (β * (2:ℝ)⁻¹) • (A - B) + γ • (C - B) := by
    rw [hKaff, hα']; module
  have hLB : L - B = (b * (2:ℝ)⁻¹) • (A - B) + (c + b * (2:ℝ)⁻¹) • (C - B) := by
    rw [hLaff, hc']; module
  have hLC : L - C = (b * (2:ℝ)⁻¹) • (A - C) + a • (B - C) := by
    rw [hLaff, hc']; module
  have hKC : K - C = (β * (2:ℝ)⁻¹) • (A - C) + (α + β * (2:ℝ)⁻¹) • (B - C) := by
    rw [hKaff, hα']; module
  -- ## Coefficient identifications from the two inside-angle hypotheses
  have hABC' : ¬ Collinear ℝ ({A, C, B} : Set Plane) := by
    rw [show ({A, C, B} : Set Plane) = {A, B, C} from by
      ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto]
    exact hABC
  have he1 : (β * (2:ℝ)⁻¹) • (A - B) + γ • (C - B)
      = (s * (b * (2:ℝ)⁻¹) + t) • (A - B) + (s * (c + b * (2:ℝ)⁻¹)) • (C - B) := by
    rw [← hKB, hKaexp, hLB]; module
  have he2 : (b * (2:ℝ)⁻¹) • (A - C) + a • (B - C)
      = (s' + t' * (β * (2:ℝ)⁻¹)) • (A - C) + (t' * (α + β * (2:ℝ)⁻¹)) • (B - C) := by
    rw [← hLC, hLaexp, hKC]; module
  have hcoef1 : β * (2:ℝ)⁻¹ = s * (b * (2:ℝ)⁻¹) + t :=
    (Submission.Obl.powN_angle_order.coeff_eq_of_eq_smul_add hABC he1).1
  have hcoef2 : γ = s * (c + b * (2:ℝ)⁻¹) :=
    (Submission.Obl.powN_angle_order.coeff_eq_of_eq_smul_add hABC he1).2
  have hcoef3 : b * (2:ℝ)⁻¹ = s' + t' * (β * (2:ℝ)⁻¹) :=
    (Submission.Obl.powN_angle_order.coeff_eq_of_eq_smul_add (B := C) (C := B) hABC' he2).1
  have hcoef4 : a = t' * (α + β * (2:ℝ)⁻¹) :=
    (Submission.Obl.powN_angle_order.coeff_eq_of_eq_smul_add (B := C) (C := B) hABC' he2).2
  -- ## The two inequalities carried by the inside-angle hypotheses
  have hI1 : 2 * γ * b < β * (2 * c + b) := by
    have hsb : s * b < β := by nlinarith [hcoef1, ht]
    have h1m : s * b * (2 * c + b) < β * (2 * c + b) :=
      mul_lt_mul_of_pos_right hsb (by linarith)
    have h2m : s * b * (2 * c + b) = 2 * (s * (c + b * (2:ℝ)⁻¹)) * b := by ring
    rw [h2m, ← hcoef2] at h1m
    exact h1m
  have hI2 : 2 * a * β < b * (2 * α + β) := by
    have ht'2 : t' * (2 * α + β) = 2 * a := by rw [hcoef4]; ring
    have hbgt : t' * β < b := by nlinarith [hcoef3, hs']
    have h1m : t' * β * (2 * α + β) < b * (2 * α + β) :=
      mul_lt_mul_of_pos_right hbgt (by linarith)
    rw [show t' * β * (2 * α + β) = (t' * (2 * α + β)) * β by ring, ht'2] at h1m
    exact h1m
  -- ## Positive coefficients for `K` in the frame `(A, B, L)`
  set P : ℝ := β * (2 * c + b) - 2 * γ * b with hPdef
  set Q : ℝ := (2 * α + β) * (2 * c + b) - 4 * γ * a with hQdef
  set R : ℝ := 4 * γ with hRdef
  set D : ℝ := 2 * (2 * c + b) with hDdef
  have hP : 0 < P := by rw [hPdef]; linarith
  have hQ : 0 < Q := by
    rw [hQdef]
    have h1m : 2 * γ * b * (2 * α + β) < β * (2 * c + b) * (2 * α + β) :=
      mul_lt_mul_of_pos_right hI1 (by linarith)
    have h2m : 2 * a * β * (2 * γ) < b * (2 * α + β) * (2 * γ) :=
      mul_lt_mul_of_pos_right hI2 (by linarith)
    have h3m : 2 * a * β * (2 * γ) < β * (2 * c + b) * (2 * α + β) := by
      nlinarith [h1m, h2m]
    have h4 : 4 * a * γ < (2 * c + b) * (2 * α + β) := by
      have h3m' : β * (4 * a * γ) < β * ((2 * c + b) * (2 * α + β)) := by
        rw [show β * (4 * a * γ) = 2 * a * β * (2 * γ) by ring,
          show β * ((2 * c + b) * (2 * α + β)) = β * (2 * c + b) * (2 * α + β) by ring]
        exact h3m
      exact lt_of_mul_lt_mul_left h3m' hβ.le
    linarith
  have hR : 0 < R := by rw [hRdef]; linarith
  have hDpos : 0 < D := by rw [hDdef]; linarith
  have hDsum : P + Q + R = D := by
    rw [hPdef, hQdef, hRdef, hDdef, hα', hc']
    ring
  -- ## `D • K = P • A + Q • B + R • L`
  have hKbig : D • K = P • A + Q • B + R • L := by
    rw [hKaff, hLaff, hPdef, hQdef, hRdef, hDdef, hα', hc']
    simp only [smul_add, smul_smul]
    module
  -- ## The resulting positive linear dependence of edge directions
  have h3 : P • (A - K) + Q • (B - K) + R • (L - K) = 0 := by
    have hK' : P • A + Q • B + R • L = (P + Q + R) • K := by
      rw [hDsum]; exact hKbig.symm
    have hsplit : P • (A - K) + Q • (B - K) + R • (L - K)
        = (P • A + Q • B + R • L) - (P + Q + R) • K := by module
    rw [hsplit, hK', sub_self]
  have hrel : Q • (B - K) = P • (K - A) + R • (K - L) := by
    have hzero : Q • (B - K) + (P • (A - K) + R • (L - K)) = 0 := by
      rw [← h3]; abel
    have hneg : P • (A - K) + R • (L - K) = -(Q • (B - K)) := by
      rw [eq_neg_iff_add_eq_zero, add_comm (P • (A - K) + R • (L - K)) (Q • (B - K))]
      exact hzero
    rw [show K - A = -(A - K) by abel, show K - L = -(L - K) by abel, smul_neg, smul_neg,
      ← neg_add, hneg, neg_neg]
  -- ## `K - B` lies in the nonnegative span of `A - K` and `L - K`
  have hdiv : B - K = (P / Q) • (K - A) + (R / Q) • (K - L) := by
    have hc := congrArg (fun v : Plane => (Q:ℝ)⁻¹ • v) hrel
    simp only [smul_add, smul_smul] at hc
    rw [show (Q:ℝ)⁻¹ * P = P / Q by field_simp,
      show (Q:ℝ)⁻¹ * R = R / Q by field_simp,
      inv_mul_cancel₀ (ne_of_gt hQ), one_smul] at hc
    exact hc
  have hrel' : K - B = (P / Q) • (A - K) + (R / Q) • (L - K) := by
    rw [show K - B = -(B - K) by abel, show A - K = -(K - A) by abel,
      show L - K = -(K - L) by abel, smul_neg, smul_neg, ← neg_add, ← hdiv]
  have hspan : (K - B) ∈ Submodule.span NNReal ({A - K, L - K} : Set Plane) := by
    rw [Submodule.mem_span_pair]
    refine ⟨(⟨P / Q, (div_pos hP hQ).le⟩ : NNReal), (⟨R / Q, (div_pos hR hQ).le⟩ : NNReal), ?_⟩
    exact hrel'.symm
  -- ## Distances and the angle sum around `K`
  have hnK : ¬ Collinear ℝ ({A, B, K} : Set Plane) :=
    Submission.Obl.iso_angle_conv.not_collinear_of_affine_comb hABC (by linarith)
      (ne_of_gt hγ) hKaff
  have hKBne : K ≠ B := by
    intro h
    apply hnK
    rw [h]
    simpa using collinear_pair ℝ A B
  have hsum2pi : EuclideanGeometry.angle A K L
      = (Real.pi - EuclideanGeometry.angle A K B) + (Real.pi - EuclideanGeometry.angle B K L) := by
    have hkey := InnerProductGeometry.angle_eq_angle_add_add_angle_add_of_mem_span
      (x := A - K) (y := K - B) (z := L - K) (sub_ne_zero.mpr hKBne) hspan
    have hab : InnerProductGeometry.angle (A - K) (K - B)
        = Real.pi - InnerProductGeometry.angle (A - K) (B - K) := by
      rw [show K - B = -(B - K) by abel, InnerProductGeometry.angle_neg_right]
    have hbc : InnerProductGeometry.angle (K - B) (L - K)
        = Real.pi - InnerProductGeometry.angle (B - K) (L - K) := by
      rw [show K - B = -(B - K) by abel, InnerProductGeometry.angle_neg_left]
    rw [hab, hbc] at hkey
    show InnerProductGeometry.angle (A - K) (L - K)
      = (Real.pi - InnerProductGeometry.angle (A - K) (B - K))
        + (Real.pi - InnerProductGeometry.angle (B - K) (L - K))
    exact hkey
  -- ## The two triangle sums
  have htri1 : EuclideanGeometry.angle K B A + EuclideanGeometry.angle A K B
      + EuclideanGeometry.angle B A K = Real.pi := by
    have h := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (p₁ := A) (p₂ := B) K
      (Ne.symm (ne₁₂_of_not_collinear hABC))
    rw [EuclideanGeometry.angle_comm A B K, EuclideanGeometry.angle_comm B K A,
      EuclideanGeometry.angle_comm K A B] at h
    exact h
  have htri2 : EuclideanGeometry.angle B K L + EuclideanGeometry.angle B L K
      + EuclideanGeometry.angle K B L = Real.pi := by
    have h := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (p₁ := B) (p₂ := K) L hKBne
    rw [EuclideanGeometry.angle_comm K L B, EuclideanGeometry.angle_comm L B K] at h
    exact h
  -- ## Positivity of the angles at `A` and `B`
  have hnAK : ¬ Collinear ℝ ({K, B, A} : Set Plane) := by
    rw [show ({K, B, A} : Set Plane) = {A, B, K} from by
      ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto]
    exact hnK
  have hnBAK : ¬ Collinear ℝ ({B, A, K} : Set Plane) := by
    rw [show ({B, A, K} : Set Plane) = {A, B, K} from by
      ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto]
    exact hnK
  have hx : 0 < EuclideanGeometry.angle K B A :=
    EuclideanGeometry.angle_pos_of_not_collinear hnAK
  have ha1 : 0 < EuclideanGeometry.angle B A K :=
    EuclideanGeometry.angle_pos_of_not_collinear hnBAK
  have hBLK : 0 ≤ EuclideanGeometry.angle B L K := by
    show 0 ≤ InnerProductGeometry.angle (B - L) (K - L)
    exact InnerProductGeometry.angle_nonneg _ _
  -- ## Conclusion
  linarith [hsum2pi, htri1, htri2, hx, ha1, hBLK]
