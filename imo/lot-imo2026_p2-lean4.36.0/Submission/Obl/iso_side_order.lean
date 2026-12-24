import Mathlib
import ChallengeDeps
import Submission.Obl.sine_rule_K
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

/-!
# `Submission.iso_side_order`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.iso_side_order`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/iso_side_order/`
belong to this obligation.
-/

open EuclideanGeometry
open scoped EuclideanGeometry

namespace Submission.Obl.iso_side_order

/-! ### Inside a triangle implies inside the three angles -/

/-- A point inside the triangle `X Y Z` lies inside the angle at `X`, i.e. in the angle
spanned by the rays `X Z` and `X Y`. -/
lemma insideTriangle_insideAngle_fst {X Y Z P : Plane} (h : InsideTriangle X Y Z P) :
    InsideAngle Z X Y P := by
  obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hP⟩ := h
  refine ⟨γ, β, hγ, hβ, ?_⟩
  rw [hP]
  have h1 : α = 1 - β - γ := by linarith
  rw [h1]
  module

/-- A point inside the triangle `X Y Z` lies inside the angle at `Y`. -/
lemma insideTriangle_insideAngle_snd {X Y Z P : Plane} (h : InsideTriangle X Y Z P) :
    InsideAngle X Y Z P := by
  obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hP⟩ := h
  refine ⟨α, γ, hα, hγ, ?_⟩
  rw [hP]
  have h1 : β = 1 - α - γ := by linarith
  rw [h1]
  module

/-- A point inside the triangle `X Y Z` lies inside the angle at `Z`. -/
lemma insideTriangle_insideAngle_trd {X Y Z P : Plane} (h : InsideTriangle X Y Z P) :
    InsideAngle X Z Y P := by
  obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hP⟩ := h
  refine ⟨α, β, hα, hβ, ?_⟩
  rw [hP]
  have h1 : γ = 1 - α - β := by linarith
  rw [h1]
  module

/-! ### Independence of the two edge directions of a nondegenerate triangle -/

/-- Three noncollinear points have linearly independent edge directions: a vanishing linear
combination of `X - Y` and `Z - Y` has both coefficients zero. -/
lemma coeffs_eq_zero_of_smul_add_smul_eq_zero {X Y Z : Plane} {c₁ c₂ : ℝ}
    (hXYZ : ¬ Collinear ℝ ({X, Y, Z} : Set Plane))
    (h : c₁ • (X - Y) + c₂ • (Z - Y) = 0) : c₁ = 0 ∧ c₂ = 0 := by
  rcases eq_or_ne c₁ 0 with h₁ | h₁
  · -- the first coefficient vanishes; so does the second, or `Z = Y`
    refine ⟨h₁, ?_⟩
    rw [h₁, zero_smul, zero_add] at h
    by_contra h₂
    apply hXYZ
    have hZY : Z - Y = 0 := (smul_eq_zero.mp h).resolve_left h₂
    have hZ : Z = Y := sub_eq_zero.mp hZY
    rw [hZ]
    simpa using collinear_pair ℝ X Y
  · -- the first coefficient does not vanish: `X` lies on the line through `Y` and `Z`
    exfalso
    have h1' : c₁ • (X - Y) = -(c₂ • (Z - Y)) := eq_neg_iff_add_eq_zero.mpr h
    have hXeq : X - Y = (-(c₂ / c₁)) • (Z - Y) := by
      calc X - Y = c₁⁻¹ • (c₁ • (X - Y)) := (inv_smul_smul₀ h₁ (X - Y)).symm
        _ = c₁⁻¹ • (-(c₂ • (Z - Y))) := by rw [h1']
        _ = (-(c₂ / c₁)) • (Z - Y) := by
              rw [smul_neg, smul_smul]
              have hc : c₁⁻¹ * c₂ = c₂ / c₁ := by field_simp
              rw [hc, neg_smul]
    have hmem : X ∈ line[ℝ, Y, Z] := by
      have hstep := smul_vsub_vadd_mem_affineSpan_pair (-(c₂ / c₁)) Y Z
      have hXv : X -ᵥ Y = (-(c₂ / c₁)) • (Z -ᵥ Y) := hXeq
      have hX' : (-(c₂ / c₁)) • (Z -ᵥ Y) +ᵥ Y = X := by
        rw [← hXv, vsub_vadd]
      rwa [hX'] at hstep
    exact hXYZ (collinear_insert_of_mem_affineSpan_pair hmem)

/-- The deviations of a midpoint, as explicit vector identities. -/
lemma midpoint_sub_left {A B : Plane} {M : Plane} (hM : M = midpoint ℝ A B) :
    M - B = (2 : ℝ)⁻¹ • (A - B) := by
  have h2 : (⅟2 : ℝ) = (2 : ℝ)⁻¹ := invOf_eq_inv 2
  rw [hM, midpoint_eq_smul_add, h2]
  module

lemma midpoint_sub_right {A B : Plane} {M : Plane} (hM : M = midpoint ℝ A B) :
    M - A = (2 : ℝ)⁻¹ • (B - A) := by
  have h2 : (⅟2 : ℝ) = (2 : ℝ)⁻¹ := invOf_eq_inv 2
  rw [hM, midpoint_eq_smul_add, h2]
  module

end Submission.Obl.iso_side_order

/-- **The rays `BK` and `CL` have not yet crossed.**  Under the hypotheses of the isosceles
core, the ray `B L` lies between `B C` and `B K`, and the ray `C K` lies between `C B` and
`C L`. -/
theorem Submission.iso_side_order : ∀ (A B C K L M N : Plane), ¬ Collinear ℝ ({A, B, C} : Set Plane) → M = midpoint ℝ A B → N = midpoint ℝ A C → InsideTriangle B M C K → InsideTriangle B N C L → InsideAngle L B A K → InsideAngle A C K L → EuclideanGeometry.angle K B A = EuclideanGeometry.angle A C L → 2 * dist C L * Real.sin (EuclideanGeometry.angle A B L) = dist A C * Real.sin (EuclideanGeometry.angle K B L) → 2 * dist B K * Real.sin (EuclideanGeometry.angle A C K) = dist A B * Real.sin (EuclideanGeometry.angle L C K) → EuclideanGeometry.angle C B L < EuclideanGeometry.angle C B K ∧ EuclideanGeometry.angle B C K < EuclideanGeometry.angle B C L := by
  intro A B C K L M N hABC hM hN hK hL hKangle hLangle h1 h2 h3
  -- ## The vertices are pairwise different
  have hAB : A ≠ B := ne₁₂_of_not_collinear hABC
  have hAC : A ≠ C := ne₁₃_of_not_collinear hABC
  have hBC : B ≠ C := ne₂₃_of_not_collinear hABC
  have hBA : B ≠ A := hAB.symm
  have hCB : C ≠ B := hBC.symm
  have hCA : C ≠ A := hAC.symm
  -- ## `K` and `L` lie inside the angles at `B` and `C`
  have hKB_CBM : InsideAngle C B M K := Submission.Obl.iso_side_order.insideTriangle_insideAngle_fst hK
  have hKC_BCM : InsideAngle B C M K := Submission.Obl.iso_side_order.insideTriangle_insideAngle_trd hK
  have hLB_CBN : InsideAngle C B N L := Submission.Obl.iso_side_order.insideTriangle_insideAngle_fst hL
  have hLC_BCN : InsideAngle B C N L := Submission.Obl.iso_side_order.insideTriangle_insideAngle_trd hL
  -- the midpoint offsets
  have hMB : M - B = (2 : ℝ)⁻¹ • (A - B) := Submission.Obl.iso_side_order.midpoint_sub_left hM
  have hMC : M - C = (2 : ℝ)⁻¹ • (A - C) + (2 : ℝ)⁻¹ • (B - C) := by
    have h2 : (⅟2 : ℝ) = (2 : ℝ)⁻¹ := invOf_eq_inv 2
    rw [hM, midpoint_eq_smul_add, h2]
    module
  have hNB : N - B = (2 : ℝ)⁻¹ • (A - B) + (2 : ℝ)⁻¹ • (C - B) := by
    have h2 : (⅟2 : ℝ) = (2 : ℝ)⁻¹ := invOf_eq_inv 2
    rw [hN, midpoint_eq_smul_add, h2]
    module
  have hNC : N - C = (2 : ℝ)⁻¹ • (A - C) := by
    have h2 : (⅟2 : ℝ) = (2 : ℝ)⁻¹ := invOf_eq_inv 2
    rw [hN, midpoint_eq_smul_add, h2]
    module
  -- rewrite the inside-angle facts so that their vertex is `B` resp. `C` of `A B C`
  have hK_ABC : InsideAngle A B C K := by
    obtain ⟨s, t, hs, ht, hrep⟩ := hKB_CBM
    refine ⟨t * (2 : ℝ)⁻¹, s, by positivity, hs, ?_⟩
    rw [hrep, hMB]
    module
  have hK_BCA : InsideAngle B C A K := by
    obtain ⟨s, t, hs, ht, hrep⟩ := hKC_BCM
    refine ⟨s + t * (2 : ℝ)⁻¹, t * (2 : ℝ)⁻¹, by positivity, by positivity, ?_⟩
    rw [hrep, hMC]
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
  -- ## The split identities at `B` and at `C`
  have e1 : ∠ A B C = ∠ A B K + ∠ K B C :=
    Submission.Obl.sine_rule_K.angle_eq_add_of_inside hAB hK_ABC
  have e2 : ∠ A B C = ∠ A B L + ∠ L B C :=
    Submission.Obl.sine_rule_K.angle_eq_add_of_inside hAB hL_ABC
  have e4 : ∠ B C A = ∠ B C K + ∠ K C A :=
    Submission.Obl.sine_rule_K.angle_eq_add_of_inside hBC hK_BCA
  have e5 : ∠ B C A = ∠ B C L + ∠ L C A :=
    Submission.Obl.sine_rule_K.angle_eq_add_of_inside hBC hL_BCA
  have e6 : ∠ A C K = ∠ A C L + ∠ L C K :=
    Submission.Obl.sine_rule_K.angle_eq_add_of_inside hAC hLangle
  -- ## Nondegeneracy of `K` against the side `A B` and of `L` against `A C`
  obtain ⟨sK, tK, hsK, htK, hKrep⟩ := hK_ABC
  have hKB : K ≠ B := by
    intro h
    have h0 : sK • (A - B) + tK • (C - B) = 0 := by rw [← hKrep, h]; simp
    have := (Submission.Obl.iso_side_order.coeffs_eq_zero_of_smul_add_smul_eq_zero hABC h0).1
    linarith
  have hncKBA : ¬ Collinear ℝ ({K, B, A} : Set Plane) := by
    intro hcol
    have hmem : K ∈ line[ℝ, B, A] :=
      hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hBA
    rw [← vsub_vadd K B, vadd_left_mem_affineSpan_pair] at hmem
    obtain ⟨r, hr⟩ := hmem
    have hr' : r • (A - B) = K - B := hr
    have h0 : (r - sK) • (A - B) + (-tK) • (C - B) = 0 := by
      rw [sub_smul, hr', hKrep]
      module
    have := (Submission.Obl.iso_side_order.coeffs_eq_zero_of_smul_add_smul_eq_zero hABC h0).2
    linarith
  have hLB : L ≠ B := by
    obtain ⟨s, t, hs, ht, hrep⟩ := hL_ABC
    intro h
    have h0 : s • (A - B) + t • (C - B) = 0 := by rw [← hrep, h]; simp
    have := (Submission.Obl.iso_side_order.coeffs_eq_zero_of_smul_add_smul_eq_zero hABC h0).1
    linarith
  -- `C ≠ L`, using the angle at `C` and the rotated non-collinearity
  have hABC' : ¬ Collinear ℝ ({B, C, A} : Set Plane) := by
    have hset : ({B, C, A} : Set Plane) = {A, B, C} := by
      ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rwa [hset]
  have hCL : C ≠ L := by
    obtain ⟨s, t, hs, ht, hrep⟩ := hL_BCA
    intro h
    have h0 : s • (B - C) + t • (A - C) = 0 := by rw [← hrep, h]; simp
    have := (Submission.Obl.iso_side_order.coeffs_eq_zero_of_smul_add_smul_eq_zero hABC' h0).1
    linarith
  have hBK : B ≠ K := hKB.symm
  -- ## The sine of `x = ∠KBA` is positive
  have hsinx : 0 < Real.sin (∠ K B A) :=
    Real.sin_pos_of_pos_of_lt_pi (angle_pos_of_not_collinear hncKBA)
      (angle_lt_pi_of_not_collinear hncKBA)
  -- ## `∠L B A` splits at `B K`, whence `∠A B L = ∠K B L + ∠K B A`
  have e3 : ∠ L B A = ∠ L B K + ∠ K B A :=
    Submission.Obl.sine_rule_K.angle_eq_add_of_inside hLB hKangle
  have hABL : ∠ A B L = ∠ K B L + ∠ K B A := by
    rw [angle_comm A B L, ← angle_comm L B K]
    exact e3
  -- ## `∠K B L > 0`
  have hz : 0 < ∠ K B L := by
    rcases lt_or_eq_of_le (angle_nonneg K B L) with h | h
    · exact h
    · exfalso
      have h0 : ∠ K B L = 0 := h.symm
      have hq : (0 : ℝ) < dist C L := dist_pos.mpr hCL
      have hsin0 : Real.sin (∠ A B L) = 0 := by
        have h2' := h2
        rw [h0] at h2'
        simp only [Real.sin_zero, mul_zero] at h2'
        nlinarith [h2', hq]
      rw [hABL, h0, zero_add] at hsin0
      exact absurd hsin0 (ne_of_gt hsinx)
  -- ## `∠L C K > 0`
  have hu : 0 < ∠ L C K := by
    rcases lt_or_eq_of_le (angle_nonneg L C K) with h | h
    · exact h
    · exfalso
      have h0 : ∠ L C K = 0 := h.symm
      have hp : (0 : ℝ) < dist B K := dist_pos.mpr hBK
      have hsin0 : Real.sin (∠ A C K) = 0 := by
        have h3' := h3
        rw [h0] at h3'
        simp only [Real.sin_zero, mul_zero] at h3'
        nlinarith [h3', hp]
      rw [e6, h0, add_zero, ← h1] at hsin0
      exact absurd hsin0 (ne_of_gt hsinx)
  -- ## The two orderings
  constructor
  · have e1' : ∠ A B C = ∠ K B A + ∠ C B K := by
      rw [e1, angle_comm A B K, angle_comm K B C]
    have e2' : ∠ A B C = ∠ K B L + ∠ K B A + ∠ C B L := by
      rw [e2, hABL, angle_comm L B C]
    have key : ∠ C B K = ∠ K B L + ∠ C B L := by linarith [e1', e2']
    linarith
  · have e4' : ∠ B C A = ∠ B C K + ∠ A C K := by
      rw [e4, angle_comm K C A]
    have e5' : ∠ B C A = ∠ B C L + ∠ A C L := by
      rw [e5, angle_comm L C A]
    have key : ∠ B C L = ∠ B C K + ∠ L C K := by linarith [e4', e5', e6]
    linarith
