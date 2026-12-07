import Mathlib
import ChallengeDeps
import Submission.Obl.iso_angle_conv
import Submission.Obl.iso_side_order
set_option linter.unusedVariables false

/-!
# `Submission.lensN_any_angle`

In the nondegenerate case `Y ≠ N`: `A, N, Y` are not collinear, and the angle at `N` in the
triangle `A N Y` equals `∠ K B L`.

`N` is the midpoint of `A C`, so `A - N = -(C - N)`; and `N`, `L`, `Y` are collinear with
`dist L Y = dist L N + dist N Y`, so (as `Y ≠ N`) the ray `N Y` is opposite to `N L`.  Hence
`∠ A N Y = ∠ C N L = ∠ L N C = ∠ K B L` (vertical angles, then the hypothesis `h2`).

For the non-collinearity: if `A, N, Y` were collinear then `∠ A N Y` would be `0` or `π`; but
`∠ K B L` is neither, because `K` and `L` have barycentric coordinates in the basis
`(A - B, C - B)` with both `A`- and `C`-coefficients positive, and `K` lying strictly inside
the angle `L B A` forces the two coefficient pairs to be non-proportional.
-/

open EuclideanGeometry
open scoped EuclideanGeometry

namespace Submission.Obl.lensN_any_angle

/-- The angle `∠ K B L` is neither `0` nor `π`, from the configuration: `K` lies inside the
triangle `B M C`, `L` inside `B N C`, and `K` lies strictly inside the angle `L B A`.

Indeed both `K` and `L` have explicit barycentric coordinates with respect to `A, B, C`; in the
basis `(A - B, C - B)` write `K - B = aK • (A - B) + cK • (C - B)` and
`L - B = aL • (A - B) + cL • (C - B)` with `aK, cK, aL, cL > 0`.  If the two were
proportional, `aK * cL - cK * aL` would vanish; but the inside-angle relation
`K - B = s • (L - B) + t • (A - B)` (`s, t > 0`) gives `aK = s * aL + t` and `cK = s * cL`,
hence `aK * cL - cK * aL = t * cL > 0`. -/
lemma KBL_ne_zero_ne_pi {A B C K L M N : Plane}
    (hABC : ¬ Collinear ℝ ({A, B, C} : Set Plane))
    (hM : M = midpoint ℝ A B) (hN : N = midpoint ℝ A C)
    (hK : InsideTriangle B M C K) (hL : InsideTriangle B N C L)
    (hIK : InsideAngle L B A K) :
    EuclideanGeometry.angle K B L ≠ 0 ∧ EuclideanGeometry.angle K B L ≠ Real.pi := by
  obtain ⟨aK, bK, cK, haK, hbK, hcK, hsumK, hKrepr⟩ :=
    Submission.Obl.iso_angle_conv.insideTriangle_of_inside_midpoint hM hK
  obtain ⟨aL, bL, cL, haL, hbL, hcL, hsumL, hLrepr⟩ :=
    Submission.Obl.iso_angle_conv.insideTriangle_of_inside_midpoint_right hN hL
  have hKmB : K - B = aK • (A - B) + cK • (C - B) := by
    have hb : bK = 1 - aK - cK := by linarith
    calc K - B = (aK • A + bK • B + cK • C) - B := by rw [hKrepr]
      _ = aK • (A - B) + cK • (C - B) := by rw [hb]; module
  have hLmB : L - B = aL • (A - B) + cL • (C - B) := by
    have hb : bL = 1 - aL - cL := by linarith
    calc L - B = (aL • A + bL • B + cL • C) - B := by rw [hLrepr]
      _ = aL • (A - B) + cL • (C - B) := by rw [hb]; module
  -- the coefficient gap forced by `K` inside the angle `L B A`
  obtain ⟨s, t, hs, ht, hrel⟩ := hIK
  have hzero : (aK • (A - B) + cK • (C - B)) -
      (s • (aL • (A - B) + cL • (C - B)) + t • (A - B)) = 0 := by
    rw [← hKmB, ← hLmB, ← hrel]
    abel
  have hdiff : (aK - s * aL - t) • (A - B) + (cK - s * cL) • (C - B) = 0 := by
    rw [← hzero]
    module
  have hind := Submission.Obl.iso_side_order.coeffs_eq_zero_of_smul_add_smul_eq_zero hABC hdiff
  have haeq : aK = s * aL + t := by linarith [hind.1]
  have hceq : cK = s * cL := by linarith [hind.2]
  have hpos : 0 < aK * cL - cK * aL := by
    have : aK * cL - cK * aL = t * cL := by rw [haeq, hceq]; ring
    rw [this]
    exact mul_pos ht hcL
  -- no real `r` makes the two difference vectors proportional
  have hno : ∀ r : ℝ, L - B = r • (K - B) → False := by
    intro r hr
    have hEq : aL • (A - B) + cL • (C - B) = r • (aK • (A - B) + cK • (C - B)) := by
      rw [← hLmB, ← hKmB, hr]
    have hzero' : (aL • (A - B) + cL • (C - B)) -
        r • (aK • (A - B) + cK • (C - B)) = 0 := by rw [hEq]; abel
    have hdiff' : (aL - r * aK) • (A - B) + (cL - r * cK) • (C - B) = 0 := by
      rw [← hzero']
      module
    have hind' := Submission.Obl.iso_side_order.coeffs_eq_zero_of_smul_add_smul_eq_zero hABC hdiff'
    have h1 : aL = r * aK := by linarith [hind'.1]
    have h2 : cL = r * cK := by linarith [hind'.2]
    have hzero_prod : aK * cL - cK * aL = 0 := by rw [h1, h2]; ring
    linarith
  refine ⟨?_, ?_⟩
  · intro h0
    have h0' : InnerProductGeometry.angle (K - B) (L - B) = 0 := by
      simpa only [EuclideanGeometry.angle, vsub_eq_sub] using h0
    obtain ⟨-, r, -, hr⟩ := InnerProductGeometry.angle_eq_zero_iff.mp h0'
    exact hno r hr
  · intro hpi
    have hpi' : InnerProductGeometry.angle (K - B) (L - B) = Real.pi := by
      simpa only [EuclideanGeometry.angle, vsub_eq_sub] using hpi
    obtain ⟨-, r, -, hr⟩ := InnerProductGeometry.angle_eq_pi_iff.mp hpi'
    exact hno r hr

/-- The same bound in the form `0 < ∠ K B L < π`. -/
lemma KBL_pos_lt_pi {A B C K L M N : Plane}
    (hABC : ¬ Collinear ℝ ({A, B, C} : Set Plane))
    (hM : M = midpoint ℝ A B) (hN : N = midpoint ℝ A C)
    (hK : InsideTriangle B M C K) (hL : InsideTriangle B N C L)
    (hIK : InsideAngle L B A K) :
    0 < EuclideanGeometry.angle K B L ∧ EuclideanGeometry.angle K B L < Real.pi := by
  have h := KBL_ne_zero_ne_pi hABC hM hN hK hL hIK
  exact ⟨lt_of_le_of_ne (angle_nonneg K B L) (Ne.symm h.1),
    lt_of_le_of_ne (angle_le_pi K B L) h.2⟩

end Submission.Obl.lensN_any_angle

theorem Submission.lensN_any_angle : ∀ (A B C K L O M N Y : Plane), ¬ Collinear ℝ ({A, B, C} : Set Plane) → M = midpoint ℝ A B → N = midpoint ℝ A C → InsideTriangle B M C K → InsideTriangle B N C L → InsideAngle L B A K → InsideAngle A C K L → EuclideanGeometry.angle K B A = EuclideanGeometry.angle A C L → IsCircumcentre A K L O → dist A B ≠ dist A C → 2 * dist C L * Real.sin (EuclideanGeometry.angle A B L) = dist A C * Real.sin (EuclideanGeometry.angle K B L) → 2 * dist B K * Real.sin (EuclideanGeometry.angle A C K) = dist A B * Real.sin (EuclideanGeometry.angle L C K) → dist O Y = dist O A → Y ≠ L → Collinear ℝ ({N, L, Y} : Set Plane) → dist L Y = dist L N + dist N Y → EuclideanGeometry.angle K B L = EuclideanGeometry.angle L N C → ¬ Collinear ℝ ({A, K, L} : Set Plane) → EuclideanGeometry.angle A Y L = Real.pi - EuclideanGeometry.angle A K L → Y ≠ N → ¬ Collinear ℝ ({A, N, Y} : Set Plane) ∧ EuclideanGeometry.angle A N Y = EuclideanGeometry.angle K B L := by
  intro A B C K L O M N Y hABC hM hN hK hL hIK hIL hAng hO hABne hsinL hsinK hOY hYL hYcol hYord h2 hKL hchi hYN
  have hAC : A ≠ C := ne₁₃_of_not_collinear hABC
  -- `N ≠ L`
  have hset : ({B, N, C} : Set Plane) = {N, C, B} := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hBNC : ¬ Collinear ℝ ({B, N, C} : Set Plane) := by
    rw [hset]
    exact Submission.Obl.iso_angle_conv.not_collinear_NCB hABC hN
  have hBNL : ¬ Collinear ℝ ({B, N, L} : Set Plane) := by
    obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hP⟩ := hL
    exact Submission.Obl.iso_angle_conv.not_collinear_of_affine_comb hBNC hsum hγ.ne' hP
  have hLN : L ≠ N := (ne₂₃_of_not_collinear hBNL).symm
  -- `∠ L N Y = π` from the distance equality (`N` lies on the segment `L Y`)
  have hLNY : EuclideanGeometry.angle L N Y = Real.pi :=
    (dist_eq_add_dist_iff_angle_eq_pi hLN hYN).mp (by rw [dist_comm Y N]; exact hYord)
  -- `∠ A N C = π` since `N` is the midpoint of `A C`
  have hANC : EuclideanGeometry.angle A N C = Real.pi := by
    have hs : Sbtw ℝ A N C := by
      rw [hN]
      exact sbtw_midpoint_of_ne ℝ hAC
    exact hs.angle₁₂₃_eq_pi
  -- vertical angles, then the hypothesis `∠ K B L = ∠ L N C`
  have hvert : EuclideanGeometry.angle A N Y = EuclideanGeometry.angle C N L :=
    angle_eq_angle_of_angle_eq_pi_of_angle_eq_pi hANC ((angle_comm Y N L).trans hLNY)
  have hANY : EuclideanGeometry.angle A N Y = EuclideanGeometry.angle K B L := by
    rw [hvert, angle_comm C N L]
    exact h2.symm
  -- `∠ K B L` is neither `0` nor `π`
  have hKBL := Submission.Obl.lensN_any_angle.KBL_ne_zero_ne_pi hABC hM hN hK hL hIK
  have hANY0 : EuclideanGeometry.angle A N Y ≠ 0 := by rw [hANY]; exact hKBL.1
  have hANYpi : EuclideanGeometry.angle A N Y ≠ Real.pi := by rw [hANY]; exact hKBL.2
  have hAN : A ≠ N := by
    intro h
    apply hAC
    have h' : midpoint ℝ A C = A := by rw [← hN]; exact h.symm
    exact (midpoint_eq_left_iff ℝ).mp h'
  refine ⟨?_, hANY⟩
  intro hcol
  rcases collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi.mp hcol with h | h | h | h
  · exact hAN h
  · exact hYN h
  · exact hANY0 h
  · exact hANYpi h
