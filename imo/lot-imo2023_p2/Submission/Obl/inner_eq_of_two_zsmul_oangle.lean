import Mathlib
import ChallengeDeps
import Submission.Obl.tangent_of_power
set_option linter.unusedVariables false

/-!
# `Submission.inner_eq_of_two_zsmul_oangle`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.inner_eq_of_two_zsmul_oangle`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/inner_eq_of_two_zsmul_oangle/`
belong to this obligation.
-/

open scoped EuclideanGeometry RealInnerProductSpace Real

theorem Submission.inner_eq_of_two_zsmul_oangle : ∀ (V : Type*) (Pt : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt] [NormedAddTorsor V Pt] [Fact (Module.finrank ℝ V = 2)] [Module.Oriented ℝ V (Fin 2)] (A B D Y : Pt), ¬ Collinear ℝ ({A, B, D} : Set Pt) → Y ∈ line[ℝ, B, D] → (2 : ℤ) • EuclideanGeometry.oangle Y A B = (2 : ℤ) • EuclideanGeometry.oangle A D B → inner ℝ (Y -ᵥ B) (Y -ᵥ D) = inner ℝ (Y -ᵥ A) (Y -ᵥ A) := by
  intro V Pt _ _ _ _ _ _ A B D Y hnc hY hangle
  -- The three points `A`, `B`, `D` are affinely independent, and form a triangle whose
  -- circumsphere is the circle through them.
  have h_ind : AffineIndependent ℝ ![A, B, D] :=
    affineIndependent_iff_not_collinear_set.mpr hnc
  have hAB : A ≠ B := by
    simpa using h_ind.injective.ne (by decide : (0 : Fin 3) ≠ 1)
  have hAD : A ≠ D := by
    simpa using h_ind.injective.ne (by decide : (0 : Fin 3) ≠ 2)
  have hBD : B ≠ D := by
    simpa using h_ind.injective.ne (by decide : (1 : Fin 3) ≠ 2)
  let t : Affine.Triangle ℝ Pt := ⟨![A, B, D], h_ind⟩
  have hAmem : A ∈ t.circumsphere := by
    have h := t.mem_circumsphere (0 : Fin 3)
    simpa [t] using h
  have hBmem : B ∈ t.circumsphere := by
    have h := t.mem_circumsphere (1 : Fin 3)
    simpa [t] using h
  have hDmem : D ∈ t.circumsphere := by
    have h := t.mem_circumsphere (2 : Fin 3)
    simpa [t] using h
  -- `Y` is not `A`, else `A`, `B`, `D` would be collinear.
  have hYA : Y ≠ A := by
    intro h
    exact hnc (h ▸ collinear_insert_of_mem_affineSpan_pair hY)
  -- The circumcenter is not `A`, else the circle has radius zero and `A = B`.
  have hOA : t.circumsphere.center ≠ A := by
    intro h
    have h1 : dist A t.circumsphere.center = t.circumsphere.radius :=
      EuclideanGeometry.mem_sphere.mp hAmem
    have h2 : dist B t.circumsphere.center = t.circumsphere.radius :=
      EuclideanGeometry.mem_sphere.mp hBmem
    rw [h, dist_self] at h1
    rw [h, ← h1] at h2
    exact hAB (dist_eq_zero.mp h2).symm
  -- Inscribed angle theorem: the angle at the centre is twice the angle at the circumference.
  have h1 : ∡ A t.circumsphere.center B = (2 : ℤ) • ∡ A D B :=
    EuclideanGeometry.Sphere.oangle_center_eq_two_zsmul_oangle hAmem hDmem hBmem hAD.symm hBD.symm
  -- The triangle `AOB` is isosceles with apex `O`, so twice the base angle is `π` minus the apex.
  have h2 : ∡ A t.circumsphere.center B = π - (2 : ℤ) • ∡ B A t.circumsphere.center :=
    EuclideanGeometry.Sphere.oangle_eq_pi_sub_two_zsmul_oangle_center_right hAmem hBmem hAB
  -- Twice the angle at `A` between `AY` and `AB` is therefore `π` minus twice `∡BAO`.
  have h3 : (2 : ℤ) • ∡ Y A B = π - (2 : ℤ) • ∡ B A t.circumsphere.center := by
    rw [hangle, ← h1, h2]
  -- Oriented angles at `A` add up.
  have h4 : ∡ Y A B + ∡ B A t.circumsphere.center = ∡ Y A t.circumsphere.center :=
    EuclideanGeometry.oangle_add hYA hAB.symm hOA
  -- Hence twice `∡YAO` is `π`, i.e. `AY` is perpendicular to the radius `AO`.
  have h5 : (2 : ℤ) • ∡ Y A t.circumsphere.center = π := by
    rw [← h4, smul_add, h3]
    abel
  have h6 : |(∡ Y A t.circumsphere.center).toReal| = Real.pi / 2 := by
    rw [Real.Angle.abs_toReal_eq_pi_div_two_iff]
    exact Real.Angle.two_zsmul_eq_pi_iff.mp h5
  have h7 : ∠ Y A t.circumsphere.center = Real.pi / 2 := by
    rw [EuclideanGeometry.angle_eq_abs_oangle_toReal hYA hOA]
    exact h6
  -- Therefore the line `AY` is tangent to the circumcircle at `A`.
  have htan : t.circumsphere.IsTangentAt A line[ℝ, A, Y] :=
    EuclideanGeometry.Sphere.IsTangentAt_of_angle_eq_pi_div_two h7 hAmem
  -- Power of the point `Y`: it equals both `YA ^ 2` (tangent) and `(Y - B) * (Y - D)`.
  have hpow : t.circumsphere.power Y = dist Y A ^ 2 := by
    have h := htan.dist_sq_eq_of_mem (p := A) (q := Y) (as := line[ℝ, A, Y])
      (right_mem_affineSpan_pair ℝ A Y)
    rw [EuclideanGeometry.Sphere.power]
    linarith
  have hpower : inner ℝ (Y -ᵥ B) (Y -ᵥ D) = t.circumsphere.power Y := by
    rw [EuclideanGeometry.Sphere.power]
    exact Submission.Obl.tangent_of_power.inner_vsub_vsub_eq_dist_sq_sub_radius_sq hBmem hDmem hY
  rw [hpower, hpow, real_inner_self_eq_norm_sq, dist_eq_norm_vsub V Y A]
