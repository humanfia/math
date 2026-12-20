import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.tangent_points_on_bc`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.tangent_points_on_bc`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/tangent_points_on_bc/`
belong to this obligation.
-/

namespace Submission.Obl.tangent_points_on_bc

/-- Solving the linear equation for the coordinate in the direction `C - B`: the scalar
`u = t - dist B D / dist B C` is forced to `-r ^ 2 / (y * a)`. -/
private lemma keyX (u y a r : ℝ) (ha : 0 < a) (hy : 0 < y) (hr : 0 < r)
    (h : (u + 2 * y * r ^ 2 / ((r ^ 2 + y ^ 2) * a)) *
        (2 * y * r ^ 2 / ((r ^ 2 + y ^ 2) * a)) * a ^ 2 +
      (2 - 2 * y ^ 2 / (r ^ 2 + y ^ 2)) * (1 - 2 * y ^ 2 / (r ^ 2 + y ^ 2)) * r ^ 2 = 0) :
    u = -(r ^ 2 / (y * a)) := by
  have hfac : (u + 2 * y * r ^ 2 / ((r ^ 2 + y ^ 2) * a)) *
        (2 * y * r ^ 2 / ((r ^ 2 + y ^ 2) * a)) * a ^ 2 +
      (2 - 2 * y ^ 2 / (r ^ 2 + y ^ 2)) * (1 - 2 * y ^ 2 / (r ^ 2 + y ^ 2)) * r ^ 2
      = (u + r ^ 2 / (y * a)) * ((2 * y * r ^ 2 / ((r ^ 2 + y ^ 2) * a)) * a ^ 2) := by
    field_simp
    ring
  rw [hfac] at h
  have hK : (2 * y * r ^ 2 / ((r ^ 2 + y ^ 2) * a)) * a ^ 2 ≠ 0 := by positivity
  have h1 : u + r ^ 2 / (y * a) = 0 := by
    rcases mul_eq_zero.mp h with h | h
    · exact h
    · exact absurd h hK
  linear_combination h1

/-- The same linear equation with the sign pattern of the touchpoint `F`. -/
private lemma keyY (u x a r : ℝ) (ha : 0 < a) (hx : 0 < x) (hr : 0 < r)
    (h : (u + -(2 * x * r ^ 2 / ((r ^ 2 + x ^ 2) * a))) *
        (-(2 * x * r ^ 2 / ((r ^ 2 + x ^ 2) * a))) * a ^ 2 +
      (2 - 2 * x ^ 2 / (r ^ 2 + x ^ 2)) * (1 - 2 * x ^ 2 / (r ^ 2 + x ^ 2)) * r ^ 2 = 0) :
    u = r ^ 2 / (x * a) := by
  have hfac : (u + -(2 * x * r ^ 2 / ((r ^ 2 + x ^ 2) * a))) *
        (-(2 * x * r ^ 2 / ((r ^ 2 + x ^ 2) * a))) * a ^ 2 +
      (2 - 2 * x ^ 2 / (r ^ 2 + x ^ 2)) * (1 - 2 * x ^ 2 / (r ^ 2 + x ^ 2)) * r ^ 2
      = (u - r ^ 2 / (x * a)) * ((-(2 * x * r ^ 2 / ((r ^ 2 + x ^ 2) * a))) * a ^ 2) := by
    field_simp
    ring
  rw [hfac] at h
  have hK : (-(2 * x * r ^ 2 / ((r ^ 2 + x ^ 2) * a))) * a ^ 2 ≠ 0 := by
    have h1 : 2 * x * r ^ 2 / ((r ^ 2 + x ^ 2) * a) ≠ 0 := by positivity
    exact mul_ne_zero (neg_ne_zero.mpr h1) (by positivity)
  have h1 : u - r ^ 2 / (x * a) = 0 := by
    rcases mul_eq_zero.mp h with h | h
    · exact h
    · exact absurd h hK
  linear_combination h1

/-- The point `X` on `line B C` whose line in the direction of `A C` is tangent to the
incircle at the antipode of the touchpoint `E` has coordinate `-r ^ 2 / (y * a)` on `C - B`. -/
lemma x_position {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace Pt] [NormedAddTorsor V Pt]
    {B C I D E X : Pt} {ω : EuclideanGeometry.Sphere Pt}
    (hcenter : ω.center = I)
    (hXbc : X ∈ line[ℝ, B, C])
    (hXmem : X ∈ ω.orthRadius (Equiv.pointReflection I E))
    (hperp : inner ℝ (I -ᵥ D) (C -ᵥ B) = 0)
    (hr : 0 < dist I D) (hx : 0 < dist B D) (hy : 0 < dist D C)
    (ha : dist B C = dist B D + dist D C)
    (hB : B -ᵥ D = -(dist B D / dist B C) • (C -ᵥ B))
    (hE : E -ᵥ D = (2 * dist D C * (dist I D) ^ 2 / (((dist I D) ^ 2 + (dist D C) ^ 2) * dist B C)) • (C -ᵥ B) + (2 * (dist D C) ^ 2 / ((dist I D) ^ 2 + (dist D C) ^ 2)) • (I -ᵥ D)) :
    X -ᵥ D = -((dist I D) ^ 2 / ((dist D C) * (dist B C))) • (C -ᵥ B) := by
  set v : V := C -ᵥ B with hv
  set n : V := I -ᵥ D with hn
  have hXbc' : X ∈ line[ℝ, B, C] := hXbc
  rw [← vsub_vadd X B] at hXbc'
  obtain ⟨t, ht⟩ := (vadd_left_mem_affineSpan_pair (k := ℝ)).mp hXbc'
  have ht' : X -ᵥ B = t • v := by rw [← ht, hv]
  have hXD : X -ᵥ D = (t - dist B D / dist B C) • v := by
    rw [← vsub_add_vsub_cancel X B D, ht', hB]
    module
  have hE'I : Equiv.pointReflection I E -ᵥ I = I -ᵥ E := by
    rw [Equiv.pointReflection_apply, vadd_vsub]
  have hIE : I -ᵥ E = -(2 * dist D C * (dist I D) ^ 2 / (((dist I D) ^ 2 + (dist D C) ^ 2) * dist B C)) • v + (1 - 2 * (dist D C) ^ 2 / ((dist I D) ^ 2 + (dist D C) ^ 2)) • n := by
    rw [← vsub_sub_vsub_cancel_right I E D, hn, hE]
    module
  have hE'D : Equiv.pointReflection I E -ᵥ D = -(2 * dist D C * (dist I D) ^ 2 / (((dist I D) ^ 2 + (dist D C) ^ 2) * dist B C)) • v + (2 - 2 * (dist D C) ^ 2 / ((dist I D) ^ 2 + (dist D C) ^ 2)) • n := by
    rw [← vsub_add_vsub_cancel (Equiv.pointReflection I E) I D, hn, hE'I, hIE]
    module
  have hXE' : X -ᵥ Equiv.pointReflection I E = (t - dist B D / dist B C + 2 * dist D C * (dist I D) ^ 2 / (((dist I D) ^ 2 + (dist D C) ^ 2) * dist B C)) • v + (2 * (dist D C) ^ 2 / ((dist I D) ^ 2 + (dist D C) ^ 2) - 2) • n := by
    rw [← vsub_sub_vsub_cancel_right X (Equiv.pointReflection I E) D, hXD, hE'D]
    module
  have hmem := (EuclideanGeometry.Sphere.mem_orthRadius_iff_inner_left).mp hXmem
  rw [hcenter, hE'I, hXE', hIE] at hmem
  have hvv : inner ℝ v v = (dist B C) ^ 2 := by
    rw [hv, inner_self_eq_norm_sq_to_K, ← dist_eq_norm_vsub V C B, dist_comm]
    norm_num
  have hnn : inner ℝ n n = (dist I D) ^ 2 := by
    rw [hn, inner_self_eq_norm_sq_to_K, dist_eq_norm_vsub V I D]
    norm_num
  have hperp' : inner ℝ n v = 0 := by rw [hn, hv]; exact hperp
  have hperp'' : inner ℝ v n = 0 := by rw [real_inner_comm]; exact hperp'
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hperp', hperp'', hvv, hnn, mul_zero, add_zero] at hmem
  have hapos : 0 < dist B C := by rw [ha]; linarith
  have hu : t - dist B D / dist B C = -((dist I D) ^ 2 / ((dist D C) * (dist B C))) := by
    refine keyX (t - dist B D / dist B C) (dist D C) (dist B C) (dist I D) hapos hy hr ?_
    linear_combination -hmem
  rw [hXD, hu]

/-- The symmetric statement for `Y` and the touchpoint `F`. -/
lemma y_position {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace Pt] [NormedAddTorsor V Pt]
    {B C I D F Y : Pt} {ω : EuclideanGeometry.Sphere Pt}
    (hcenter : ω.center = I)
    (hYbc : Y ∈ line[ℝ, B, C])
    (hYmem : Y ∈ ω.orthRadius (Equiv.pointReflection I F))
    (hperp : inner ℝ (I -ᵥ D) (C -ᵥ B) = 0)
    (hr : 0 < dist I D) (hx : 0 < dist B D) (hy : 0 < dist D C)
    (ha : dist B C = dist B D + dist D C)
    (hB : B -ᵥ D = -(dist B D / dist B C) • (C -ᵥ B))
    (hF : F -ᵥ D = -(2 * dist B D * (dist I D) ^ 2 / (((dist I D) ^ 2 + (dist B D) ^ 2) * dist B C)) • (C -ᵥ B) + (2 * (dist B D) ^ 2 / ((dist I D) ^ 2 + (dist B D) ^ 2)) • (I -ᵥ D)) :
    Y -ᵥ D = ((dist I D) ^ 2 / ((dist B D) * (dist B C))) • (C -ᵥ B) := by
  set v : V := C -ᵥ B with hv
  set n : V := I -ᵥ D with hn
  have hYbc' : Y ∈ line[ℝ, B, C] := hYbc
  rw [← vsub_vadd Y B] at hYbc'
  obtain ⟨t, ht⟩ := (vadd_left_mem_affineSpan_pair (k := ℝ)).mp hYbc'
  have ht' : Y -ᵥ B = t • v := by rw [← ht, hv]
  have hYD : Y -ᵥ D = (t - dist B D / dist B C) • v := by
    rw [← vsub_add_vsub_cancel Y B D, ht', hB]
    module
  have hF'I : Equiv.pointReflection I F -ᵥ I = I -ᵥ F := by
    rw [Equiv.pointReflection_apply, vadd_vsub]
  have hIF : I -ᵥ F = -(-(2 * dist B D * (dist I D) ^ 2 / (((dist I D) ^ 2 + (dist B D) ^ 2) * dist B C))) • v + (1 - 2 * (dist B D) ^ 2 / ((dist I D) ^ 2 + (dist B D) ^ 2)) • n := by
    rw [← vsub_sub_vsub_cancel_right I F D, hn, hF]
    module
  have hF'D : Equiv.pointReflection I F -ᵥ D = -(-(2 * dist B D * (dist I D) ^ 2 / (((dist I D) ^ 2 + (dist B D) ^ 2) * dist B C))) • v + (2 - 2 * (dist B D) ^ 2 / ((dist I D) ^ 2 + (dist B D) ^ 2)) • n := by
    rw [← vsub_add_vsub_cancel (Equiv.pointReflection I F) I D, hn, hF'I, hIF]
    module
  have hYF' : Y -ᵥ Equiv.pointReflection I F = (t - dist B D / dist B C + -(2 * dist B D * (dist I D) ^ 2 / (((dist I D) ^ 2 + (dist B D) ^ 2) * dist B C))) • v + (2 * (dist B D) ^ 2 / ((dist I D) ^ 2 + (dist B D) ^ 2) - 2) • n := by
    rw [← vsub_sub_vsub_cancel_right Y (Equiv.pointReflection I F) D, hYD, hF'D]
    module
  have hmem := (EuclideanGeometry.Sphere.mem_orthRadius_iff_inner_left).mp hYmem
  rw [hcenter, hF'I, hYF', hIF] at hmem
  have hvv : inner ℝ v v = (dist B C) ^ 2 := by
    rw [hv, inner_self_eq_norm_sq_to_K, ← dist_eq_norm_vsub V C B, dist_comm]
    norm_num
  have hnn : inner ℝ n n = (dist I D) ^ 2 := by
    rw [hn, inner_self_eq_norm_sq_to_K, dist_eq_norm_vsub V I D]
    norm_num
  have hperp' : inner ℝ n v = 0 := by rw [hn, hv]; exact hperp
  have hperp'' : inner ℝ v n = 0 := by rw [real_inner_comm]; exact hperp'
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hperp', hperp'', hvv, hnn, mul_zero, add_zero] at hmem
  have hapos : 0 < dist B C := by rw [ha]; linarith
  have hu : t - dist B D / dist B C = (dist I D) ^ 2 / ((dist B D) * (dist B C)) := by
    refine keyY (t - dist B D / dist B C) (dist B D) (dist B C) (dist I D) hapos hx hr ?_
    linear_combination -hmem
  rw [hYD, hu]

end Submission.Obl.tangent_points_on_bc

theorem Submission.tangent_points_on_bc : ∀ {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt] [NormedAddTorsor V Pt] [Fact (Module.finrank ℝ V = 2)] (A B C I X Y : Pt) (ω : EuclideanGeometry.Sphere Pt) (T : Affine.Triangle ℝ Pt) (hABC : AffineIndependent ℝ ![A, B, C]), T = (⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ Pt) → T.incenter = I → T.insphere = ω → X ∈ line[ℝ, B, C] → X ≠ C → ω.IsTangent (AffineSubspace.mk' X (line[ℝ, A, C]).direction) → Y ∈ line[ℝ, B, C] → Y ≠ B → ω.IsTangent (AffineSubspace.mk' Y (line[ℝ, A, B]).direction) → AffineSubspace.mk' X (line[ℝ, A, C]).direction = ω.orthRadius (Equiv.pointReflection I (T.touchpoint ∅ 1)) → AffineSubspace.mk' Y (line[ℝ, A, B]).direction = ω.orthRadius (Equiv.pointReflection I (T.touchpoint ∅ 2)) → dist B (T.touchpoint ∅ 0) = dist B (T.touchpoint ∅ 2) ∧ dist C (T.touchpoint ∅ 0) = dist C (T.touchpoint ∅ 1) ∧ dist A (T.touchpoint ∅ 1) = dist A (T.touchpoint ∅ 2) ∧ dist I (T.touchpoint ∅ 0) = dist I (T.touchpoint ∅ 1) ∧ dist I (T.touchpoint ∅ 1) = dist I (T.touchpoint ∅ 2) ∧ 0 < dist I (T.touchpoint ∅ 0) ∧ 0 < dist B (T.touchpoint ∅ 0) ∧ 0 < dist (T.touchpoint ∅ 0) C ∧ inner ℝ (I -ᵥ (T.touchpoint ∅ 0)) (C -ᵥ B) = 0 ∧ dist B C = dist B (T.touchpoint ∅ 0) + dist (T.touchpoint ∅ 0) C ∧ B -ᵥ (T.touchpoint ∅ 0) = -(dist B (T.touchpoint ∅ 0) / dist B C) • (C -ᵥ B) ∧ C -ᵥ (T.touchpoint ∅ 0) = (dist (T.touchpoint ∅ 0) C / dist B C) • (C -ᵥ B) ∧ (T.touchpoint ∅ 1) -ᵥ (T.touchpoint ∅ 0) = (2 * (dist (T.touchpoint ∅ 0) C) * (dist I (T.touchpoint ∅ 0))^2 / (((dist I (T.touchpoint ∅ 0))^2 + (dist (T.touchpoint ∅ 0) C)^2) * (dist B C))) • (C -ᵥ B) + (2 * (dist (T.touchpoint ∅ 0) C)^2 / ((dist I (T.touchpoint ∅ 0))^2 + (dist (T.touchpoint ∅ 0) C)^2)) • (I -ᵥ (T.touchpoint ∅ 0)) ∧ (T.touchpoint ∅ 2) -ᵥ (T.touchpoint ∅ 0) = -(2 * (dist B (T.touchpoint ∅ 0)) * (dist I (T.touchpoint ∅ 0))^2 / (((dist I (T.touchpoint ∅ 0))^2 + (dist B (T.touchpoint ∅ 0))^2) * (dist B C))) • (C -ᵥ B) + (2 * (dist B (T.touchpoint ∅ 0))^2 / ((dist I (T.touchpoint ∅ 0))^2 + (dist B (T.touchpoint ∅ 0))^2)) • (I -ᵥ (T.touchpoint ∅ 0)) → X -ᵥ (T.touchpoint ∅ 0) = -((dist I (T.touchpoint ∅ 0))^2 / ((dist (T.touchpoint ∅ 0) C) * (dist B C))) • (C -ᵥ B) ∧ Y -ᵥ (T.touchpoint ∅ 0) = ((dist I (T.touchpoint ∅ 0))^2 / ((dist B (T.touchpoint ∅ 0)) * (dist B C))) • (C -ᵥ B) := by
  intro V Pt _ _ _ _ _ A B C I X Y ω T hABC hT hI hω hXbc hXne hXtang hYbc hYne hYtang hXeq hYeq hAll
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hAll
  set D : Pt := T.touchpoint ∅ 0 with hD
  set E : Pt := T.touchpoint ∅ 1 with hE
  set F : Pt := T.touchpoint ∅ 2 with hF
  have hcenter : ω.center = I := by
    rw [← hω]
    simp [hI]
  have hXmem : X ∈ ω.orthRadius (Equiv.pointReflection I E) := by
    rw [← hXeq]
    exact AffineSubspace.self_mem_mk' X _
  have hYmem : Y ∈ ω.orthRadius (Equiv.pointReflection I F) := by
    rw [← hYeq]
    exact AffineSubspace.self_mem_mk' Y _
  constructor
  · exact Submission.Obl.tangent_points_on_bc.x_position hcenter hXbc hXmem h9 h6 h7 h8 h10 h11 h13
  · exact Submission.Obl.tangent_points_on_bc.y_position hcenter hYbc hYmem h9 h6 h7 h8 h10 h11 h14
