import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.bisector_foot_position`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.bisector_foot_position`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/bisector_foot_position/`
belong to this obligation.
-/

open scoped EuclideanGeometry RealInnerProductSpace Real
open EuclideanGeometry

namespace Submission.Obl.bisector_foot_position

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace Pt] [NormedAddTorsor V Pt]

/-- The algebraic identity behind `dist Q E = dist Q F`: with
`a = x + y`, the two squared distances of the bisector foot to the touchpoints
`E` and `F` agree. -/
private lemma scalar_identity (x y r a : ℝ) (hx : 0 < x) (hy : 0 < y) (hr : 0 < r)
    (ha : a = x + y) :
    (r^2 * (y - x) / ((x*y + r^2) * a) - 2*y*r^2 / ((r^2 + y^2) * a))^2 * a^2
      + (2*y^2 / (r^2 + y^2))^2 * r^2
    = (r^2 * (y - x) / ((x*y + r^2) * a) + 2*x*r^2 / ((r^2 + x^2) * a))^2 * a^2
      + (2*x^2 / (r^2 + x^2))^2 * r^2 := by
  subst ha
  have h1 : x*y + r^2 ≠ 0 := by positivity
  have h2 : r^2 + y^2 ≠ 0 := by positivity
  have h3 : r^2 + x^2 ≠ 0 := by positivity
  have h4 : x + y ≠ 0 := by positivity
  field_simp
  ring

/-- Squared norm of a difference of two scaled orthogonal vectors. -/
private lemma norm_sq_smul_sub_smul {v n : V} {A B a r : ℝ}
    (hvn : inner ℝ v n = 0) (hv : ‖v‖ = a) (hn : ‖n‖ = r) :
    ‖A • v - B • n‖ ^ 2 = A ^ 2 * a ^ 2 + B ^ 2 * r ^ 2 := by
  rw [pow_two, norm_sub_sq_eq_norm_sq_add_norm_sq_real (x := A • v) (y := B • n)
      (by rw [real_inner_smul_left, real_inner_smul_right, hvn, mul_zero, mul_zero]),
    ← pow_two, ← pow_two]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hv, hn]

end Submission.Obl.bisector_foot_position

open Submission.Obl.bisector_foot_position

theorem Submission.bisector_foot_position : ∀ {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt] [NormedAddTorsor V Pt] [Fact (Module.finrank ℝ V = 2)] (A B C I X Y : Pt) (ω : EuclideanGeometry.Sphere Pt) (T : Affine.Triangle ℝ Pt) (hABC : AffineIndependent ℝ ![A, B, C]), T = (⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ Pt) → T.incenter = I → T.insphere = ω → X ∈ line[ℝ, B, C] → X ≠ C → ω.IsTangent (AffineSubspace.mk' X (line[ℝ, A, C]).direction) → Y ∈ line[ℝ, B, C] → Y ≠ B → ω.IsTangent (AffineSubspace.mk' Y (line[ℝ, A, B]).direction) → dist B (T.touchpoint ∅ 0) = dist B (T.touchpoint ∅ 2) ∧ dist C (T.touchpoint ∅ 0) = dist C (T.touchpoint ∅ 1) ∧ dist A (T.touchpoint ∅ 1) = dist A (T.touchpoint ∅ 2) ∧ dist I (T.touchpoint ∅ 0) = dist I (T.touchpoint ∅ 1) ∧ dist I (T.touchpoint ∅ 1) = dist I (T.touchpoint ∅ 2) ∧ 0 < dist I (T.touchpoint ∅ 0) ∧ 0 < dist B (T.touchpoint ∅ 0) ∧ 0 < dist (T.touchpoint ∅ 0) C ∧ inner ℝ (I -ᵥ (T.touchpoint ∅ 0)) (C -ᵥ B) = 0 ∧ dist B C = dist B (T.touchpoint ∅ 0) + dist (T.touchpoint ∅ 0) C ∧ B -ᵥ (T.touchpoint ∅ 0) = -(dist B (T.touchpoint ∅ 0) / dist B C) • (C -ᵥ B) ∧ C -ᵥ (T.touchpoint ∅ 0) = (dist (T.touchpoint ∅ 0) C / dist B C) • (C -ᵥ B) ∧ (T.touchpoint ∅ 1) -ᵥ (T.touchpoint ∅ 0) = (2 * (dist (T.touchpoint ∅ 0) C) * (dist I (T.touchpoint ∅ 0))^2 / (((dist I (T.touchpoint ∅ 0))^2 + (dist (T.touchpoint ∅ 0) C)^2) * (dist B C))) • (C -ᵥ B) + (2 * (dist (T.touchpoint ∅ 0) C)^2 / ((dist I (T.touchpoint ∅ 0))^2 + (dist (T.touchpoint ∅ 0) C)^2)) • (I -ᵥ (T.touchpoint ∅ 0)) ∧ (T.touchpoint ∅ 2) -ᵥ (T.touchpoint ∅ 0) = -(2 * (dist B (T.touchpoint ∅ 0)) * (dist I (T.touchpoint ∅ 0))^2 / (((dist I (T.touchpoint ∅ 0))^2 + (dist B (T.touchpoint ∅ 0))^2) * (dist B C))) • (C -ᵥ B) + (2 * (dist B (T.touchpoint ∅ 0))^2 / ((dist I (T.touchpoint ∅ 0))^2 + (dist B (T.touchpoint ∅ 0))^2)) • (I -ᵥ (T.touchpoint ∅ 0)) → ∃ Q : Pt, Q ∈ line[ℝ, B, C] ∧ Q ∈ line[ℝ, A, I] ∧ Q -ᵥ (T.touchpoint ∅ 0) = ((dist I (T.touchpoint ∅ 0))^2 * ((dist (T.touchpoint ∅ 0) C) - (dist B (T.touchpoint ∅ 0))) / (((dist B (T.touchpoint ∅ 0)) * (dist (T.touchpoint ∅ 0) C) + (dist I (T.touchpoint ∅ 0))^2) * (dist B C))) • (C -ᵥ B) := by
  intro V Pt hV hV' hPt hPt' hfin A B C I X Y ω T hABC hT hI hω hXmem hXne hXt hYmem hYne hYt hconj
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hconj
  -- abbreviations
  set D : Pt := T.touchpoint ∅ 0 with hD
  set E : Pt := T.touchpoint ∅ 1 with hE
  set F : Pt := T.touchpoint ∅ 2 with hF
  set x : ℝ := dist B D with hx
  set y : ℝ := dist D C with hy
  set r : ℝ := dist I D with hr
  set a : ℝ := dist B C with ha
  set v : V := C -ᵥ B with hv
  set n : V := I -ᵥ D with hn
  set c : ℝ := r ^ 2 * (y - x) / ((x * y + r ^ 2) * a) with hc
  set αE : ℝ := 2 * y * r ^ 2 / ((r ^ 2 + y ^ 2) * a) with hαE
  set βE : ℝ := 2 * y ^ 2 / (r ^ 2 + y ^ 2) with hβE
  set αF : ℝ := 2 * x * r ^ 2 / ((r ^ 2 + x ^ 2) * a) with hαF
  set βF : ℝ := 2 * x ^ 2 / (r ^ 2 + x ^ 2) with hβF
  -- basic positivity
  have hxpos : 0 < x := h7
  have hypos : 0 < y := h8
  have hrpos : 0 < r := h6
  have hapos : 0 < a := by rw [h10]; positivity
  have hx_ne : x ≠ 0 := ne_of_gt hxpos
  have hy_ne : y ≠ 0 := ne_of_gt hypos
  have hr_ne : r ≠ 0 := ne_of_gt hrpos
  have ha_ne : a ≠ 0 := ne_of_gt hapos
  have hαEpos : 0 < αE := by rw [hαE]; positivity
  have hαFpos : 0 < αF := by rw [hαF]; positivity
  have hv_norm : ‖v‖ = a := by
    rw [hv, ha]
    exact (dist_eq_norm_vsub' V B C).symm
  have hn_norm : ‖n‖ = r := by
    rw [hn, hr]
    exact (dist_eq_norm_vsub V I D).symm
  have hvn : inner ℝ v n = 0 := by
    rw [hv, hn, real_inner_comm]
    exact h9
  -- `D` lies on line `BC`, expressed relative to `B`
  have hDB : D -ᵥ B = (x / a) • v := by
    rw [← neg_vsub_eq_vsub_rev B D, h11]
    simp
  refine ⟨c • v +ᵥ D, ?_, ?_, ?_⟩
  · -- `Q ∈ line BC`
    have hQeq : c • v +ᵥ D = ((c + x / a) • v) +ᵥ B := by
      rw [show D = ((x / a) • v) +ᵥ B by rw [← vsub_vadd D B, hDB]]
      rw [← vadd_assoc]
      change (c • v + (x / a) • v) +ᵥ B = (c + x / a) • v +ᵥ B
      rw [add_smul]
    rw [hQeq, vadd_left_mem_affineSpan_pair]
    exact ⟨c + x / a, by rw [← hv]⟩
  · -- `Q ∈ line AI`
    have hAperp : A ∈ AffineSubspace.perpBisector E F := by
      rw [AffineSubspace.mem_perpBisector_iff_dist_eq]
      exact h3
    have hIperp : I ∈ AffineSubspace.perpBisector E F := by
      rw [AffineSubspace.mem_perpBisector_iff_dist_eq]
      exact h5
    have hQperp : c • v +ᵥ D ∈ AffineSubspace.perpBisector E F := by
      rw [AffineSubspace.mem_perpBisector_iff_dist_eq]
      have hQE : (c • v +ᵥ D) -ᵥ E = (c - αE) • v - βE • n := by
        rw [← vsub_sub_vsub_cancel_right (c • v +ᵥ D) E D, vadd_vsub, h13, sub_smul]
        abel
      have hQF : (c • v +ᵥ D) -ᵥ F = (c + αF) • v - βF • n := by
        rw [← vsub_sub_vsub_cancel_right (c • v +ᵥ D) F D, vadd_vsub, h14, neg_smul, add_smul]
        abel
      have hQEsq : dist (c • v +ᵥ D) E ^ 2 = (c - αE) ^ 2 * a ^ 2 + βE ^ 2 * r ^ 2 := by
        rw [dist_eq_norm_vsub V, hQE, norm_sq_smul_sub_smul hvn hv_norm hn_norm]
      have hQFsq : dist (c • v +ᵥ D) F ^ 2 = (c + αF) ^ 2 * a ^ 2 + βF ^ 2 * r ^ 2 := by
        rw [dist_eq_norm_vsub V, hQF, norm_sq_smul_sub_smul hvn hv_norm hn_norm]
      have hscalar : (c - αE) ^ 2 * a ^ 2 + βE ^ 2 * r ^ 2
          = (c + αF) ^ 2 * a ^ 2 + βF ^ 2 * r ^ 2 := by
        rw [hc, hαE, hβE, hαF, hβF]
        exact scalar_identity x y r a hxpos hypos hrpos h10
      have hsq : dist (c • v +ᵥ D) E ^ 2 = dist (c • v +ᵥ D) F ^ 2 := by
        rw [hQEsq, hQFsq, hscalar]
      exact (sq_eq_sq₀ (dist_nonneg) (dist_nonneg)).mp hsq
    -- `A ≠ I`
    have hIA : I -ᵥ A ≠ 0 := by
      have hne : I ≠ A := by
        have hTpoints : T.points 0 = A := by rw [hT]; rfl
        have hne' : T.incenter ≠ T.points 0 := Affine.Simplex.incenter_ne_point T 0
        rwa [hI, hTpoints] at hne'
      intro hzero
      exact hne (vsub_eq_zero_iff_eq.mp hzero)
    -- `E ≠ F`
    have hEF : E ≠ F := by
      intro hEF'
      have heq : αE • v + βE • n = (-αF) • v + βF • n := by
        rw [hEF'] at h13
        exact h13.symm.trans h14
      have hinner := congrArg (fun w : V => inner ℝ v w) heq
      simp only [inner_add_right, real_inner_smul_right, hvn, mul_zero, add_zero,
        real_inner_self_eq_norm_sq] at hinner
      have hinner' : (αE + αF) * ‖v‖ ^ 2 = 0 := by linarith [hinner]
      have hzero : (αE + αF) * a ^ 2 = 0 := by
        rw [← hv_norm]
        exact hinner'
      have hpos : 0 < (αE + αF) * a ^ 2 := by positivity
      linarith
    have hFneE : F -ᵥ E ≠ 0 := by
      intro hzero
      exact hEF (vsub_eq_zero_iff_eq.mp hzero).symm
    have hdirA : I -ᵥ A ∈ (AffineSubspace.perpBisector E F).direction :=
      AffineSubspace.vsub_mem_direction hIperp hAperp
    have hdirQ : ((c • v +ᵥ D) -ᵥ A) ∈ (AffineSubspace.perpBisector E F).direction :=
      AffineSubspace.vsub_mem_direction hQperp hAperp
    rw [AffineSubspace.direction_perpBisector] at hdirA hdirQ
    have hIAorth : inner ℝ (F -ᵥ E) (I -ᵥ A) = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp hdirA
    have hQAorth : inner ℝ (F -ᵥ E) ((c • v +ᵥ D) -ᵥ A) = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp hdirQ
    have hspan : ((c • v +ᵥ D) -ᵥ A) ∈ ℝ ∙ (I -ᵥ A) :=
      Submodule.mem_span_singleton_of_inner_eq_zero_of_inner_eq_zero hFneE hIA hQAorth hIAorth
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hspan
    have hmem : (((c • v +ᵥ D) -ᵥ A) +ᵥ A) ∈ line[ℝ, A, I] := by
      rw [vadd_left_mem_affineSpan_pair]
      exact ⟨t, ht⟩
    simpa using hmem
  · -- the explicit position of `Q`
    simp
