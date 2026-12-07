import Mathlib

open Set Metric
open scoped ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

noncomputable local instance QuadraticEstimate_local_1 : NormedAddCommGroup (E →L[ℝ] F) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance QuadraticEstimate_local_2 : NormedSpace ℝ (E →L[ℝ] F) :=
  ContinuousLinearMap.toNormedSpace
noncomputable local instance QuadraticEstimate_local_3 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance QuadraticEstimate_local_4 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) :=
  ContinuousLinearMap.toNormedSpace

/-- Smoothness of a family implies smoothness of its derivative in the second
variable, while retaining the parameter. -/
lemma contDiffAt_partial_fderiv
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : P → E → F} {p : P} {v : E} {m n : ℕ∞ω}
    (hf : ContDiffAt ℝ n (Function.uncurry f) (p, v)) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (fun q : P × E => fderiv ℝ (f q.1) q.2) (p, v) := by
  have hh : ContDiffAt ℝ n
      (Function.uncurry (fun q : P × E => f q.1)) ((p, v), v) :=
    hf.comp ((p, v), v) ((contDiffAt_fst.fst).prodMk contDiffAt_snd)
  exact hh.fderiv contDiffAt_snd hmn

/-- A vanishing first derivative and a bounded second derivative give a
quadratic error bound. The constant need not be sharp for metric distortion. -/
theorem norm_sub_le_quadratic_of_second_derivative_bound
    {f : E → F} {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (hf : ContDiffOn ℝ 2 f (ball 0 R)) (hzero : fderiv ℝ f 0 = 0)
    (hsecond : ∀ x ∈ ball (0 : E) R, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ C)
    {v : E} (hv : v ∈ ball (0 : E) R) :
    ‖f v - f 0‖ ≤ C * ‖v‖ ^ 2 := by
  have hf' : ContDiffOn ℝ 1 (fderiv ℝ f) (ball (0 : E) R) :=
    hf.fderiv_of_isOpen isOpen_ball (by norm_num)
  have hd (x : E) (hx : x ∈ ball (0 : E) R) : DifferentiableAt ℝ f x :=
    ((hf x hx).contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by norm_num)
  have hdd (x : E) (hx : x ∈ ball (0 : E) R) : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf' x hx).contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt one_ne_zero
  have hfirst : ∀ x ∈ ball (0 : E) R, ‖fderiv ℝ f x‖ ≤ C * ‖x‖ := by
    intro x hx
    have h := (convex_ball (0 : E) R).norm_image_sub_le_of_norm_fderiv_le
      hdd hsecond (mem_ball_self hR) hx
    simpa only [hzero, sub_zero] using h
  have hvR : ‖v‖ < R := by simpa only [mem_ball, dist_zero_right] using hv
  have hsub : closedBall (0 : E) ‖v‖ ⊆ ball (0 : E) R := by
    intro x hx
    simpa only [mem_ball, dist_zero_right] using
      ((by simpa only [mem_closedBall, dist_zero_right] using hx : ‖x‖ ≤ ‖v‖).trans_lt hvR)
  have hbound : ∀ x ∈ closedBall (0 : E) ‖v‖, ‖fderiv ℝ f x‖ ≤ C * ‖v‖ := by
    intro x hx
    exact (hfirst x (hsub hx)).trans (mul_le_mul_of_nonneg_left
      (by simpa only [mem_closedBall, dist_zero_right] using hx) hC)
  have h := (convex_closedBall (0 : E) ‖v‖).norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => hd x (hsub hx)) hbound (mem_closedBall_self (norm_nonneg v))
    (by simp : v ∈ closedBall (0 : E) ‖v‖)
  simpa only [sub_zero, pow_two, mul_assoc] using h

/-- Compact parameter families with continuous second derivatives have one
quadratic remainder constant valid for every parameter. -/
theorem exists_uniform_quadratic_bound
    {P : Type*} [TopologicalSpace P] [CompactSpace P] [ProperSpace E]
    {f : P → E → F} {R : ℝ} (hR : 0 < R)
    (hf : ∀ p, ContDiffOn ℝ 2 (f p) (ball 0 R))
    (hzero : ∀ p, fderiv ℝ (f p) 0 = 0)
    (hsecond : ContinuousOn (fun z : P × E => fderiv ℝ (fderiv ℝ (f z.1)) z.2)
      (univ ×ˢ closedBall (0 : E) R)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p v, v ∈ ball (0 : E) R →
      ‖f p v - f p 0‖ ≤ C * ‖v‖ ^ 2 := by
  have hnorm : ContinuousOn (fun z : P × E => ‖fderiv ℝ (fderiv ℝ (f z.1)) z.2‖)
      (univ ×ˢ closedBall (0 : E) R) := hsecond.norm
  have hc := ((isCompact_univ : IsCompact (univ : Set P)).prod
    (isCompact_closedBall (0 : E) R)).image_of_continuousOn hnorm
  obtain ⟨C, hC⟩ := hc.bddAbove
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro p v hv
  apply norm_sub_le_quadratic_of_second_derivative_bound hR (le_max_right _ _)
    (hf p) (hzero p) ?_ hv
  intro x hx
  exact (hC ⟨(p, x), ⟨mem_univ p, ball_subset_closedBall hx⟩, rfl⟩).trans (le_max_left _ _)

/-- A smooth family near a compact set of centers admits a common radius and
quadratic remainder constant. -/
theorem exists_uniform_quadratic_bound_on
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace E]
    {f : P → E → F} {K : Set P} (hK : IsCompact K)
    {W : Set (P × E)} (hW : IsOpen W) (hKW : K ×ˢ {(0 : E)} ⊆ W)
    (hf : ∀ q ∈ W, ContDiffAt ℝ 2 (Function.uncurry f) q)
    (hzero : ∀ p ∈ K, fderiv ℝ (f p) 0 = 0) :
    ∃ R C : ℝ, 0 < R ∧ 0 ≤ C ∧ K ×ˢ closedBall (0 : E) R ⊆ W ∧
      ∀ p ∈ K, ∀ v ∈ ball (0 : E) R, ‖f p v - f p 0‖ ≤ C * ‖v‖ ^ 2 := by
  obtain ⟨U, V, _, hVo, hKU, h0V, hUV⟩ :=
    generalized_tube_lemma hK isCompact_singleton hW hKW
  obtain ⟨r, hr, hVr⟩ := Metric.mem_nhds_iff.mp
    (hVo.mem_nhds (h0V (mem_singleton (0 : E))))
  let R := r / 2
  have hR : 0 < R := half_pos hr
  have hRW : K ×ˢ closedBall (0 : E) R ⊆ W := by
    intro q hq
    apply hUV
    refine ⟨hKU hq.1, hVr ?_⟩
    exact mem_ball.mpr ((mem_closedBall.mp hq.2).trans_lt (half_lt_self hr))
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hsection (p : K) : ContDiffOn ℝ 2 (f p) (ball (0 : E) R) := by
    intro v hv
    exact ((hf (p, v) (hRW ⟨p.property, ball_subset_closedBall hv⟩)).comp v
      (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt
  have hsecond : ContinuousOn
      (fun q : K × E => fderiv ℝ (fderiv ℝ (f q.1)) q.2)
      (univ ×ˢ closedBall (0 : E) R) := by
    intro q hq
    have hh := hf ((q.1 : P), q.2) (hRW ⟨q.1.property, hq.2⟩)
    have hh1 := contDiffAt_partial_fderiv hh (m := 1) (by norm_num)
    have hh2 := contDiffAt_partial_fderiv
      (f := fun p v => fderiv ℝ (f p) v) hh1 (m := 0) (n := 1) (by norm_num)
    have hc : ContinuousAt
        (fun z : P × E => fderiv ℝ (fderiv ℝ (f z.1)) z.2) ((q.1 : P), q.2) :=
      hh2.continuousAt
    have hm : ContinuousAt (fun z : K × E => ((z.1 : P), z.2)) q :=
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).continuousAt
    exact (hc.comp (f := fun z : K × E => ((z.1 : P), z.2)) hm).continuousWithinAt
  obtain ⟨C, hC, hbound⟩ := exists_uniform_quadratic_bound hR hsection
    (fun p : K => hzero p p.property) hsecond
  exact ⟨R, C, hR, hC, hRW, fun p hp v hv => hbound ⟨p, hp⟩ v hv⟩

end Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
