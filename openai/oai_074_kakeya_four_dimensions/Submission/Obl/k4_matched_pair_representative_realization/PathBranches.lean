import Mathlib
import ChallengeDeps

namespace Submission.Obl.k4_matched_pair_representative_realization

open Filter Set Metric
open scoped Topology

section SquareRoots

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A continuous nonzero square root of a holomorphic function is holomorphic. -/
theorem differentiableAt_of_sq {f g : E → ℂ} {z : E}
    (hf : ContinuousAt f z) (hf0 : f z ≠ 0)
    (hg : DifferentiableAt ℂ g z)
    (heq : (fun x => f x ^ 2) =ᶠ[𝓝 z] g) :
    DifferentiableAt ℂ f z := by
  have hc : (2 : ℂ) * f z ≠ 0 := mul_ne_zero (by norm_num) hf0
  have hp : HasDerivAt (fun w : ℂ => w ^ 2) (2 * f z) (f z) := by
    simpa using (hasDerivAt_id (f z)).fun_pow 2
  exact (hp.hasFDerivAt.of_comp_of_leftInverse hf hg.hasFDerivAt heq
    (f'symm := ContinuousLinearMap.toSpanSingleton ℂ ((2 * f z)⁻¹))
    (by intro w; dsimp; field_simp)).differentiableAt

/-- A nowhere-zero holomorphic function on a simply connected open set has a
holomorphic square root, with either prescribed value at one point. -/
theorem exists_holomorphic_sqrt {U : Set E} (hUc : IsSimplyConnected U)
    (hUo : IsOpen U) {g : E → ℂ} (hg : DifferentiableOn ℂ g U)
    (hg0 : ∀ z ∈ U, g z ≠ 0) {a : E} (_ha : a ∈ U) {v : ℂ}
    (hv : v ^ 2 = g a) :
    ∃ f : E → ℂ, DifferentiableOn ℂ f U ∧
      (∀ z ∈ U, f z ^ 2 = g z) ∧ f a = v := by
  obtain ⟨f, hf, hsq⟩ := Complex.exists_continuousOn_pow_eq hUc hUo hg.continuousOn
    (by rintro ⟨z, hz, heq⟩; exact hg0 z hz heq) (n := 2) (by norm_num)
  have hdiff : DifferentiableOn ℂ f U := by
    intro z hz
    have hf0 : f z ≠ 0 := by
      intro heq
      apply hg0 z hz
      rw [← hsq, heq]
      norm_num
    exact (differentiableAt_of_sq (hf.continuousAt (hUo.mem_nhds hz)) hf0
      ((hg z hz).differentiableAt (hUo.mem_nhds hz))
      (Filter.Eventually.of_forall hsq)).differentiableWithinAt
  have hfa : f a = v ∨ f a = -v :=
    eq_or_eq_neg_of_sq_eq_sq (f a) v (by rw [hsq, hv])
  rcases hfa with hfa | hfa
  · exact ⟨f, hdiff, fun z _ => hsq z, hfa⟩
  · refine ⟨fun z => -f z, hdiff.neg, ?_, ?_⟩
    · intro z hz
      simpa using hsq z
    · simp [hfa]

end SquareRoots

section Uniqueness

variable {X : Type*} [TopologicalSpace X]

/-- On a connected domain two continuous square roots that agree at one point
agree everywhere. Nonvanishing is needed only for the denominator branch. -/
theorem sqrt_eqOn_of_eq_at {U : Set X} (hU : IsPreconnected U)
    {f g : X → ℂ} (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (hg0 : ∀ z ∈ U, g z ≠ 0)
    (hsq : ∀ z ∈ U, f z ^ 2 = g z ^ 2)
    {a : X} (ha : a ∈ U) (hfa : f a = g a) : EqOn f g U := by
  have hcont : ContinuousOn (fun z => f z / g z) U := hf.div hg hg0
  have hmaps : MapsTo (fun z => f z / g z) U ({1, -1} : Set ℂ) := by
    intro z hz
    rcases eq_or_eq_neg_of_sq_eq_sq (f z) (g z) (hsq z hz) with heq | heq
    · simp [heq, hg0 z hz]
    · simp [heq, hg0 z hz]
  intro z hz
  have hratio := hU.constant_of_mapsTo (Set.toFinite ({1, -1} : Set ℂ)).isDiscrete
    hcont hmaps hz ha
  rw [hfa, div_self (hg0 a ha)] at hratio
  exact (div_eq_one_iff_eq (hg0 z hz)).mp hratio

end Uniqueness

section Extension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The global square root can be chosen to extend an already specified
continuous local branch on any connected subset of the safe domain. -/
theorem exists_holomorphic_sqrt_extending {U V : Set E}
    (hUc : IsSimplyConnected U) (hUo : IsOpen U)
    {d : E → ℂ} (hd : DifferentiableOn ℂ d U)
    (hd0 : ∀ z ∈ U, d z ≠ 0) (hV : IsPreconnected V) (hVU : V ⊆ U)
    {s : E → ℂ} (hs : ContinuousOn s V) (hsq : ∀ z ∈ V, s z ^ 2 = d z)
    {a : E} (ha : a ∈ V) :
    ∃ f : E → ℂ, DifferentiableOn ℂ f U ∧
      (∀ z ∈ U, f z ^ 2 = d z) ∧ EqOn f s V := by
  obtain ⟨f, hf, hfsq, hfa⟩ :=
    exists_holomorphic_sqrt hUc hUo hd hd0 (hVU ha) (hsq a ha)
  refine ⟨f, hf, hfsq, sqrt_eqOn_of_eq_at hV (hf.continuousOn.mono hVU) hs ?_ ?_ ha hfa⟩
  · intro z hz hs0
    apply hd0 z (hVU hz)
    rw [← hsq z hz, hs0]
    norm_num
  · intro z hz
    rw [hfsq z (hVU hz), hsq z hz]

end Extension

section BrokenPath

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A tube around two consecutive segments is star convex about their shared
vertex, including when the segments overlap or one of them is degenerate. -/
theorem starConvex_broken_path_tube (a b c : E) {r : ℝ} (hr : 0 < r) :
    StarConvex ℝ b (thickening r (segment ℝ a b ∪ segment ℝ b c)) := by
  rw [thickening_union]
  exact (((convex_segment a b).thickening r).starConvex
    (self_subset_thickening hr _ (right_mem_segment ℝ a b))).union
    (((convex_segment b c).thickening r).starConvex
      (self_subset_thickening hr _ (left_mem_segment ℝ b c)))

/-- The safe-path tube is simply connected, so a nonvanishing discriminant
admits a single square-root branch on the entire domain. -/
theorem isSimplyConnected_broken_path_tube (a b c : E) {r : ℝ} (hr : 0 < r) :
    IsSimplyConnected (thickening r (segment ℝ a b ∪ segment ℝ b c)) := by
  have hb : b ∈ thickening r (segment ℝ a b ∪ segment ℝ b c) :=
    self_subset_thickening hr _ (Or.inl (right_mem_segment ℝ a b))
  have := (starConvex_broken_path_tube a b c hr).contractibleSpace ⟨b, hb⟩
  change SimplyConnectedSpace _
  infer_instance

end BrokenPath

section SafeContinuation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A local square-root branch extends over the safe broken-path tube. The
starting ball of the same radius lies entirely inside that tube. -/
theorem exists_holomorphic_sqrt_on_path (a b c : E) {r : ℝ} (hr : 0 < r)
    {d s : E → ℂ}
    (hd : DifferentiableOn ℂ d (thickening r (segment ℝ a b ∪ segment ℝ b c)))
    (hd0 : ∀ z ∈ thickening r (segment ℝ a b ∪ segment ℝ b c), d z ≠ 0)
    (hs : ContinuousOn s (ball a r)) (hsq : ∀ z ∈ ball a r, s z ^ 2 = d z) :
    ∃ f : E → ℂ,
      DifferentiableOn ℂ f (thickening r (segment ℝ a b ∪ segment ℝ b c)) ∧
      (∀ z ∈ thickening r (segment ℝ a b ∪ segment ℝ b c), f z ^ 2 = d z) ∧
      EqOn f s (ball a r) := by
  have hsub : ball a r ⊆ thickening r (segment ℝ a b ∪ segment ℝ b c) :=
    Metric.ball_subset_thickening (x := a) (E := segment ℝ a b ∪ segment ℝ b c)
      (Or.inl (left_mem_segment ℝ a b)) r
  exact exists_holomorphic_sqrt_extending (isSimplyConnected_broken_path_tube a b c hr)
    isOpen_thickening hd hd0 (convex_ball a r).isPreconnected hsub hs hsq (mem_ball_self hr)

end SafeContinuation

end Submission.Obl.k4_matched_pair_representative_realization
