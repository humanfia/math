-- Adapted from: here:o069
import Mathlib

namespace Submission.Lib.AffineApproximation

open Set Function Metric
open scoped ContDiff Topology RealInnerProductSpace NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The affine function with prescribed value and slope at p. -/
private def tangentPlane (f : E → ℝ) (D : E → E →L[ℝ] ℝ) (p : E) : E →ᵃ[ℝ] ℝ where
  toFun x := f p + D p (x - p)
  linear := (D p).toLinearMap
  map_vadd' x v := by
    change f p + D p (v + x - p) = D p v + (f p + D p (x - p))
    rw [add_sub_assoc, map_add]
    abel

/-- A finite maximum of tangent planes approximates a uniformly curved graph.
Every maximizing plane has nearly the prescribed slope, including at ties. -/
private theorem finite_envelope {K : Set E} (hK : IsCompact K) (hne : K.Nonempty)
    (f : E → ℝ) (D : E → E →L[ℝ] ℝ) (hD : ContinuousOn D K)
    {C : ℝ} (hC : 0 < C)
    (gap : ∀ p ∈ K, ∀ x ∈ K, dist x p ^ 2 ≤ f x - tangentPlane f D p x ∧
      f x - tangentPlane f D p x ≤ C * dist x p ^ 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset (E →ᵃ[ℝ] ℝ), S.Nonempty ∧ ∀ x ∈ K, ∀ a ∈ S,
      (∀ b ∈ S, b x ≤ a x) → dist (a x) (f x) < ε ∧
        dist a.linear.toContinuousLinearMap (D x) < ε := by
  classical
  obtain ⟨η, hη, hclose⟩ :=
    Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous hD) ε hε
  let r := min 1 (min ε (η ^ 2) / (C + 1))
  have hr : 0 < r := lt_min one_pos (div_pos (lt_min hε (sq_pos_of_pos hη)) (by linarith))
  have hsl : C * r ^ 2 < min ε (η ^ 2) := by
    have hr1 : r ≤ 1 := min_le_left ..
    have h := (le_div_iff₀ (by linarith : 0 < C + 1)).mp (min_le_right 1 (min ε (η^2)/(C+1)))
    have hsq : r^2 ≤ r := by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hr1)]
    nlinarith [mul_le_mul_of_nonneg_left hsq hC.le]
  obtain ⟨s, hsK, hfin, hnet⟩ := hK.finite_cover_balls hr
  have net {x : E} (hx : x ∈ K) : ∃ p ∈ s, dist x p < r := by
    simpa only [mem_iUnion, exists_prop, mem_ball] using hnet hx
  obtain ⟨p₀, hp₀, -⟩ := net hne.choose_spec
  let S := hfin.toFinset.image (tangentPlane f D)
  refine ⟨S, ⟨_, Finset.mem_image_of_mem _ (hfin.mem_toFinset.mpr hp₀)⟩, ?_⟩
  intro x hx a ha hmax
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
  have hpK := hsK (hfin.mem_toFinset.mp hp)
  obtain ⟨q, hqs, hxq⟩ := net hx
  have hqa := hmax _ (Finset.mem_image_of_mem _ (hfin.mem_toFinset.mpr hqs))
  obtain ⟨hl, -⟩ := gap p hpK x hx
  have hu := (gap q (hsK hqs) x hx).2
  have hsq : dist x q ^ 2 ≤ r ^ 2 := by gcongr
  have H : f x - tangentPlane f D p x < min ε (η ^ 2) := by
    linarith [mul_le_mul_of_nonneg_left hsq hC.le]
  constructor
  · rw [dist_comm, Real.dist_eq, abs_of_nonneg ((sq_nonneg _).trans hl)]
    exact H.trans_le (min_le_left ..)
  · change dist (D p) (D x) < ε
    apply hclose p hpK x hx
    rw [dist_comm]
    have := hl.trans_lt (H.trans_le (min_le_right ..))
    nlinarith

omit [FiniteDimensional ℝ E] in
/-- On a compact convex set the first-order Taylor remainder is bounded
quadratically when the derivative is Lipschitz. -/
private theorem tangent_error {K : Set E} (hcv : Convex ℝ K)
    {f : E → ℝ} (hd : Differentiable ℝ f) {c : ℝ≥0}
    (hl : LipschitzOnWith c (fderiv ℝ f) K) {x p : E} (hx : x ∈ K) (hp : p ∈ K) :
    |f x - tangentPlane f (fderiv ℝ f) p x| ≤ c * dist x p ^ 2 := by
  let B := K ∩ closedBall p (dist x p)
  have hB : Convex ℝ B := hcv.inter (convex_closedBall ..)
  have h := hB.norm_image_sub_le_of_norm_fderiv_le' (fun z _ => hd z)
    (φ := fderiv ℝ f p) (C := c * dist x p) (fun z hz => by
      rw [← dist_eq_norm]
      exact (hl.dist_le_mul z hz.1 p hp).trans (mul_le_mul_of_nonneg_left hz.2 c.coe_nonneg))
    (show p ∈ B from ⟨hp, mem_closedBall_self dist_nonneg⟩)
    (show x ∈ B from ⟨hx, show dist x p ≤ dist x p from le_rfl⟩)
  change |f x - (f p + fderiv ℝ f p (x - p))| ≤ _
  simpa only [sub_add_eq_sub_sub, Real.norm_eq_abs, dist_eq_norm, pow_two, mul_assoc] using h

/-- A difference of two finite maxima of affine functions approximates a
smooth scalar function on a compact convex set. The estimate holds for the
slope of every active affine formula, including at cell boundaries. -/
theorem approximate_by_affine_envelopes {K : Set E} (hK : IsCompact K) (hne : K.Nonempty)
    (hcv : Convex ℝ K) {f : E → ℝ} (hf : ContDiff ℝ ∞ f) {ε : ℝ} (hε : 0 < ε) :
    ∃ S T : Finset (E →ᵃ[ℝ] ℝ), S.Nonempty ∧ T.Nonempty ∧
      ∀ x ∈ K, ∀ a ∈ S, ∀ b ∈ T, (∀ s ∈ S, s x ≤ a x) → (∀ t ∈ T, t x ≤ b x) →
        dist (a x - b x) (f x) < ε ∧
        dist (a.linear.toContinuousLinearMap - b.linear.toContinuousLinearMap) (fderiv ℝ f x) < ε := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  obtain ⟨c, hc⟩ := hd.contDiffOn.exists_lipschitzOnWith (by simp) hcv hK
  let M : ℝ := c + 1
  let Q (x : E) := M * ‖x‖ ^ 2
  let DQ (p : E) := (2 * M) • innerSL ℝ p
  have hDQ : Continuous DQ := (innerSL ℝ (E := E)).continuous.const_smul (2 * M)
  have qgap (p x : E) : Q x - tangentPlane Q DQ p x = M * dist x p ^ 2 := by
    change M * ‖x‖ ^ 2 - (M * ‖p‖ ^ 2 + (2*M) * inner ℝ p (x - p)) = _
    rw [dist_eq_norm, norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq,
      real_inner_comm p x]
    ring
  have hM : 1 ≤ M := by dsimp [M]; linarith [c.coe_nonneg]
  obtain ⟨T, hT, ht⟩ := finite_envelope hK hne Q DQ hDQ.continuousOn
    (C := M) (by linarith) (fun p _ x _ => by
      rw [qgap]
      exact ⟨le_mul_of_one_le_left (sq_nonneg _) hM, le_rfl⟩) (half_pos hε)
  let H := f + Q
  let DH := fderiv ℝ f + DQ
  have gapH (p x : E) (hp : p ∈ K) (hx : x ∈ K) :
      dist x p ^ 2 ≤ H x - tangentPlane H DH p x ∧
      H x - tangentPlane H DH p x ≤ (M + c) * dist x p ^ 2 := by
    have eh := abs_le.mp (tangent_error hcv (hf.differentiable (by simp)) hc hx hp)
    have hadd : H x - tangentPlane H DH p x =
        f x - tangentPlane f (fderiv ℝ f) p x + (Q x - tangentPlane Q DQ p x) := by
      change (f x + Q x) - ((f p + Q p) + ((fderiv ℝ f p) (x-p) + DQ p (x-p))) =
        f x - (f p + (fderiv ℝ f p) (x-p)) + (Q x - (Q p + DQ p (x-p)))
      ring
    rw [hadd, qgap]
    dsimp only [M]
    constructor <;> nlinarith [eh.1, eh.2]
  obtain ⟨S, hS, hs⟩ := finite_envelope hK hne H DH (hd.continuous.add hDQ).continuousOn
    (C := M + c) (by linarith [c.coe_nonneg]) (fun p hp x hx => gapH p x hp hx) (half_pos hε)
  refine ⟨S,T,hS,hT,?_⟩
  intro x hx a ha b hb hma hmb
  obtain ⟨hav, had⟩ := hs x hx a ha hma
  obtain ⟨hbv, hbd⟩ := ht x hx b hb hmb
  have hval := (dist_sub_sub_le (a x) (b x) (H x) (Q x)).trans_lt (add_lt_add hav hbv)
  have hder := (dist_sub_sub_le a.linear.toContinuousLinearMap b.linear.toContinuousLinearMap
    (DH x) (DQ x)).trans_lt (add_lt_add had hbd)
  exact ⟨by simpa [H] using hval, by simpa [DH] using hder⟩

end Submission.Lib.AffineApproximation
