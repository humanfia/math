import Submission.Obl.iharm_barycentric_regular.DualEnvelope
import Submission.Obl.iharm_barycentric_regular.CompactDuality

/-!
Written on o011 branch x0029 for this child of Proposition 5.4.
 Finite attainment and supporting-paraboloid duality for barycentric envelopes. -/

open scoped BigOperators Topology
open Set

namespace Submission.Obl.iharm_barycentric_regular

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

lemma exists_positive_fin_config_of_mem_convexHull {K : Set E} {x : E}
    (hx : x ∈ convexHull ℝ K) :
    ∃ (n : ℕ) (θ : Fin n → ℝ) (y : Fin n → E),
      (∀ i, 0 < θ i) ∧ ∑ i, θ i = 1 ∧ ∑ i, θ i • y i = x ∧ ∀ i, y i ∈ K := by
  obtain ⟨ι, hι, z, w, hz, hi, hpos, hsum, hmean⟩ := eq_pos_convex_span_of_mem_convexHull hx
  letI := hι
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, (fun i => w (e.symm i)), (fun i => z (e.symm i)),
    (fun i => hpos (e.symm i)), ?_, ?_, (fun i => hz ⟨e.symm i, rfl⟩)⟩
  · exact (e.symm.sum_comp w).trans hsum
  · exact (e.symm.sum_comp (fun i => w i • z i)).trans hmean

lemma dualEnvelope_minimizer_hull {g : E → ℝ} (hc : Continuous g)
    {a b : ℝ} (hb : 0 < b) (hg : ∀ y, g y ≤ a - b * ‖y‖ ^ 2) (x p : E)
    (hmin : ∀ q, dualEnvelope g x p ≤ dualEnvelope g x q) :
    x ∈ convexHull ℝ {y | g y - inner ℝ p (y - x) = dualEnvelope g x p} := by
  obtain ⟨R, hR, hx, hcut⟩ := exists_uniform_dual_cutoff hb
    (by positivity : 0 ≤ ‖p‖ + 1) hg x
  let K := Metric.closedBall (0 : E) R
  let f := fun y => g y - inner ℝ p (y - x)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hxK : x ∈ K := by simpa only [K, Metric.mem_closedBall, dist_zero_right] using hx
  have hf : Continuous f := by fun_prop
  have hupper : ∀ y ∈ K, f y ≤ dualEnvelope g x p := by
    intro y _
    exact le_dualEnvelope hc hb hg x p y
  have hstat : ∀ q : E, ‖q‖ ≤ 1 → ∃ y ∈ K,
      dualEnvelope g x p ≤ f y - inner ℝ q (y - x) := by
    intro q hq
    have hpq : ‖p + q‖ ≤ ‖p‖ + 1 := (norm_add_le p q).trans (add_le_add le_rfl hq)
    have heq := dualEnvelope_eq_compact_sup hc hR.le hx hcut hpq
    obtain ⟨y, hy, hmax, _⟩ := hK.exists_sSup_image_eq_and_ge ⟨x, hxK⟩
      (show Continuous (fun y => g y - inner ℝ (p + q) (y - x)) by fun_prop).continuousOn
    refine ⟨y, hy, ?_⟩
    have h := (hmin (p + q)).trans_eq (heq.trans hmax)
    simpa only [f, inner_add_left, sub_sub] using h
  have hh := barycenter_in_argmax_of_stationary hK hf x (dualEnvelope g x p) hupper hstat
  refine convexHull_mono ?_ hh
  exact fun y hy => hy.2

/-- Lemma 5.1: an attaining finite configuration and a sharp supporting paraboloid. -/
lemma barycentricEnvelope_attainment_and_majorant {s : ℝ} {f : E → ℝ}
    (hc : Continuous f)
    (hdecay : ∃ a b : ℝ, 0 < b ∧ ∀ y, f y - ‖y‖ ^ 2 / (2 * s) ≤ a - b * ‖y‖ ^ 2)
    (x : E) :
    ∃ (p : E) (n : ℕ) (θ : Fin n → ℝ) (y : Fin n → E),
      (∀ i, 0 < θ i) ∧ ∑ i, θ i = 1 ∧ ∑ i, θ i • y i = x ∧
      barycentricEnvelope s f x =
        (∑ i, θ i * f (y i)) - (∑ i, θ i * ‖y i - x‖ ^ 2) / (2 * s) ∧
      (∀ z, f z - ‖z‖ ^ 2 / (2 * s) - inner ℝ p (z - x) ≤
        barycentricEnvelope s f x - ‖x‖ ^ 2 / (2 * s)) ∧
      (∀ i, f (y i) - ‖y i‖ ^ 2 / (2 * s) - inner ℝ p (y i - x) =
        barycentricEnvelope s f x - ‖x‖ ^ 2 / (2 * s)) := by
  obtain ⟨a, b, hb, hdecay⟩ := hdecay
  let g := fun y => f y - ‖y‖ ^ 2 / (2 * s)
  have hg : Continuous g := by fun_prop
  obtain ⟨p, hmin⟩ := dualEnvelope_exists_min hg hb hdecay x
  obtain ⟨n, θ, y, hpos, hsum, hmean, harg⟩ :=
    exists_positive_fin_config_of_mem_convexHull (dualEnvelope_minimizer_hull hg hb hdecay x p hmin)
  let M := dualEnvelope g x p
  have hmajor : ∀ z, f z - ‖z‖ ^ 2 / (2 * s) - inner ℝ p (z - x) ≤ M :=
    le_dualEnvelope hg hb hdecay x p
  have harg' : ∀ i, f (y i) - ‖y i‖ ^ 2 / (2 * s) - inner ℝ p (y i - x) = M := harg
  have hinner : ∑ i, θ i * inner ℝ p (y i - x) = 0 := by
    simpa only [inner_zero_right] using weighted_inner_mean θ (fun i => y i - x) p 0
      (weighted_sum_sub_mean θ y x hsum hmean)
  have hvalue : (∑ i, θ i * f (y i)) -
      (∑ i, θ i * ‖y i - x‖ ^ 2) / (2 * s) = M + ‖x‖ ^ 2 / (2 * s) := by
    have hsumarg : ∑ i, θ i *
        (f (y i) - ‖y i‖ ^ 2 / (2 * s) - inner ℝ p (y i - x)) = M := by
      simp_rw [harg']
      rw [← Finset.sum_mul, hsum, one_mul]
    simp_rw [mul_sub, ← mul_div_assoc] at hsumarg
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hinner, sub_zero,
      ← Finset.sum_div] at hsumarg
    rw [weighted_variance_eq_second_moment θ y x hsum hmean, sub_div]
    linarith
  have hbound : BddAbove (barycentricValues s f x) :=
    ⟨M + ‖x‖ ^ 2 / (2 * s), barycentricValues_le_of_majorant f x p M hmajor⟩
  have hmem : M + ‖x‖ ^ 2 / (2 * s) ∈ barycentricValues s f x := by
    exact ⟨n, θ, y, hpos, hsum, hmean, hvalue.symm⟩
  have henv : barycentricEnvelope s f x = M + ‖x‖ ^ 2 / (2 * s) :=
    le_antisymm (barycentricEnvelope_le_of_majorant f x p M hmajor) (le_csSup hbound hmem)
  refine ⟨p, n, θ, y, hpos, hsum, hmean, henv.trans hvalue.symm, ?_, ?_⟩
  · intro z
    rw [henv]
    simpa only [add_sub_cancel_right] using hmajor z
  · intro i
    rw [henv]
    simpa only [add_sub_cancel_right] using harg' i

end Submission.Obl.iharm_barycentric_regular
