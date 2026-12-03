import Submission.Obl.k4_scalar_candidate_original_return.SplitInterfaces

set_option autoImplicit false

namespace Submission.Obl.k4_scalar_candidate_original_return

open MeasureTheory Set Filter
open scoped Topology

/-- The unchanged old-plank bounds needed for coefficient visibility. -/
structure VisibilityPlank (a : TangentData) (k : ℕ) (s : ℝ) (q : Layer (a.W k)) (i : Fin q.n) : Prop where
  time_upper : (2 : ℝ) ^ q.T ≤ a.K k * a.N k ^ (a.κ * s)
  prior_lower : ENNReal.ofReal (a.N k ^ (-a.d * s) / (a.K k * (2 : ℝ) ^ q.T)) ≤
    a.prior k (q.world i) (q.prior i)
  frame : |q.u i| + |q.v i| ≤ a.K k
  degree : (q.poly i).totalDegree ≤ 2
  graph_bound : ∀ t ∈ I q.T (q.time i), ∀ w ∈ Icc (-2 : ℝ) 2,
    |MvPolynomial.eval ![t, q.u i + t * q.v i + w / (2 : ℝ) ^ q.T] (q.poly i)| ≤ a.K k
  line_bound : ∀ l ∈ q.prior i, ∀ t ∈ I q.T (q.time i),
    |y l t - q.u i - t * q.v i| ≤ a.K k / (2 : ℝ) ^ q.T ∧
    |x l t - MvPolynomial.eval ![t, y l t] (q.poly i)| ≤ a.K k * a.N k ^ (-s)

namespace TangentData

variable {a : TangentData} (ha : a.Valid)
include ha

lemma Valid.resolution_ge_two (k : ℕ) : 2 ≤ a.N k := ha.1.1 k
lemma Valid.resolution_pos (k : ℕ) : 0 < a.N k := by linarith [ha.resolution_ge_two k]
lemma Valid.resolution_tends : Tendsto a.N atTop atTop := ha.1.2.1
lemma Valid.cap_ge_one (k : ℕ) : 1 ≤ a.K k := ha.1.2.2.1.1 k
lemma Valid.cap_subpower (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in atTop, a.K k ≤ a.N k ^ ε := ha.1.2.2.1.2 ε hε
lemma Valid.dimension_nonneg : 0 ≤ a.d := ha.1.2.2.2.1
lemma Valid.dimension_le_one : a.d ≤ 1 := ha.1.2.2.2.2.1.le
lemma Valid.time_rate_le_one : a.κ ≤ 1 := ha.1.2.2.2.2.2.2.1

lemma Valid.eventually_visibility_planks (R : ℝ) (hR : 1 < R) :
    ∀ᶠ k in atTop, ∀ s : ℝ, R⁻¹ ≤ s → s ≤ R →
      ∀ i, VisibilityPlank a k s (a.layer k (a.node k s)) i := by
  obtain ⟨hN, hNt, hK, hd, hd1, hκ, hκ1, hS, hlaws, hcaps, hblocks⟩ := ha.1
  filter_upwards [hblocks R hR] with k hk
  intro s hs0 hs1 i
  obtain ⟨hTl, hTu, hAm, hdis, hEach, hsupp⟩ := hk s hs0 hs1
  obtain ⟨hνl, hνu, hρl, hframe, hdeg, hFbound, hline⟩ := hEach i
  exact ⟨hTu, hνl, hframe, hdeg, hFbound, hline⟩

lemma Valid.eventually_pure_caps (R : ℝ) (hR : 1 < R) :
    ∀ᶠ k in atTop, ∀ g, ∀ r s : ℝ, R⁻¹ ≤ r → r ≤ R → R⁻¹ ≤ s → s ≤ R →
      ∀ q c, a.rho k g {p | baseBin (a.N k) r p = q ∧ hiddenBin (a.N k) s p = c} ≤
        ENNReal.ofReal (a.K k * a.N k ^ (-2 * r - a.d * s)) := by
  obtain ⟨hN, hNt, hK, hd, hd1, hκ, hκ1, hS, hlaws, hcaps, hblocks⟩ := ha.1
  filter_upwards [hcaps R hR] with k hk
  intro g r s hr0 hr1 hs0 hs1 q c
  have hR0 : 0 < R := by linarith only [hR]
  have hlow : R⁻¹ ≤ (1 : ℝ) := by
    simpa only [one_div, inv_one] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hR.le
  exact (hk g r s 1 hr0 hr1 hs0 hs1 hlow hR.le).2.1 q c

end TangentData

end Submission.Obl.k4_scalar_candidate_original_return
