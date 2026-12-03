import Submission.Obl.br3_weak_contact_tangential_trace_identity.TraceRectangles
import Submission.Obl.br3_weak_contact_tangential_trace_identity.Side

namespace Submission.Obl.br3_weak_contact_tangential_trace_identity

open Filter Set MeasureTheory
open scoped Topology NNReal

/-- A strong one-sided trace of a tangential weak gradient equals the derivative of
the continuous potential on the tangent line. -/
theorem sideTrace_eq_lineDeriv {Φ g : (ℝ × ℝ) → ℝ} {K : ℝ≥0}
    (hΦ : LipschitzWith K Φ) (hg : Measurable g) {M : ℝ} (hM : ∀ q, |g q| ≤ M)
    {i u p G H : ℝ} {k : Fin 2} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hgradient : ∀ᵐ q : ℝ × ℝ, q.2 ∈ Ioo (0 : ℝ) 1 →
      DifferentiableAt ℝ Φ q ∧ fderiv ℝ Φ q (-p, 1) = g q)
    (hline : HasLineDerivAt ℝ Φ H (i, u) (-p, 1))
    (htr : HasSideTrace g (i, u) p G k) : G = H := by
  have hσ : sideSign k = 1 ∨ sideSign k = -1 := by
    unfold sideSign
    split_ifs <;> simp
  have hW : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ s, ∀ t ∈ uIcc (-h) h,
      tangentChart i u p (sideSign k) (s, t) ∈
        {q : ℝ × ℝ | q.2 ∈ Ioo (0 : ℝ) 1} := by
    have hδ : 0 < min u (1 - u) := lt_min hu.1 (by linarith [hu.2])
    filter_upwards [Ioo_mem_nhdsGT hδ] with h hh s t ht
    have horder : -h ≤ h := by linarith [hh.1]
    have hhu : h < u := hh.2.trans_le (min_le_left _ _)
    have hhu' : h < 1 - u := hh.2.trans_le (min_le_right _ _)
    rw [uIcc_of_le horder] at ht
    change 0 < u + t ∧ u + t < 1
    constructor <;> linarith [ht.1, ht.2]
  have hrect : ∀ α : ℝ, 0 < α →
      Tendsto (fun h => (∫ s in (0 : ℝ)..α * h, ∫ t in (-h)..h,
        |g (tangentChart i u p (sideSign k) (s, t)) - G|) / (2 * h * (α * h)))
        (𝓝[>] 0) (𝓝 0) := by
    intro α hα
    simpa only [tangentChart_apply] using rect_error_tendsto hg hM htr hα
  exact (side_eq_of_rect hΦ hσ hg hM hgradient hW hline hrect).symm

end Submission.Obl.br3_weak_contact_tangential_trace_identity
