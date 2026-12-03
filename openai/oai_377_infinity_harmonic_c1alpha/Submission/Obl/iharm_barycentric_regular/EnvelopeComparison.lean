import Submission.Obl.iharm_barycentric_regular.BarycentricAnalysis

/-!
Written on o011 branch x0029 for this child of Proposition 5.4.
 Comparison on common compact minimax sets. -/

open scoped Topology
open Set

namespace Submission.Obl.iharm_barycentric_regular

lemma compact_sup_le_of_le_add {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) (hKne : K.Nonempty) {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) (ε : ℝ)
    (hle : ∀ y ∈ K, f y ≤ g y + ε) :
    sSup (f '' K) ≤ sSup (g '' K) + ε := by
  obtain ⟨y, hy, heq, _⟩ := hK.exists_sSup_image_eq_and_ge hKne hf.continuousOn
  rw [heq]
  exact (hle y hy).trans (add_le_add (le_csSup (hK.bddAbove_image hg.continuousOn) ⟨y, hy, rfl⟩) le_rfl)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

lemma dualValue_compact_comparison (a b B X : ℝ) (hb : 0 < b) :
    ∃ R : ℝ, 0 < R ∧ ∀ (g h : E → ℝ), Continuous g → Continuous h →
      (∀ y, g y ≤ a - b * ‖y‖ ^ 2) → (∀ y, h y ≤ a - b * ‖y‖ ^ 2) →
      (∀ y, ‖y‖ ≤ X + 1 → B ≤ g y) → (∀ y, ‖y‖ ≤ X + 1 → B ≤ h y) →
      ∀ x : E, ‖x‖ ≤ X → ∀ ε : ℝ,
        (∀ y, ‖y‖ ≤ R → |g y - h y| ≤ ε) → |dualValue g x - dualValue h x| ≤ ε := by
  obtain ⟨P, R, hP, hR, hXR, hrestrict⟩ := dualEnvelope_compact_minimax (E := E) a b B X hb
  refine ⟨R, hR, ?_⟩
  intro g h hgc hhc hgu hhu hgl hhl x hx ε hdiff
  obtain ⟨pg, hpg, hming, _, hrestrg⟩ := hrestrict g hgc hgu hgl x hx
  obtain ⟨ph, hph, hminh, _, hrestrh⟩ := hrestrict h hhc hhu hhl x hx
  have hval : dualValue g x = dualEnvelope g x pg := dualValue_eq_of_minimizer hming
  have hval' : dualValue h x = dualEnvelope h x ph := dualValue_eq_of_minimizer hminh
  have hK := isCompact_closedBall (0 : E) R
  have hKne : (Metric.closedBall (0 : E) R).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hR.le⟩
  have hcomparison : ∀ q ∈ Metric.closedBall (0 : E) P,
      dualEnvelope g x q ≤ dualEnvelope h x q + ε ∧
        dualEnvelope h x q ≤ dualEnvelope g x q + ε := by
    intro q hq
    rw [hrestrg q hq, hrestrh q hq]
    constructor
    · apply compact_sup_le_of_le_add hK hKne (by fun_prop) (by fun_prop) ε
      intro y hy
      have h := (abs_le.mp (hdiff y (by simpa only [Metric.mem_closedBall, dist_zero_right] using hy))).2
      linarith
    · apply compact_sup_le_of_le_add hK hKne (by fun_prop) (by fun_prop) ε
      intro y hy
      have h := (abs_le.mp (hdiff y (by simpa only [Metric.mem_closedBall, dist_zero_right] using hy))).1
      linarith
  rw [hval, hval']
  apply abs_le.mpr
  have h1 := (hming ph).trans (hcomparison ph hph).1
  have h2 := (hminh pg).trans (hcomparison pg hpg).2
  constructor <;> linarith

end Submission.Obl.iharm_barycentric_regular
