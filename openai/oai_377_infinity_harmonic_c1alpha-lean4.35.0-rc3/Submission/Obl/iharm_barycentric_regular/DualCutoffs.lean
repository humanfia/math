import Submission.Obl.iharm_barycentric_regular.DualEnvelope

/-!
Written on o011 branch x0029 for this child of Proposition 5.4.
 Uniform compact restrictions for the dual minimization in Lemma 5.1. -/

open scoped BigOperators Topology
open Set

namespace Submission.Obl.iharm_barycentric_regular

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

lemma dualEnvelope_slope_lower_of_ball_lower {g : E → ℝ} (hc : Continuous g)
    {a b B X : ℝ} (hb : 0 < b) (hg : ∀ y, g y ≤ a - b * ‖y‖ ^ 2)
    (hlower : ∀ y, ‖y‖ ≤ X + 1 → B ≤ g y) {x : E} (hx : ‖x‖ ≤ X) (p : E) :
    ‖p‖ + B ≤ dualEnvelope g x p := by
  by_cases hp : p = 0
  · subst p
    have hxx : g x ≤ dualEnvelope g x 0 := by simpa using le_dualEnvelope hc hb hg x 0 x
    have hB := hlower x (by linarith)
    simpa using hB.trans hxx
  · have hn : 0 < ‖p‖ := norm_pos_iff.mpr hp
    let y := x - ‖p‖⁻¹ • p
    have hunit : ‖‖p‖⁻¹ • p‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
    have hy : ‖y‖ ≤ X + 1 := by
      calc
        ‖y‖ ≤ ‖x‖ + ‖‖p‖⁻¹ • p‖ := norm_sub_le _ _
        _ ≤ X + 1 := by rw [hunit]; exact add_le_add hx le_rfl
    have hi : inner ℝ p (y - x) = -‖p‖ := by
      simp only [y, sub_sub_cancel_left, inner_neg_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      field_simp
    have h := le_dualEnvelope hc hb hg x p y
    rw [hi] at h
    have hB := hlower y hy
    linarith

lemma dualEnvelope_zero_le {g : E → ℝ} (hc : Continuous g)
    {a b : ℝ} (hb : 0 < b) (hg : ∀ y, g y ≤ a - b * ‖y‖ ^ 2) (x : E) :
    dualEnvelope g x 0 ≤ a := by
  obtain ⟨y, heq, _⟩ := dualEnvelope_exists_max hc hb hg x 0
  rw [heq]
  simp only [inner_zero_left, sub_zero]
  exact (hg y).trans (by nlinarith [sq_nonneg ‖y‖])

lemma norm_dualEnvelope_minimizer_le {g : E → ℝ} (hc : Continuous g)
    {a b B X : ℝ} (hb : 0 < b) (hg : ∀ y, g y ≤ a - b * ‖y‖ ^ 2)
    (hlower : ∀ y, ‖y‖ ≤ X + 1 → B ≤ g y) {x : E} (hx : ‖x‖ ≤ X)
    {p : E} (hmin : ∀ q, dualEnvelope g x p ≤ dualEnvelope g x q) :
    ‖p‖ ≤ a - B := by
  have hlow := dualEnvelope_slope_lower_of_ball_lower hc hb hg hlower hx p
  have hhigh := (hmin 0).trans (dualEnvelope_zero_le hc hb hg x)
  linarith

lemma exists_uniform_dual_cutoff_of_bounds (a b B X P : ℝ)
    (hb : 0 < b) (hP : 0 ≤ P) :
    ∃ R : ℝ, 0 < R ∧ X ≤ R ∧
      ∀ g : E → ℝ, (∀ y, g y ≤ a - b * ‖y‖ ^ 2) →
      (∀ y, ‖y‖ ≤ X + 1 → B ≤ g y) →
      ∀ x : E, ‖x‖ ≤ X → ∀ p : E, ‖p‖ ≤ P → ∀ y : E, R ≤ ‖y‖ →
        g y - inner ℝ p (y - x) ≤ g x - 1 := by
  obtain ⟨R, hR, htail⟩ := quadratic_tail (a + P * X) b P (B - 1) hb
  refine ⟨max R X, lt_of_lt_of_le hR (le_max_left _ _), le_max_right _ _, ?_⟩
  intro g hupper hlower x hx p hp y hy
  have hinner : -inner ℝ p (y - x) ≤ P * (‖y‖ + X) := by
    calc
      -inner ℝ p (y - x) ≤ |inner ℝ p (y - x)| := neg_le_abs _
      _ ≤ ‖p‖ * ‖y - x‖ := abs_real_inner_le_norm _ _
      _ ≤ P * (‖y‖ + X) := mul_le_mul hp
        ((norm_sub_le _ _).trans (add_le_add le_rfl hx)) (norm_nonneg _) hP
  have ht := htail ‖y‖ ((le_max_left _ _).trans hy)
  have hgy := hupper y
  have hB := hlower x (by linarith)
  nlinarith

/-- The minimizing slope and maximizing positions can be restricted to fixed compact balls. -/
lemma dualEnvelope_compact_minimax (a b B X : ℝ) (hb : 0 < b) :
    ∃ P R : ℝ, 0 < P ∧ 0 < R ∧ X ≤ R ∧
      ∀ g : E → ℝ, Continuous g → (∀ y, g y ≤ a - b * ‖y‖ ^ 2) →
      (∀ y, ‖y‖ ≤ X + 1 → B ≤ g y) → ∀ x : E, ‖x‖ ≤ X →
      ∃ p ∈ Metric.closedBall (0 : E) P,
        (∀ q, dualEnvelope g x p ≤ dualEnvelope g x q) ∧
        dualEnvelope g x p = sInf ((fun q =>
          sSup ((fun y => g y - inner ℝ q (y - x)) '' Metric.closedBall 0 R)) ''
            Metric.closedBall (0 : E) P) ∧
        (∀ q ∈ Metric.closedBall (0 : E) P,
          dualEnvelope g x q = sSup ((fun y => g y - inner ℝ q (y - x)) ''
            Metric.closedBall (0 : E) R)) := by
  let P := max 1 (a - B + 1)
  have hP : 0 < P := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨R, hR, hXR, hcut⟩ := exists_uniform_dual_cutoff_of_bounds (E := E) a b B X P hb hP.le
  refine ⟨P, R, hP, hR, hXR, ?_⟩
  intro g hc hupper hlower x hx
  obtain ⟨p, hmin⟩ := dualEnvelope_exists_min hc hb hupper x
  have hpbound := norm_dualEnvelope_minimizer_le hc hb hupper hlower hx hmin
  have hp : p ∈ Metric.closedBall (0 : E) P := by
    simp only [Metric.mem_closedBall, dist_zero_right]
    exact hpbound.trans ((by linarith : a - B ≤ a - B + 1).trans (le_max_right _ _))
  have hrestrict : ∀ q ∈ Metric.closedBall (0 : E) P,
      dualEnvelope g x q = sSup ((fun y => g y - inner ℝ q (y - x)) '' Metric.closedBall (0 : E) R) := by
    intro q hq
    apply dualEnvelope_eq_compact_sup hc hR.le (hx.trans hXR) (hcut g hupper hlower x hx)
    simpa only [Metric.mem_closedBall, dist_zero_right] using hq
  let F := fun q => sSup ((fun y => g y - inner ℝ q (y - x)) '' Metric.closedBall (0 : E) R)
  have hcont : Continuous F := (isCompact_closedBall (0 : E) R).continuous_sSup (by fun_prop)
  have hbounded : BddBelow (F '' Metric.closedBall (0 : E) P) :=
    (isCompact_closedBall (0 : E) P).bddBelow_image hcont.continuousOn
  refine ⟨p, hp, hmin, ?_, hrestrict⟩
  apply le_antisymm
  · change dualEnvelope g x p ≤ sInf (F '' Metric.closedBall (0 : E) P)
    refine le_csInf ?_ ?_
    · exact ⟨F p, ⟨p, hp, rfl⟩⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact (hmin q).trans_eq (hrestrict q hq)
  · rw [hrestrict p hp]
    exact csInf_le hbounded ⟨p, hp, rfl⟩

end Submission.Obl.iharm_barycentric_regular
