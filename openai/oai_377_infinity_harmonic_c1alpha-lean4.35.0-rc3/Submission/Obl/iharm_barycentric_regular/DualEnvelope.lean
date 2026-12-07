import Submission.Obl.iharm_barycentric_regular.CompactConvexHull
import Submission.Obl.iharm_barycentric_regular.AffineMajorant

/-!
Written on o011 branch x0029 for this child of Proposition 5.4.

# Dual envelopes of functions with quadratic decay

Uniform spatial cutoffs, continuity and a minimizing supporting slope.
-/

open scoped BigOperators Topology
open Set Filter

namespace Submission.Obl.iharm_barycentric_regular

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The dual affine-majorant functional for a spatial function `g`. -/
noncomputable def dualEnvelope (g : E → ℝ) (x p : E) : ℝ :=
  sSup (Set.range (fun y => g y - inner ℝ p (y - x)))

lemma quadratic_tail (a b P d : ℝ) (hb : 0 < b) :
    ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, R ≤ r → a - b * r ^ 2 + P * r ≤ d := by
  let R := max 1 (max ((P + 1) / b) (a - d))
  refine ⟨R, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro r hr
  have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
  have hrP : (P + 1) / b ≤ r := (le_max_left _ _).trans ((le_max_right _ _).trans hr)
  have hrd : a - d ≤ r := (le_max_right _ _).trans ((le_max_right _ _).trans hr)
  have hbr : P + 1 ≤ r * b := (div_le_iff₀ hb).1 hrP
  have hm := mul_le_mul_of_nonneg_right hbr (by linarith : 0 ≤ r)
  nlinarith

lemma exists_uniform_dual_cutoff {g : E → ℝ} {a b P : ℝ}
    (hb : 0 < b) (hP : 0 ≤ P) (hg : ∀ y, g y ≤ a - b * ‖y‖ ^ 2) (x : E) :
    ∃ R : ℝ, 0 < R ∧ ‖x‖ ≤ R ∧
      ∀ p : E, ‖p‖ ≤ P → ∀ y : E, R ≤ ‖y‖ →
        g y - inner ℝ p (y - x) ≤ g x - 1 := by
  obtain ⟨R, hR, htail⟩ := quadratic_tail (a + P * ‖x‖) b P (g x - 1) hb
  refine ⟨max R ‖x‖, lt_of_lt_of_le hR (le_max_left _ _), le_max_right _ _, ?_⟩
  intro p hp y hy
  have hinner : -inner ℝ p (y - x) ≤ P * (‖y‖ + ‖x‖) := by
    calc
      -inner ℝ p (y - x) ≤ |inner ℝ p (y - x)| := neg_le_abs _
      _ ≤ ‖p‖ * ‖y - x‖ := abs_real_inner_le_norm _ _
      _ ≤ P * (‖y‖ + ‖x‖) :=
        mul_le_mul hp (norm_sub_le _ _) (norm_nonneg _) hP
  have ht := htail ‖y‖ ((le_max_left _ _).trans hy)
  have hgy := hg y
  nlinarith

variable [FiniteDimensional ℝ E]

lemma dualEnvelope_eq_compact_sup {g : E → ℝ} (hc : Continuous g)
    {x : E} {R P : ℝ} (hR : 0 ≤ R) (hx : ‖x‖ ≤ R)
    (hcut : ∀ p : E, ‖p‖ ≤ P → ∀ y : E, R ≤ ‖y‖ →
      g y - inner ℝ p (y - x) ≤ g x - 1)
    {p : E} (hp : ‖p‖ ≤ P) :
    dualEnvelope g x p = sSup ((fun y => g y - inner ℝ p (y - x)) '' Metric.closedBall 0 R) := by
  let f := fun y => g y - inner ℝ p (y - x)
  have hf : Continuous f := by fun_prop
  have hK := isCompact_closedBall (0 : E) R
  have hxK : x ∈ Metric.closedBall (0 : E) R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  have hbound := hK.bddAbove_image hf.continuousOn
  have hsup : ∀ y, f y ≤ sSup (f '' Metric.closedBall 0 R) := by
    intro y
    by_cases hy : ‖y‖ ≤ R
    · exact le_csSup hbound ⟨y, by simpa using hy, rfl⟩
    · have ht := hcut p hp y (le_of_lt (lt_of_not_ge hy))
      have hx' : f x ≤ sSup (f '' Metric.closedBall 0 R) := le_csSup hbound ⟨x, hxK, rfl⟩
      have hfx : f x = g x := by simp [f]
      rw [hfx] at hx'
      exact (ht.trans (by linarith : g x - 1 ≤ g x)).trans hx'
  apply le_antisymm
  · exact csSup_le (Set.range_nonempty f) (by rintro _ ⟨y, rfl⟩; exact hsup y)
  · exact csSup_le (Set.Nonempty.image _ ⟨x, hxK⟩) (by
      rintro _ ⟨y, hy, rfl⟩
      exact le_csSup ⟨_, by rintro _ ⟨z, rfl⟩; exact hsup z⟩ ⟨y, rfl⟩)

lemma continuous_dualEnvelope {g : E → ℝ} (hc : Continuous g)
    {a b : ℝ} (hb : 0 < b) (hg : ∀ y, g y ≤ a - b * ‖y‖ ^ 2) (x : E) :
    Continuous (dualEnvelope g x) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  obtain ⟨R, hR, hx, hcut⟩ := exists_uniform_dual_cutoff hb (by positivity : 0 ≤ ‖p₀‖ + 1) hg x
  let F : E → ℝ := fun p =>
    sSup ((fun y => g y - inner ℝ p (y - x)) '' Metric.closedBall (0 : E) R)
  have hF : Continuous F :=
    (isCompact_closedBall (0 : E) R).continuous_sSup (by fun_prop)
  have heq : dualEnvelope g x =ᶠ[𝓝 p₀] F := by
    filter_upwards [Metric.ball_mem_nhds p₀ (by norm_num : (0 : ℝ) < 1)] with p hp
    apply dualEnvelope_eq_compact_sup hc hR.le hx hcut
    have hp' : ‖p - p₀‖ < 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using hp
    calc
      ‖p‖ = ‖(p - p₀) + p₀‖ := by congr 1; abel
      _ ≤ ‖p - p₀‖ + ‖p₀‖ := norm_add_le _ _
      _ ≤ ‖p₀‖ + 1 := by linarith
  exact (continuousAt_congr heq).2 hF.continuousAt


lemma dualEnvelope_exists_max {g : E → ℝ} (hc : Continuous g)
    {a b : ℝ} (hb : 0 < b) (hg : ∀ y, g y ≤ a - b * ‖y‖ ^ 2) (x p : E) :
    ∃ y : E, dualEnvelope g x p = g y - inner ℝ p (y - x) ∧
      ∀ z : E, g z - inner ℝ p (z - x) ≤ g y - inner ℝ p (y - x) := by
  obtain ⟨R, hR, hx, hcut⟩ := exists_uniform_dual_cutoff hb (norm_nonneg p) hg x
  let f := fun y => g y - inner ℝ p (y - x)
  have hf : Continuous f := by fun_prop
  have hxK : x ∈ Metric.closedBall (0 : E) R := by simpa using hx
  obtain ⟨y, hy, heq, hmax⟩ := (isCompact_closedBall (0 : E) R).exists_sSup_image_eq_and_ge
    ⟨x, hxK⟩ hf.continuousOn
  have hdual := dualEnvelope_eq_compact_sup hc hR.le hx hcut (le_refl ‖p‖)
  refine ⟨y, hdual.trans heq, ?_⟩
  intro z
  by_cases hz : ‖z‖ ≤ R
  · exact hmax z (by simpa using hz)
  · have h := hcut p (le_refl ‖p‖) z (le_of_not_ge hz)
    have hxy := hmax x hxK
    dsimp [f] at hxy
    simp only [sub_self, inner_zero_right, sub_zero] at hxy
    exact (h.trans (by linarith : g x - 1 ≤ g x)).trans hxy

lemma le_dualEnvelope {g : E → ℝ} (hc : Continuous g)
    {a b : ℝ} (hb : 0 < b) (hg : ∀ y, g y ≤ a - b * ‖y‖ ^ 2) (x p y : E) :
    g y - inner ℝ p (y - x) ≤ dualEnvelope g x p := by
  obtain ⟨z, hz, hmax⟩ := dualEnvelope_exists_max hc hb hg x p
  rw [hz]
  exact hmax y

lemma dualEnvelope_slope_lower {g : E → ℝ} (hc : Continuous g)
    {a b : ℝ} (hb : 0 < b) (hg : ∀ y, g y ≤ a - b * ‖y‖ ^ 2) (x : E) :
    ∃ B : ℝ, ∀ p : E, ‖p‖ + B ≤ dualEnvelope g x p := by
  obtain ⟨y₀, hy₀, hmin⟩ := (isCompact_closedBall x (1 : ℝ)).exists_isMinOn
    ⟨x, Metric.mem_closedBall_self (by norm_num)⟩ hc.continuousOn
  refine ⟨g y₀, ?_⟩
  intro p
  by_cases hp : p = 0
  · subst p
    have hxx : g x ≤ dualEnvelope g x 0 := by simpa using le_dualEnvelope hc hb hg x 0 x
    have hminx : g y₀ ≤ g x := hmin (Metric.mem_closedBall_self (by norm_num))
    simpa using hminx.trans hxx
  · have hn : 0 < ‖p‖ := norm_pos_iff.mpr hp
    let y := x - ‖p‖⁻¹ • p
    have hy : y ∈ Metric.closedBall x (1 : ℝ) := by
      simpa only [Metric.mem_closedBall, dist_eq_norm, y, sub_sub_cancel_left,
        norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
        using (le_refl (1 : ℝ))
    have hi : inner ℝ p (y - x) = -‖p‖ := by
      simp only [y, sub_sub_cancel_left, inner_neg_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      field_simp
    have hbound := le_dualEnvelope hc hb hg x p y
    rw [hi] at hbound
    have hmin' : g y₀ ≤ g y := hmin hy
    linarith

lemma dualEnvelope_exists_min {g : E → ℝ} (hc : Continuous g)
    {a b : ℝ} (hb : 0 < b) (hg : ∀ y, g y ≤ a - b * ‖y‖ ^ 2) (x : E) :
    ∃ p : E, ∀ q : E, dualEnvelope g x p ≤ dualEnvelope g x q := by
  have hcont := continuous_dualEnvelope hc hb hg x
  obtain ⟨B, hlower⟩ := dualEnvelope_slope_lower hc hb hg x
  let R := max 1 (dualEnvelope g x 0 - B + 1)
  have hR : 0 ≤ R := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  obtain ⟨p, hp, hmin⟩ := (isCompact_closedBall (0 : E) R).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hR⟩ hcont.continuousOn
  refine ⟨p, ?_⟩
  intro q
  by_cases hq : q ∈ Metric.closedBall (0 : E) R
  · exact hmin hq
  · have hn : R < ‖q‖ := by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hq
    have h0 : dualEnvelope g x p ≤ dualEnvelope g x 0 := hmin (Metric.mem_closedBall_self hR)
    have hl := hlower q
    have hR' : dualEnvelope g x 0 - B + 1 ≤ R := le_max_right _ _
    linarith

end Submission.Obl.iharm_barycentric_regular
