import Submission.Approximation

open Set

namespace Submission.ExternalEscape

open Approximation Helpers

/-- Parameters whose critical orbit has crossed the radius-two escape
circle by the specified iterate. -/
def escapeLocus (n : ℕ) : Set ℂ :=
  {c : ℂ | 2 < ‖orbit c n‖}

theorem escapeLocus_eq_compl_escapeSet (n : ℕ) :
    escapeLocus n = (escapeSet n)ᶜ := by
  ext c
  simp [escapeLocus, escapeSet]

theorem isOpen_escapeLocus (n : ℕ) :
    IsOpen (escapeLocus n) := by
  rw [escapeLocus_eq_compl_escapeSet]
  exact (isClosed_escapeSet n).isOpen_compl

theorem escapeLocus_mono :
    Monotone escapeLocus := by
  intro m n hmn
  rw [escapeLocus_eq_compl_escapeSet, escapeLocus_eq_compl_escapeSet]
  exact compl_subset_compl.mpr (escapeSet_antitone hmn)

theorem compl_mandelbrot_eq_iUnion_escapeLocus :
    LeanEval.ComplexAnalysis.MandelbrotProblem.Mandelbrotᶜ =
      ⋃ n : ℕ, escapeLocus n := by
  rw [mandelbrot_eq_iInter_escapeSet, compl_iInter]
  simp only [escapeLocus_eq_compl_escapeSet]

/-- Every compact family of escaping parameters crosses the radius-two
circle at one common iterate.  This is the uniform-escape input needed for
locally uniform external-coordinate limits. -/
theorem exists_uniform_escape_iterate_of_isCompact
    {K : Set ℂ} (hK : IsCompact K)
    (hKM :
      K ⊆ LeanEval.ComplexAnalysis.MandelbrotProblem.Mandelbrotᶜ) :
    ∃ n : ℕ, K ⊆ escapeLocus n := by
  have hcover : K ⊆ ⋃ n : ℕ, escapeLocus n := by
    rw [← compl_mandelbrot_eq_iUnion_escapeLocus]
    exact hKM
  obtain ⟨s, hs⟩ :=
    hK.elim_finite_subcover escapeLocus isOpen_escapeLocus hcover
  by_cases hs_empty : s = ∅
  · subst s
    refine ⟨0, fun c hc ↦ ?_⟩
    have := hs hc
    simp at this
  · let n := s.max' (Finset.nonempty_iff_ne_empty.mpr hs_empty)
    refine ⟨n, hs.trans ?_⟩
    intro c hc
    simp only [mem_iUnion] at hc
    obtain ⟨m, hm, hcm⟩ := hc
    exact escapeLocus_mono (s.le_max' m hm) hcm

/-- On a nonempty compact family outside the Mandelbrot set, the common
escape can be strengthened to a uniform geometric lower bound. -/
theorem exists_uniform_geometric_escape_of_isCompact
    {K : Set ℂ} (hK : IsCompact K) (hKne : K.Nonempty)
    (hKM :
      K ⊆ LeanEval.ComplexAnalysis.MandelbrotProblem.Mandelbrotᶜ) :
    ∃ n : ℕ, ∃ a : ℝ, 2 < a ∧
      ∀ c ∈ K, ∀ j : ℕ,
        a * (a - 1) ^ j ≤ ‖orbit c (n + j)‖ := by
  obtain ⟨n, hn⟩ :=
    exists_uniform_escape_iterate_of_isCompact hK hKM
  obtain ⟨x, hxK, hxMin⟩ :=
    hK.exists_isMinOn hKne (continuous_orbit n).norm.continuousOn
  let a := ‖orbit x n‖
  have ha : 2 < a := hn hxK
  refine ⟨n, a, ha, ?_⟩
  intro c hcK j
  have hbase : a ≤ ‖orbit c n‖ := hxMin hcK
  induction j with
  | zero =>
      simpa using hbase
  | succ j ih =>
      let r := ‖orbit c (n + j)‖
      let p := (a - 1) ^ j
      have halambda : 1 < a - 1 := by linarith
      have hp : 1 ≤ p := by
        dsimp [p]
        exact one_le_pow₀ (le_of_lt halambda)
      have hpa : a ≤ a * p := by
        calc
          a = a * 1 := by ring
          _ ≤ a * p :=
            mul_le_mul_of_nonneg_left hp (by linarith : 0 ≤ a)
      have hra : a ≤ r := hpa.trans ih
      have hrpos : 0 ≤ r := by
        dsimp [r]
        positivity
      have hrescape : 2 < r := ha.trans_le hra
      have hc_le : ‖c‖ ≤ r := by
        dsimp [r]
        exact norm_parameter_le_orbit_of_orbit_two_lt hrescape
      have hscale :
          a * p * (a - 1) ≤ r * (a - 1) := by
        gcongr
      have hquadratic :
          r * (a - 1) ≤ r ^ 2 - r := by
        have hfactor :
            0 ≤ r * (r - a) :=
          mul_nonneg hrpos (sub_nonneg.mpr hra)
        nlinarith
      have hparameter :
          r ^ 2 - r ≤ r ^ 2 - ‖c‖ := by linarith
      have hnext :
          r ^ 2 - ‖c‖ ≤ ‖orbit c (n + (j + 1))‖ := by
        have :=
          norm_sq_sub_norm_le_norm_Tc c (orbit c (n + j))
        simpa only [r, LeanEval.ComplexAnalysis.MandelbrotProblem.Tc,
          ← Nat.add_assoc, orbit_succ] using this
      rw [pow_succ]
      simpa only [mul_assoc] using
        hscale.trans (hquadratic.trans (hparameter.trans hnext))

/-- Uniform escape also holds on a compact neighborhood of every individual
escaping parameter. -/
theorem exists_closedBall_uniform_escape
    {c : ℂ}
    (hc :
      c ∉ LeanEval.ComplexAnalysis.MandelbrotProblem.Mandelbrot) :
    ∃ ε : ℝ, 0 < ε ∧
      ∃ n : ℕ, Metric.closedBall c ε ⊆ escapeLocus n := by
  have hopen :
      IsOpen
        LeanEval.ComplexAnalysis.MandelbrotProblem.Mandelbrotᶜ :=
    Helpers.isClosed_mandelbrot.isOpen_compl
  obtain ⟨ε, hε, hball⟩ :=
    Metric.isOpen_iff.mp hopen c hc
  refine ⟨ε / 2, half_pos hε, ?_⟩
  apply exists_uniform_escape_iterate_of_isCompact
    (isCompact_closedBall c (ε / 2))
  exact
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball

end Submission.ExternalEscape
