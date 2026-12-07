import Submission.Port.RealIrreducible
import Submission.Obl.symmetric_basin_polynomial_correspondence.EscapeAccess

namespace Submission.Obl.symmetric_basin_polynomial_correspondence

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate
open Submission.Obl.basin_graph_saturation_local_equations
open Submission.Obl.root_parabolic_basin_boettcher (Escapes)

variable {c z : ℂ} {U : Set ℂ} {E : OpenPartialHomeomorph ℂ ℂ}

private lemma log_access_halfDisc (h : BasinConjugacy c z U E)
    {b : OpenPartialHomeomorph ℂ ℂ} (hb : IsBoettcher c b)
    {V : Set ℂ} (hVo : IsOpen V) (hzV : z ∈ V) {ξ : ℂ} (hξ : ξ ∈ anglesAt b z) :
    ∃ δ > (0 : ℝ), ∀ Z : ℂ, 0 < Z.re → ‖Z‖ < δ → b.symm (ξ * Complex.exp Z) ∈ V := by
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.mp hVo z hzV
  obtain ⟨d, hd, hdb⟩ := hb.symm_near_landing h.injective h.period h.minimal h.multiplier h.simple
    h.converges hξ.1 hξ.2 ε hε
  have hexp : ContinuousAt (fun Z : ℂ => ξ * Complex.exp Z) 0 := by fun_prop
  have hnear : ∀ᶠ Z : ℂ in 𝓝 0, dist (ξ * Complex.exp Z) ξ < d := by
    have he := hexp.tendsto (ball_mem_nhds (ξ * Complex.exp 0) hd)
    change ∀ᶠ Z : ℂ in 𝓝 0, dist (ξ * Complex.exp Z) (ξ * Complex.exp 0) < _ at he
    simpa only [Complex.exp_zero, mul_one] using he
  obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  refine ⟨δ, hδ, fun Z hZ hZn => hεV (mem_ball.mpr (hdb _ ?_ ?_))⟩
  · rw [norm_mul, hξ.1, one_mul, Complex.norm_exp]
    exact Real.one_lt_exp_iff.mpr hZ
  · simpa only [dist_eq_norm] using hδb Z (mem_ball_zero_iff.mpr hZn)

/-- A qualitative escape-preserving conjugacy has the exact Böttcher rotation formula
throughout a small half-disc at each access. -/
theorem BasinConjugacy.box_formula_one_of_escapes (h : BasinConjugacy c z U E)
    {b : OpenPartialHomeomorph ℂ ℂ} (hb : IsBoettcher c b)
    {V : Set ℂ} (hVo : IsOpen V) (hzV : z ∈ V) (hVS : V ⊆ E.source)
    (hesc : ∀ w ∈ V, Escapes c w → Escapes (conj c) (E w))
    {ξ : ℂ} (hξ : ξ ∈ anglesAt b z) :
    ∃ δ > (0 : ℝ), ∃ θ : ℂ, θ ^ 1023 = 1 ∧ ∀ Z : ℂ, 0 < Z.re → ‖Z‖ < δ →
      b.symm (ξ * Complex.exp Z) ∈ V ∧
      E (b.symm (ξ * Complex.exp Z)) = (conjBoettcher b).symm (θ * (ξ * Complex.exp Z)) := by
  obtain ⟨r, hr, θ, hθ, hrot⟩ := h.horodisc_formula_of_escapes hb hVo hzV hesc hξ
  obtain ⟨δ, hδ, hδV⟩ := log_access_halfDisc h hb hVo hzV hξ
  let H : Set ℂ := {Z : ℂ | 0 < Z.re} ∩ ball 0 δ
  have hHc : IsPreconnected H :=
    ((convex_halfSpace_re_gt 0).inter (convex_ball 0 δ)).isPreconnected
  have hζ : ∀ Z ∈ H, 1 < ‖ξ * Complex.exp Z‖ := by
    intro Z hZ
    rw [norm_mul, hξ.1, one_mul, Complex.norm_exp]
    exact Real.one_lt_exp_iff.mpr hZ.1
  have hwV : ∀ Z ∈ H, b.symm (ξ * Complex.exp Z) ∈ V :=
    fun Z hZ => hδV Z hZ.1 (mem_ball_zero_iff.mp hZ.2)
  have hEesc : ∀ Z ∈ H, Escapes (conj c) (E (b.symm (ξ * Complex.exp Z))) :=
    fun Z hZ => hesc _ (hwV Z hZ) (hb.symm_escapes (hζ Z hZ))
  have hEa := h.conjugacy_props.2.2.2.1
  have hf : AnalyticOnNhd ℂ
      (fun Z => conjBoettcher b (E (b.symm (ξ * Complex.exp Z)))) H := by
    intro Z hZ
    have h1 : AnalyticAt ℂ (fun Z => ξ * Complex.exp Z) Z :=
      analyticAt_const.mul analyticAt_cexp
    have h2 := hb.symm_analytic _ (by rw [hb.target_eq]; exact hζ Z hZ)
    have h3 := hEa _ (hVS (hwV Z hZ))
    have h4 := hb.conjugate.analytic _ (hb.conjugate.mem_source (hEesc Z hZ))
    have h12 : AnalyticAt ℂ (fun Z => b.symm (ξ * Complex.exp Z)) Z :=
      h2.comp (f := fun Z : ℂ => ξ * Complex.exp Z) h1
    have h123 : AnalyticAt ℂ (fun Z => E (b.symm (ξ * Complex.exp Z))) Z :=
      h3.comp (f := fun Z : ℂ => b.symm (ξ * Complex.exp Z)) h12
    exact h4.comp (f := fun Z : ℂ => E (b.symm (ξ * Complex.exp Z))) h123
  have hg : AnalyticOnNhd ℂ (fun Z => θ * (ξ * Complex.exp Z)) H := fun Z _ =>
    analyticAt_const.mul (analyticAt_const.mul analyticAt_cexp)
  let t : ℝ := min r δ / 2
  have ht : 0 < t := by positivity
  have htr : t < 2 * r := by
    have := min_le_left r δ
    dsimp [t]
    linarith
  have htδ : t < δ := by
    have := min_le_right r δ
    dsimp [t]
    linarith
  have htH : (t : ℂ) ∈ H := ⟨by simpa using ht, by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    exact htδ⟩
  have htB : (t : ℂ) ∈ ball (r : ℂ) r := mem_horodisc_of_real ht htr
  have heq := hf.eqOn_of_preconnected_of_eventuallyEq hg hHc htH
    (Filter.eventually_of_mem (isOpen_ball.mem_nhds htB) fun Z hZ => hrot Z hZ)
  refine ⟨δ, hδ, θ, hθ, fun Z hZ hZn => ?_⟩
  have hZH : Z ∈ H := ⟨hZ, mem_ball_zero_iff.mpr hZn⟩
  refine ⟨hwV Z hZH, ?_⟩
  have heqZ : conjBoettcher b (E (b.symm (ξ * Complex.exp Z))) =
      θ * (ξ * Complex.exp Z) := heq hZH
  rw [← heqZ]
  exact ((conjBoettcher b).left_inv (hb.conjugate.mem_source (hEesc Z hZH))).symm

/-- Qualitative escape preservation gives a common radius for all finitely many accesses. -/
theorem BasinConjugacy.box_formula_of_escapes (h : BasinConjugacy c z U E)
    {b : OpenPartialHomeomorph ℂ ℂ} (hb : IsBoettcher c b)
    {V : Set ℂ} (hVo : IsOpen V) (hzV : z ∈ V) (hVS : V ⊆ E.source)
    (hesc : ∀ w ∈ V, Escapes c w → Escapes (conj c) (E w)) :
    ∃ δ > (0 : ℝ), ∀ ξ ∈ anglesAt b z, ∃ θ : ℂ, θ ^ 1023 = 1 ∧
      ∀ Z : ℂ, 0 < Z.re → ‖Z‖ < δ → b.symm (ξ * Complex.exp Z) ∈ V ∧
        E (b.symm (ξ * Complex.exp Z)) = (conjBoettcher b).symm (θ * (ξ * Complex.exp Z)) := by
  have hF : Differentiable ℂ ((Tantibar c)^[10]) := by
    simpa using Submission.Obl.parabolic_boundary_conjugacy_germs.differentiable_tantibar_ten_mul c 1
  have hfin := (hb.anglesAt_finite_periodic h.injective h.period h.minimal h.multiplier h.simple
    h.converges hF).1
  have hall := fun ξ hξ => h.box_formula_one_of_escapes hb hVo hzV hVS hesc (ξ := ξ) hξ
  choose! d hd θ hθ hf using hall
  obtain ⟨δ, hδ, hδd⟩ := exists_pos_le_of_finite hfin d hd
  exact ⟨δ, hδ, fun ξ hξ => ⟨θ ξ, hθ ξ hξ, fun Z hZ hZn =>
    hf ξ hξ Z hZ (lt_of_lt_of_le hZn (hδd ξ hξ))⟩⟩


/-- For a symmetric conjugacy, qualitative escape preservation implies equality of the two
Green functions on a neighbourhood of the parabolic point. -/
theorem BasinConjugacy.green_eq_eventually_of_escapes (h : BasinConjugacy c z U E)
    {b : OpenPartialHomeomorph ℂ ℂ} (hb : IsBoettcher c b)
    {V : Set ℂ} (hVo : IsOpen V) (hzV : z ∈ V) (hVS : V ⊆ E.source)
    (hesc : ∀ w ∈ V, Escapes c w → Escapes (conj c) (E w)) :
    ∀ᶠ w in 𝓝 z, green (conj c) (conjBoettcher b) (E w) = green c b w := by
  obtain ⟨δ, hδ, hbox⟩ := h.box_formula_of_escapes hb hVo hzV hVS hesc
  obtain ⟨r, hr, hcover⟩ := box_covering h.injective h.period h.minimal h.multiplier h.simple
    h.converges hb hδ
  obtain ⟨hclU, hSc, hEt, hEa, hEsa, hEU, hEz, hEi, hEc⟩ := h.conjugacy_props
  have hzS : z ∈ E.source := hVS hzV
  have hRc : ContinuousAt (fun w => conj (E w)) z :=
    Complex.continuous_conj.continuousAt.comp (hEa z hzS).continuousAt
  have hRz : conj (E z) = z := by rw [hEz, Complex.conj_conj]
  have hRt : Tendsto (fun w => conj (E w)) (𝓝 z) (𝓝 z) := by
    simpa only [hRz] using hRc.tendsto
  filter_upwards [ball_mem_nhds z hr, hVo.mem_nhds hzV, hRt (hVo.mem_nhds hzV)]
    with w hwr hwV hRwV
  by_cases hw : Escapes c w
  · obtain ⟨ξ, hξ, Z, hZre, hZn, hbw⟩ := hcover w hwr hw
    obtain ⟨θ, hθ, hθf⟩ := hbox ξ hξ
    have hθnorm : ‖θ‖ = 1 := by
      apply (pow_left_inj₀ (norm_nonneg θ) (zero_le_one : (0 : ℝ) ≤ 1)
        (by norm_num : (1023 : ℕ) ≠ 0)).mp
      rw [← norm_pow, hθ, norm_one, one_pow]
    have hζ : 1 < ‖ξ * Complex.exp Z‖ := by rw [← hbw]; exact hb.one_lt_norm hw
    have hθζ : 1 < ‖θ * (ξ * Complex.exp Z)‖ := by rw [norm_mul, hθnorm, one_mul]; exact hζ
    have hws : b.symm (ξ * Complex.exp Z) = w := by
      rw [← hbw]
      exact b.left_inv (hb.mem_source hw)
    have he := (hθf Z hZre hZn).2
    rw [hws] at he
    rw [green_of_escapes (hesc w hwV hw), green_of_escapes hw, he,
      hb.conjugate.apply_symm hθζ, norm_mul, hθnorm, one_mul, hbw]
  · have hEw : ¬ Escapes (conj c) (E w) := by
      intro he
      have hRw : Escapes c (conj (E w)) := escapes_conjParam_iff.mp he
      have hERw := hesc _ hRwV hRw
      have hback : Escapes c (conj (E (conj (E w)))) := escapes_conjParam_iff.mp hERw
      rw [hEi w (hVS hwV)] at hback
      exact hw hback
    rw [green_of_not_escapes hEw, green_of_not_escapes hw]

/-- A neighbourhood on which the basin conjugacy preserves escaping points suffices for
all polynomial witnesses of the frozen obligation. -/
theorem BasinConjugacy.witnesses_of_preserves_escapes (h : BasinConjugacy c z U E)
    {b : OpenPartialHomeomorph ℂ ℂ} (hb : IsBoettcher c b)
    {V : Set ℂ} (hVo : IsOpen V) (hzV : z ∈ V) (hVS : V ⊆ E.source)
    (hesc : ∀ w ∈ V, Escapes c w → Escapes (conj c) (E w)) :
    ∃ P Q₁ Q₂ : Polynomial ℂ, 0 < Q₁.natDegree ∧ Q₁.natDegree = Q₂.natDegree ∧
      (∀ w : ℂ, (Tantibar c)^[10] (Q₁.eval w) = Q₁.eval (P.eval w)) ∧
      (∀ w : ℂ, (Tantibar (conj c))^[10] (Q₂.eval w) = Q₂.eval (P.eval w)) := by
  obtain ⟨r, hr, hrg⟩ := Metric.eventually_nhds_iff_ball.mp
    (h.green_eq_eventually_of_escapes hb hVo hzV hVS hesc)
  exact h.witnesses_of_green_comparison hb (isOpen_ball.inter E.open_source)
    ⟨mem_ball_self hr, hVS hzV⟩ inter_subset_right (A := 1) (B := 1) one_pos
    (fun w hw => by rw [hrg w hw.1]; simp)

end Submission.Obl.symmetric_basin_polynomial_correspondence
