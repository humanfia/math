import Submission.Obl.hs304_smooth_identity_chart.ExpCoord.Smooth

/-!
# A smooth identity chart from exponential coordinates

From one-parameter curves `γ` and a local parametrisation `e` (the hypotheses of the frozen
statement `Submission.hs304_smooth_identity_chart`) we build `LocalExp`, and from it the chart
`c = log` on a small ball: the local multiplication is the local group law `mu` (smooth by
`contDiffOn_mu`), inversion is `v ↦ -v`, and conjugation by `g` is `Ad g` near `0`.
-/

open Filter Topology Metric Set
open scoped ContDiff

set_option linter.unusedSectionVars false

namespace Submission.Obl.hs304_smooth_identity_chart

namespace LocalExp

variable {L G : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [Group G] [TopologicalSpace G]

/-- `LocalExp` from one-parameter curves `γ` and a local parametrisation `e = γ · 1`. -/
noncomputable def ofCurves (γ : L → ℝ → G) (e : OpenPartialHomeomorph L G) (r B : ℝ)
    (hγc : Continuous (fun p : L × ℝ => γ p.1 p.2))
    (hγadd : ∀ v s t, γ v (s + t) = γ v s * γ v t) (hγ0 : ∀ t, γ 0 t = 1)
    (hγsmul : ∀ v s t, γ (s • v) t = γ v (s * t))
    (hclass : ∀ φ : ℝ → G, Continuous φ → (∀ s t, φ (s + t) = φ s * φ t) →
      ∃! v : L, ∀ t, φ t = γ v t)
    (htrotter : ∀ v w t, Tendsto (fun n : ℕ => (γ v (t / ((n + 1 : ℕ) : ℝ)) *
      γ w (t / ((n + 1 : ℕ) : ℝ))) ^ (n + 1)) atTop (𝓝 (γ (v + w) t)))
    (heγ : ∀ v ∈ e.source, e v = γ v 1) (hr : 0 < r) (hball : ball 0 r ⊆ e.source)
    (hprod : ∀ v w : L, ‖v‖ < r → ‖w‖ < r →
      e v * e w ∈ e.target ∧ ‖e.symm (e v * e w) - (v + w)‖ ≤ B * ‖v‖ * ‖w‖) :
    LocalExp L G where
  exp := fun v => γ v 1
  continuous_exp := hγc.comp (continuous_id.prodMk continuous_const)
  exp_add_smul := fun X s t => by
    simp only [hγsmul, mul_one, hγadd]
  exists_eq_exp_smul := fun φ hφ hadd => by
    obtain ⟨v, hv, -⟩ := hclass φ hφ hadd
    exact ⟨v, fun t => by rw [hv t, hγsmul, mul_one]⟩
  r := min r 1
  r_pos := lt_min hr one_pos
  r_le_one := min_le_right _ _
  injOn := by
    intro X hX Y hY hXY
    have hX' : X ∈ e.source := hball (ball_subset_ball (min_le_left _ _) hX)
    have hY' : Y ∈ e.source := hball (ball_subset_ball (min_le_left _ _) hY)
    apply e.injOn hX' hY'
    simp only at hXY
    rw [heγ X hX', heγ Y hY', hXY]
  image_mem_nhds := fun ε hε => by
    have hU : ball (0 : L) (min ε r) ⊆ e.source := (ball_subset_ball (min_le_right _ _)).trans hball
    have h0 : (0 : L) ∈ ball (0 : L) (min ε r) := mem_ball_self (lt_min hε hr)
    have hopen := e.isOpen_image_of_subset_source isOpen_ball hU
    have h1 : e 0 = 1 := by rw [heγ 0 (hU h0), hγ0]
    refine Filter.mem_of_superset (hopen.mem_nhds ⟨0, h0, h1⟩) ?_
    rintro _ ⟨X, hX, rfl⟩
    exact ⟨X, ball_subset_ball (min_le_left _ _) hX, (heγ X (hU hX)).symm⟩
  trotter := fun X Y => by
    have h := htrotter X Y 1
    rw [← Filter.tendsto_add_atTop_iff_nat 1]
    convert h using 2 with n
    simp only [hγsmul, mul_one, one_div]
  C := max B 1
  one_le_C := le_max_right _ _
  c11 := fun X Y hX hY => by
    have hX' : ‖X‖ < r := lt_of_lt_of_le hX (min_le_left _ _)
    have hY' : ‖Y‖ < r := lt_of_lt_of_le hY (min_le_left _ _)
    have hXs : X ∈ e.source := hball (by simpa using hX')
    have hYs : Y ∈ e.source := hball (by simpa using hY')
    obtain ⟨hmem, hest⟩ := hprod X Y hX' hY'
    refine ⟨e.symm (e X * e Y), ?_, ?_⟩
    · show γ X 1 * γ Y 1 = γ (e.symm (e X * e Y)) 1
      rw [← heγ X hXs, ← heγ Y hYs, ← heγ _ (e.map_target hmem), e.right_inv hmem]
    · rw [sub_sub]
      refine hest.trans ?_
      gcongr
      exact le_max_left _ _

variable [IsTopologicalGroup G] [T2Space G] [FiniteDimensional ℝ L]
variable (E : LocalExp L G)

/-- The radius of the identity chart. -/
noncomputable def ρc : ℝ := E.η / 3

lemma ρc_pos : 0 < E.ρc := by have := E.η_pos; rw [ρc]; positivity

lemma ρc_lt_η : E.ρc < E.η := by have := E.η_pos; rw [ρc]; linarith

lemma ρc_lt_r : E.ρc < E.r := by
  have h1 := E.ρc_lt_η
  have h2 := E.η_le
  have h3 := E.ρ₁_le
  have h4 := E.δ_le
  have h5 := E.ρ₁_pos
  have h6 := E.r_pos
  linarith

/-- The identity chart: `log` on the image of the ball of radius `ρc`. -/
noncomputable def idChart : OpenPartialHomeomorph G L :=
  (E.chart.restrOpen (ball 0 E.ρc) isOpen_ball).symm

lemma idChart_apply (g : G) : E.idChart g = E.log g := rfl

lemma idChart_symm_apply (v : L) : E.idChart.symm v = E.exp v := rfl

lemma idChart_target : E.idChart.target = ball 0 E.r ∩ ball 0 E.ρc := rfl

lemma mem_idChart_target {v : L} : v ∈ E.idChart.target ↔ ‖v‖ < E.ρc := by
  rw [idChart_target, mem_inter_iff, mem_ball, mem_ball, dist_zero_right]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨lt_trans h E.ρc_lt_r, h⟩

lemma exp_mem_idChart_source {v : L} (hv : ‖v‖ < E.ρc) : E.exp v ∈ E.idChart.source := by
  have h := E.idChart.map_target ((E.mem_idChart_target).mpr hv)
  rwa [idChart_symm_apply] at h

lemma one_mem_idChart_source : (1 : G) ∈ E.idChart.source := by
  have h := E.exp_mem_idChart_source (v := 0) (by simpa using E.ρc_pos)
  rwa [E.exp_zero] at h

lemma idChart_one : E.idChart 1 = 0 := by rw [idChart_apply, log_one]

/-- Multiplication in the identity chart is smooth. -/
theorem idChart_mul_smooth : ContDiffOn ℝ ∞
    (fun p : L × L => E.idChart (E.idChart.symm p.1 * E.idChart.symm p.2))
    {p | p.1 ∈ E.idChart.target ∧ p.2 ∈ E.idChart.target ∧
      E.idChart.symm p.1 * E.idChart.symm p.2 ∈ E.idChart.source} := by
  have hsub : {p : L × L | p.1 ∈ E.idChart.target ∧ p.2 ∈ E.idChart.target ∧
      E.idChart.symm p.1 * E.idChart.symm p.2 ∈ E.idChart.source} ⊆ E.Ω := by
    rintro p ⟨h1, h2, -⟩
    rw [E.mem_idChart_target] at h1 h2
    rw [E.mem_Ω]
    exact ⟨lt_trans h1 E.ρc_lt_η, lt_trans h2 E.ρc_lt_η⟩
  exact E.contDiffOn_mu.mono hsub

/-- Inversion in the identity chart is smooth (it is `v ↦ -v`). -/
theorem idChart_inv_smooth : ContDiffOn ℝ ∞ (fun v : L => E.idChart ((E.idChart.symm v)⁻¹))
    {v | v ∈ E.idChart.target ∧ (E.idChart.symm v)⁻¹ ∈ E.idChart.source} := by
  refine contDiff_neg.contDiffOn.congr fun v hv => ?_
  have hv' := (E.mem_idChart_target).mp hv.1
  rw [idChart_apply, idChart_symm_apply, ← E.exp_neg, E.log_exp]
  rw [norm_neg]; exact lt_trans hv' E.ρc_lt_r

/-- Conjugation by any `g` in the identity chart is smooth at `0` (it is `Ad g` near `0`). -/
theorem idChart_conj_smooth (g : G) :
    ContDiffAt ℝ ∞ (fun v : L => E.idChart (g * E.idChart.symm v * g⁻¹)) 0 := by
  have hcont : Continuous (E.Ad g) := (E.Ad g).continuous
  have hev : ∀ᶠ v in 𝓝 (0 : L), ‖E.Ad g v‖ < E.r := by
    have h := hcont.continuousAt (x := 0)
    have h2 : ∀ᶠ v in 𝓝 (0 : L), E.Ad g v ∈ ball (0 : L) E.r :=
      h.preimage_mem_nhds (by rw [map_zero]; exact ball_mem_nhds 0 E.r_pos)
    exact h2.mono fun v hv => by simpa using hv
  refine (E.Ad g).contDiff.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [hev] with v hv
  rw [idChart_apply, idChart_symm_apply, E.conj_exp_Ad, E.log_exp hv]

end LocalExp

/-- **The smooth identity chart** (the statement of `Submission.hs304_smooth_identity_chart`,
for a general finite-dimensional `L`). -/
theorem smooth_identity_chart_of_curves {L G : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (γ : L → ℝ → G) (e : OpenPartialHomeomorph L G) (r B : ℝ)
    (hγc : Continuous (fun p : L × ℝ => γ p.1 p.2))
    (hγadd : ∀ v s t, γ v (s + t) = γ v s * γ v t) (hγ0 : ∀ t, γ 0 t = 1)
    (hγsmul : ∀ v s t, γ (s • v) t = γ v (s * t))
    (hclass : ∀ φ : ℝ → G, Continuous φ → (∀ s t, φ (s + t) = φ s * φ t) →
      ∃! v : L, ∀ t, φ t = γ v t)
    (htrotter : ∀ v w t, Tendsto (fun n : ℕ => (γ v (t / ((n + 1 : ℕ) : ℝ)) *
      γ w (t / ((n + 1 : ℕ) : ℝ))) ^ (n + 1)) atTop (𝓝 (γ (v + w) t)))
    (heγ : ∀ v ∈ e.source, e v = γ v 1) (hr : 0 < r) (hball : ball 0 r ⊆ e.source)
    (hprod : ∀ v w : L, ‖v‖ < r → ‖w‖ < r →
      e v * e w ∈ e.target ∧ ‖e.symm (e v * e w) - (v + w)‖ ≤ B * ‖v‖ * ‖w‖) :
    ∃ c : OpenPartialHomeomorph G L, 1 ∈ c.source ∧ c 1 = 0 ∧
      ContDiffOn ℝ ∞ (fun p : L × L => c (c.symm p.1 * c.symm p.2))
        {p | p.1 ∈ c.target ∧ p.2 ∈ c.target ∧ c.symm p.1 * c.symm p.2 ∈ c.source} ∧
      ContDiffOn ℝ ∞ (fun v : L => c ((c.symm v)⁻¹)) {v | v ∈ c.target ∧ (c.symm v)⁻¹ ∈ c.source} ∧
      (∀ g : G, ContDiffAt ℝ ∞ (fun v : L => c (g * c.symm v * g⁻¹)) 0) := by
  set E := LocalExp.ofCurves γ e r B hγc hγadd hγ0 hγsmul hclass htrotter heγ hr hball hprod
  exact ⟨E.idChart, E.one_mem_idChart_source, E.idChart_one, E.idChart_mul_smooth,
    E.idChart_inv_smooth, E.idChart_conj_smooth⟩

end Submission.Obl.hs304_smooth_identity_chart
