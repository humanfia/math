import Mathlib
import Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap

/-!
# A trajectory read in a chart, and its time derivative

For `w : ℝ → M → ℝ` jointly smooth on `{p | p.1 ∈ S}`:

* `contDiffOn_chart`, `contDiffOn_line`: `(s, z) ↦ w s (φ⁻¹ z)` and `(s, r) ↦ w s (line r)` are
  smooth on `S × (chart target)` and `S × (-ρ, ρ)`, for any set of times `S`;
* `Dw w t x` is the right time derivative `derivWithin (fun s => w s x) (Ici 0) t`;
  `continuousOn_Dw` (joint continuity on `[0,T) × M`) and `contMDiff_Dw` (smoothness of the
  slices for `t > 0`).
-/

open Set Filter Topology Bundle
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__ConformalDecay__curvature_lower_decay

open Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap

/-- The right time derivative of a trajectory. -/
noncomputable def Dw {M : Type*} (w : ℝ → M → ℝ) (t : ℝ) (x : M) : ℝ :=
  derivWithin (fun s => w s x) (Ici 0) t

theorem Dw_eq_deriv {M : Type*} {w : ℝ → M → ℝ} {t : ℝ} (ht : 0 < t) (x : M) :
    Dw w t x = deriv (fun s => w s x) t :=
  derivWithin_of_mem_nhds (Ici_mem_nhds ht)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- A jointly smooth function read in the chart at `x₀` is smooth on `S × target`. -/
theorem contDiffOn_chart {w : ℝ → M → ℝ} {S : Set ℝ}
    (hw : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => w p.1 p.2) {p | p.1 ∈ S})
    (x₀ : M) :
    ContDiffOn ℝ ∞ (fun q : ℝ × E => w q.1 ((extChartAt I x₀).symm q.2))
      (S ×ˢ (extChartAt I x₀).target) := by
  have hsymm : ContMDiffOn 𝓘(ℝ, ℝ × E) I ∞ (fun q : ℝ × E => (extChartAt I x₀).symm q.2)
      (S ×ˢ (extChartAt I x₀).target) :=
    (contMDiffOn_extChartAt_symm x₀).comp contDiff_snd.contMDiff.contMDiffOn (fun q hq => hq.2)
  have hφ : ContMDiffOn 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ).prod I) ∞
      (fun q : ℝ × E => (q.1, (extChartAt I x₀).symm q.2)) (S ×ˢ (extChartAt I x₀).target) :=
    contDiff_fst.contMDiff.contMDiffOn.prodMk hsymm
  exact (hw.comp hφ (fun q hq => hq.1)).contDiffOn

omit [FiniteDimensional ℝ E] in
/-- A jointly smooth function restricted to `S × (a chart line through x₀)` is smooth on
`S × (-ρ, ρ)` for some `ρ > 0`. -/
theorem contDiffOn_line {w : ℝ → M → ℝ} {S : Set ℝ}
    (hw : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => w p.1 p.2) {p | p.1 ∈ S})
    (x₀ : M) (v : E) :
    ∃ ρ > 0, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => w p.1 (chartLine I x₀ v p.2))
      (S ×ˢ Ioo (-ρ) ρ) := by
  have htgt : IsOpen (extChartAt I x₀).target := isOpen_extChartAt_target x₀
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp htgt _ (mem_extChartAt_target x₀)
  have hv1 : 0 < ‖v‖ + 1 := by positivity
  refine ⟨ε / (‖v‖ + 1), by positivity, ?_⟩
  have hmem : ∀ r ∈ Ioo (-(ε / (‖v‖ + 1))) (ε / (‖v‖ + 1)),
      extChartAt I x₀ x₀ + r • v ∈ (extChartAt I x₀).target := by
    intro r hr
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    have hr' : |r| < ε / (‖v‖ + 1) := abs_lt.mpr hr
    calc |r| * ‖v‖ ≤ |r| * (‖v‖ + 1) := by gcongr; linarith
      _ < ε / (‖v‖ + 1) * (‖v‖ + 1) := by gcongr
      _ = ε := by field_simp
  have hA : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (p.1, extChartAt I x₀ x₀ + p.2 • v)) :=
    contDiff_fst.prodMk (contDiff_const.add (contDiff_snd.smul contDiff_const))
  exact (contDiffOn_chart hw x₀).comp hA.contDiffOn (fun p hp => ⟨hp.1, hmem p.2 hp.2⟩)

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- In the chart at `x₀`, the right time derivative is the `t`-partial derivative (within
`[0,T) × target`) of the chart representative. -/
theorem Dw_eq_fderivWithin {w : ℝ → M → ℝ} {T : ℝ}
    (hw : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => w p.1 p.2)
      {p | p.1 ∈ Ico 0 T})
    (x₀ : M) {s : ℝ} (hs : s ∈ Ico 0 T) {y : M} (hy : y ∈ (extChartAt I x₀).source) :
    Dw w s y = fderivWithin ℝ (fun q : ℝ × E => w q.1 ((extChartAt I x₀).symm q.2))
      (Ico 0 T ×ˢ (extChartAt I x₀).target) (s, extChartAt I x₀ y) ((1 : ℝ), (0 : E)) := by
  set φ := extChartAt I x₀
  set F := fun q : ℝ × E => w q.1 (φ.symm q.2) with hF
  set S' := Ico 0 T ×ˢ φ.target
  have hF' : ContDiffOn ℝ ∞ F S' := contDiffOn_chart hw x₀
  have hq : (s, φ y) ∈ S' := ⟨hs, φ.map_source hy⟩
  have h1 : HasFDerivWithinAt F (fderivWithin ℝ F S' (s, φ y)) S' (s, φ y) :=
    ((hF'.differentiableOn (by simp)) _ hq).hasFDerivWithinAt
  have hline : HasDerivWithinAt (fun s' : ℝ => (s', φ y)) ((1 : ℝ), (0 : E)) (Ico 0 T) s :=
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s (φ y))).hasDerivWithinAt
  have hmaps : MapsTo (fun s' : ℝ => (s', φ y)) (Ico 0 T) S' := fun s' hs' => ⟨hs', φ.map_source hy⟩
  have h2 := h1.comp_hasDerivWithinAt (x := s) hline hmaps
  have hfun : (F ∘ fun s' : ℝ => (s', φ y)) = fun s' => w s' y := by
    funext s'
    simp [hF, φ.left_inv hy]
  rw [hfun] at h2
  have hnhds : Ico 0 T ∈ 𝓝[Ici 0] s := by
    have : Iio T ∈ 𝓝 s := Iio_mem_nhds hs.2
    filter_upwards [inter_mem_nhdsWithin (Ici 0) this] with u hu
    exact ⟨hu.1, hu.2⟩
  exact (h2.mono_of_mem_nhdsWithin hnhds).derivWithin ((uniqueDiffOn_Ici 0) s hs.1)

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 20000000 in
/-- The right time derivative is jointly continuous on `[0,T) × M`. -/
theorem continuousOn_Dw {w : ℝ → M → ℝ} {T : ℝ}
    (hw : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => w p.1 p.2)
      {p | p.1 ∈ Ico 0 T}) :
    ContinuousOn (fun p : ℝ × M => Dw w p.1 p.2) (Ico 0 T ×ˢ univ) := by
  rintro ⟨s₀, x₀⟩ hp
  set φ := extChartAt I x₀
  set F := fun q : ℝ × E => w q.1 (φ.symm q.2) with hF
  set S' := Ico 0 T ×ˢ φ.target
  have hS' : UniqueDiffOn ℝ S' := (uniqueDiffOn_Ico 0 T).prod (isOpen_extChartAt_target x₀).uniqueDiffOn
  have hF' : ContDiffOn ℝ ∞ F S' := contDiffOn_chart hw x₀
  have hc : ContinuousOn (fun q => fderivWithin ℝ F S' q ((1 : ℝ), (0 : E))) S' := by
    have := hF'.continuousOn_fderivWithin_apply hS' (by simp)
    have h2 := this.comp (continuous_id.prodMk (continuous_const (y := ((1 : ℝ), (0 : E))))).continuousOn
      (fun q (hq : q ∈ S') => (⟨hq, mem_univ _⟩ : (q, ((1 : ℝ), (0 : E))) ∈ S' ×ˢ univ))
    simpa only [Function.comp_def, id] using h2
  have hmaps : MapsTo (fun p : ℝ × M => (p.1, φ p.2)) (Ico 0 T ×ˢ φ.source) S' :=
    fun p hp => ⟨hp.1, φ.map_source hp.2⟩
  have hcm : ContinuousOn (fun p : ℝ × M => (p.1, φ p.2)) (Ico 0 T ×ˢ φ.source) :=
    continuous_fst.continuousOn.prodMk
      ((continuousOn_extChartAt x₀).comp continuous_snd.continuousOn (fun p hp => hp.2))
  have hg := hc.comp hcm hmaps
  have hx₀ : (s₀, x₀) ∈ Ico 0 T ×ˢ φ.source := ⟨hp.1, mem_extChartAt_source x₀⟩
  have hmem : Ico 0 T ×ˢ φ.source ∈ 𝓝[Ico 0 T ×ˢ univ] (s₀, x₀) := by
    have : (univ : Set ℝ) ×ˢ φ.source ∈ 𝓝 (s₀, x₀) :=
      prod_mem_nhds univ_mem ((isOpen_extChartAt_source x₀).mem_nhds (mem_extChartAt_source x₀))
    filter_upwards [inter_mem_nhdsWithin (Ico 0 T ×ˢ univ) this] with p hp'
    exact ⟨hp'.1.1, hp'.2.2⟩
  refine ((hg (s₀, x₀) hx₀).mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [hmem, self_mem_nhdsWithin] with p hp' hp''
    exact Dw_eq_fderivWithin hw x₀ hp'.1 hp'.2
  · exact Dw_eq_fderivWithin hw x₀ hp.1 (mem_extChartAt_source x₀)

omit [FiniteDimensional ℝ E] in
/-- For `t > 0` the time derivative is a smooth function on `M`. -/
theorem contMDiff_Dw {w : ℝ → M → ℝ} {T : ℝ}
    (hw : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => w p.1 p.2)
      {p | p.1 ∈ Ioo 0 T}) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (Dw w t) := by
  intro y₀
  set φ := extChartAt I y₀
  set F := fun q : ℝ × E => w q.1 (φ.symm q.2) with hF
  set U := Ioo 0 T ×ˢ φ.target
  have hU : IsOpen U := isOpen_Ioo.prod (isOpen_extChartAt_target y₀)
  have hF' : ContDiffOn ℝ ∞ F U := contDiffOn_chart hw y₀
  have hD : ContDiffOn ℝ ∞ (fun q => fderiv ℝ F q ((1 : ℝ), (0 : E))) U :=
    (hF'.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
  set g : E → ℝ := fun z => fderiv ℝ F (t, z) ((1 : ℝ), (0 : E))
  have hg : ContDiffAt ℝ ∞ g (φ y₀) := by
    have h1 : ContDiffOn ℝ ∞ g φ.target :=
      hD.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun z hz => ⟨ht, hz⟩)
    exact h1.contDiffAt ((isOpen_extChartAt_target y₀).mem_nhds (mem_extChartAt_target y₀))
  have hcomp : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (g ∘ φ) y₀ :=
    hg.contMDiffAt.comp y₀ (contMDiffAt_extChartAt (I := I) (n := ∞) (x := y₀))
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_extChartAt_source (I := I) y₀).mem_nhds
    (mem_extChartAt_source (I := I) y₀)] with y hy
  have hq : (t, φ y) ∈ U := ⟨ht, φ.map_source hy⟩
  have h1 : HasFDerivAt F (fderiv ℝ F (t, φ y)) (t, φ y) :=
    ((hF'.differentiableOn (by simp)) _ hq).differentiableAt (hU.mem_nhds hq) |>.hasFDerivAt
  have hline : HasDerivAt (fun s' : ℝ => (s', φ y)) ((1 : ℝ), (0 : E)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t (φ y))
  have h2 := h1.comp_hasDerivAt (x := t) hline
  have hfun : (F ∘ fun s' : ℝ => (s', φ y)) = fun s' => w s' y := by
    funext s'
    simp [hF, φ.left_inv hy]
  rw [hfun] at h2
  rw [Dw_eq_deriv ht.1, h2.deriv]
  rfl

end Submission.Obl.SphereFlow__ConformalDecay__curvature_lower_decay
