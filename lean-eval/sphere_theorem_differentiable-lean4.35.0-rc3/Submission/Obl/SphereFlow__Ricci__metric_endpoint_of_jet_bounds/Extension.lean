import Mathlib

/-!
# Smooth extension to the closure of a convex open set

If `f` is smooth on an open convex set `s` and every iterated derivative of `f` is bounded on
`s`, then each iterated derivative is Lipschitz on `s`, hence has limits at every point of the
closure; these limits form a Taylor series of the extension on `closure s`.
-/

open Set Filter Topology
open scoped ContDiff NNReal

namespace Submission.Obl.SphereFlow__Ricci__metric_endpoint_of_jet_bounds

section Extension

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ G] [NormedSpace ℝ F] in
/-- A function which is Lipschitz on `s`, with values in a complete space, has a limit along
`𝓝[s] x` at each point `x` of the closure of `s`. -/
theorem exists_tendsto_of_lipschitzOnWith [CompleteSpace F] {f : G → F} {s : Set G} {K : ℝ≥0}
    (hf : LipschitzOnWith K f s) {x : G} (hx : x ∈ closure s) :
    ∃ y, Tendsto f (𝓝[s] x) (𝓝 y) := by
  have : (𝓝[s] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
  apply cauchy_map_iff_exists_tendsto.mp
  rw [Metric.cauchy_iff]
  refine ⟨inferInstance, fun ε hε => ?_⟩
  have hK : (0 : ℝ) < K + 1 := by positivity
  refine ⟨f '' (s ∩ Metric.ball x (ε / (2 * (K + 1)))), ?_, ?_⟩
  · exact image_mem_map (inter_mem_nhdsWithin s (Metric.ball_mem_nhds x (by positivity)))
  · rintro _ ⟨a, ⟨has, hax⟩, rfl⟩ _ ⟨b, ⟨hbs, hbx⟩, rfl⟩
    rw [Metric.mem_ball] at hax hbx
    have h1 := hf.dist_le_mul a has b hbs
    have h2 : dist a b < 2 * (ε / (2 * (K + 1))) := by
      calc dist a b ≤ dist a x + dist b x := dist_triangle_right a b x
        _ < _ := by linarith
    have h3 : 2 * (ε / (2 * (K + 1))) = ε / (K + 1) := by field_simp
    rw [h3] at h2
    have h4 : (K : ℝ) * dist a b ≤ (K + 1) * dist a b := by
      have := dist_nonneg (x := a) (y := b)
      nlinarith
    calc dist (f a) (f b) ≤ K * dist a b := h1
      _ ≤ (K + 1) * dist a b := h4
      _ < (K + 1) * (ε / (K + 1)) := by gcongr
      _ = ε := by field_simp

variable [CompleteSpace F]

/-- The limits at points of `closure s` of the iterated derivatives of `f` on `s`. -/
noncomputable def extSeries (f : G → F) (s : Set G) (x : G) : FormalMultilinearSeries ℝ G F :=
  fun m => extendFrom s (iteratedFDeriv ℝ m f) x

theorem hasFTaylorSeriesUpToOn_closure {f : G → F} {s : Set G} (hs : IsOpen s)
    (hc : Convex ℝ s) (hf : ContDiffOn ℝ ∞ f s)
    (hb : ∀ k : ℕ, ∃ B : ℝ, ∀ p ∈ s, ‖iteratedFDeriv ℝ k f p‖ ≤ B) :
    HasFTaylorSeriesUpToOn ∞ (fun x => (extSeries f s x 0).curry0) (extSeries f s)
      (closure s) := by
  have hdiff : ∀ m : ℕ, ∀ y ∈ s, DifferentiableAt ℝ (iteratedFDeriv ℝ m f) y := by
    intro m y hy
    exact (hf.contDiffAt (hs.mem_nhds hy)).differentiableAt_iteratedFDeriv
      (by exact_mod_cast ENat.natCast_lt_top m)
  have hlip : ∀ m : ℕ, ∃ K : ℝ≥0, LipschitzOnWith K (iteratedFDeriv ℝ m f) s := by
    intro m
    obtain ⟨B, hB⟩ := hb (m + 1)
    refine ⟨B.toNNReal, hc.lipschitzOnWith_of_nnnorm_fderiv_le (hdiff m) (fun y hy => ?_)⟩
    rw [fderiv_iteratedFDeriv, Function.comp_apply, ← NNReal.coe_le_coe, coe_nnnorm,
      LinearIsometryEquiv.norm_map]
    exact (hB y hy).trans (Real.le_coe_toNNReal B)
  have hlim : ∀ m : ℕ, ∀ x ∈ closure s,
      Tendsto (iteratedFDeriv ℝ m f) (𝓝[s] x) (𝓝 (extSeries f s x m)) := by
    intro m x hx
    obtain ⟨K, hK⟩ := hlip m
    exact tendsto_extendFrom (exists_tendsto_of_lipschitzOnWith hK hx)
  have hcont : ∀ m : ℕ, ContinuousOn (fun x => extSeries f s x m) (closure s) := by
    intro m
    obtain ⟨K, hK⟩ := hlip m
    exact continuousOn_extendFrom subset_rfl (fun x hx => exists_tendsto_of_lipschitzOnWith hK hx)
  have heq : ∀ m : ℕ, ∀ y ∈ s, extSeries f s y m = iteratedFDeriv ℝ m f y := by
    intro m y hy
    exact extendFrom_extends (fun z hz => (hdiff m z hz).continuousAt.continuousWithinAt) y hy
  have hev : ∀ m : ℕ, ∀ y ∈ s,
      (fun z => extSeries f s z m) =ᶠ[𝓝 y] iteratedFDeriv ℝ m f := fun m y hy =>
    Filter.eventually_of_mem (hs.mem_nhds hy) (fun z hz => heq m z hz)
  refine ⟨fun x _ => rfl, fun m _ x hx => ?_, fun m _ => hcont m⟩
  refine hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun y hy => ((hdiff m y hy).congr_of_eventuallyEq (hev m y hy)).differentiableWithinAt)
    hc hs (fun y hy => (hcont m y hy).mono subset_closure) ?_
  have h1 : Tendsto (fun y => (iteratedFDeriv ℝ (m + 1) f y).curryLeft) (𝓝[s] x)
      (𝓝 (extSeries f s x (m + 1)).curryLeft) :=
    ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => G) F).continuous.tendsto
      _).comp (hlim (m + 1) x hx)
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [(hev m y hy).fderiv_eq, fderiv_iteratedFDeriv]
  rfl

/-- **Smooth extension to the closure.** A function which is smooth on an open convex set and
whose iterated derivatives are all bounded there agrees on that set with a function which is
smooth on its closure. -/
theorem exists_contDiffOn_closure {f : G → F} {s : Set G} (hs : IsOpen s) (hc : Convex ℝ s)
    (hf : ContDiffOn ℝ ∞ f s)
    (hb : ∀ k : ℕ, ∃ B : ℝ, ∀ p ∈ s, ‖iteratedFDeriv ℝ k f p‖ ≤ B) :
    ∃ f' : G → F, ContDiffOn ℝ ∞ f' (closure s) ∧ EqOn f' f s := by
  refine ⟨_, (hasFTaylorSeriesUpToOn_closure hs hc hf hb).contDiffOn, fun y hy => ?_⟩
  have hc0 : ContinuousOn (iteratedFDeriv ℝ 0 f) s := by
    intro z hz
    rw [iteratedFDeriv_zero_eq_comp]
    exact ((continuousMultilinearCurryFin0 ℝ G F).symm.continuous.continuousAt.comp
      ((hf.contDiffAt (hs.mem_nhds hz)).continuousAt)).continuousWithinAt
  simp only [extSeries]
  rw [extendFrom_extends hc0 y hy]
  rfl

end Extension

end Submission.Obl.SphereFlow__Ricci__metric_endpoint_of_jet_bounds
