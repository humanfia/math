import Mathlib
import Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation.Terminal

/-!
# Smoothness of uniform limits of all spatial jets

Once every derivative has a uniform terminal limit, the limit jets form a
Taylor series. This is a local analytic ingredient for constructing a smooth
terminal profile from parabolic derivative estimates.
-/

open Set Filter Topology
open scoped ContDiff

namespace Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation

/-- Uniform limits of all Taylor coefficients remain Taylor coefficients on
an open set. The indexing filter can be a left-hand terminal-time filter. -/
theorem hasFTaylorSeriesUpToOn_of_uniform_limits
    {𝕜 : Type*} [RCLike 𝕜]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {ι : Type*} {l : Filter ι} [l.NeBot] {s : Set E} (hs : IsOpen s)
    {f : ι → E → F} {g : E → F}
    {p : ι → E → FormalMultilinearSeries 𝕜 E F}
    {q : E → FormalMultilinearSeries 𝕜 E F}
    (hf : ∀ᶠ i in l, HasFTaylorSeriesUpToOn ∞ (f i) (p i) s)
    (hp : ∀ n : ℕ, TendstoUniformlyOn (fun i x => p i x n) (fun x => q x n) l s)
    (hg : ∀ x ∈ s, Tendsto (fun i => f i x) l (𝓝 (g x))) :
    HasFTaylorSeriesUpToOn ∞ g q s := by
  constructor
  · intro x hx
    have hq0 : Tendsto (fun i => (p i x 0).curry0) l (𝓝 (q x 0).curry0) :=
      (continuousMultilinearCurryFin0 𝕜 E F).continuous.continuousAt.tendsto.comp
        ((hp 0).tendsto_at hx)
    have hf0 : Tendsto (fun i => (p i x 0).curry0) l (𝓝 (g x)) := by
      exact (hg x hx).congr' (hf.mono fun i hi => (hi.zero_eq x hx).symm)
    exact tendsto_nhds_unique hq0 hf0
  · intro n hn x hx
    have hq' : TendstoUniformlyOn (fun i x => (p i x (n + 1)).curryLeft)
        (fun x => (q x (n + 1)).curryLeft) l s :=
      (continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (n + 1) => E) F).isometry.uniformContinuous.comp_tendstoUniformlyOn (hp (n + 1))
    have hmem : ∀ᶠ z in 𝓝 x, z ∈ s := hs.mem_nhds hx
    have hf' : ∀ᶠ z : ι × E in l ×ˢ 𝓝 x,
        HasFDerivAt (fun y => p z.1 y n) (p z.1 z.2 (n + 1)).curryLeft z.2 :=
      (hf.prod_mk hmem).mono fun z hz =>
        (hz.1.fderivWithin n hn z.2 hz.2).hasFDerivAt (hs.mem_nhds hz.2)
    exact (hasFDerivAt_of_tendstoUniformlyOnFilter
      (hq'.tendstoUniformlyOnFilter.mono_right (le_principal_iff.mpr hmem)) hf'
      (hmem.mono fun z hz => (hp n).tendsto_at hz)).hasFDerivWithinAt
  · intro n hn
    exact (hp n).continuousOn (hf.mono (fun i hi => hi.cont n hn)).frequently

/-- A pointwise limit with uniformly convergent jets of every order is smooth. -/
theorem contDiffOn_of_uniform_jet_limits
    {𝕜 : Type*} [RCLike 𝕜]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {ι : Type*} {l : Filter ι} [l.NeBot] {s : Set E} (hs : IsOpen s)
    {f : ι → E → F} {g : E → F}
    {p : ι → E → FormalMultilinearSeries 𝕜 E F}
    {q : E → FormalMultilinearSeries 𝕜 E F}
    (hf : ∀ᶠ i in l, HasFTaylorSeriesUpToOn ∞ (f i) (p i) s)
    (hp : ∀ n : ℕ, TendstoUniformlyOn (fun i x => p i x n) (fun x => q x n) l s)
    (hg : ∀ x ∈ s, Tendsto (fun i => f i x) l (𝓝 (g x))) :
    ContDiffOn 𝕜 ∞ g s :=
  (hasFTaylorSeriesUpToOn_of_uniform_limits hs hf hp hg).contDiffOn

/-- Uniform temporal derivative bounds for every spatial Taylor coefficient
produce a smooth terminal profile on an open coordinate domain. This separates
the endpoint passage from the estimates needed to supply these bounds. -/
theorem exists_smooth_terminal_of_jet_time_bounds
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {a T : ℝ} (haT : a < T) {s : Set E} (hs : IsOpen s)
    {w : ℝ → E → F} {p : ℝ → E → FormalMultilinearSeries ℝ E F}
    (hp : ∀ t ∈ Ioo a T, HasFTaylorSeriesUpToOn ∞ (w t) (p t) s)
    (dp : (n : ℕ) → ℝ → E → E [×n]→L[ℝ] F)
    (hd : ∀ n t, t ∈ Ioo a T → ∀ x ∈ s,
      HasDerivAt (fun r => p r x n) (dp n t x) t)
    (hb : ∀ n, ∃ B : ℝ, ∀ t ∈ Ioo a T, ∀ x ∈ s, ‖dp n t x‖ ≤ B) :
    ∃ (phi : E → F) (q : E → FormalMultilinearSeries ℝ E F),
      ContDiffOn ℝ ∞ phi s ∧ TendstoUniformlyOn w phi (𝓝[<] T) s ∧
      HasFTaylorSeriesUpToOn ∞ phi q s ∧
      ∀ n : ℕ, TendstoUniformlyOn (fun t x => p t x n) (fun x => q x n) (𝓝[<] T) s := by
  classical
  have hlim (n : ℕ) : ∃ q : s → E [×n]→L[ℝ] F,
      Continuous q ∧ TendstoUniformly (fun t (x : s) => p t x n) q (𝓝[<] T) := by
    obtain ⟨B, hB⟩ := hb n
    have hc : ∀ t ∈ Ioo a T, Continuous (fun x : s => p t x n) := by
      intro t ht
      exact continuousOn_iff_continuous_domRestrict.mp ((hp t ht).cont n (by simp))
    obtain ⟨q, hqc, hql, hqb⟩ := exists_uniform_terminal_of_time_derivative_bound haT hc
      (fun t ht (x : s) => hd n t ht x x.property)
      (fun t ht (x : s) => hB t ht x x.property)
    exact ⟨q, hqc, hql⟩
  choose q hqc hql using hlim
  let Q : E → FormalMultilinearSeries ℝ E F :=
    fun x n => if hx : x ∈ s then q n ⟨x, hx⟩ else 0
  have hQ (n : ℕ) : TendstoUniformlyOn (fun t x => p t x n) (fun x => Q x n) (𝓝[<] T) s := by
    intro U hU
    filter_upwards [hql n U hU] with t ht x hx
    simpa only [Q, dite_eq_left hx] using ht ⟨x, hx⟩
  let phi : E → F := fun x => (Q x 0).curry0
  have hmem : ∀ᶠ t in 𝓝[<] T, t ∈ Ioo a T := Ioo_mem_nhdsLT haT
  have hw : TendstoUniformlyOn w phi (𝓝[<] T) s := by
    have h0 := (continuousMultilinearCurryFin0 ℝ E F).isometry.uniformContinuous.comp_tendstoUniformlyOn (hQ 0)
    exact h0.congr (hmem.mono fun t ht x hx => (hp t ht).zero_eq x hx)
  have hseries : HasFTaylorSeriesUpToOn ∞ phi Q s :=
    hasFTaylorSeriesUpToOn_of_uniform_limits hs (hmem.mono hp) hQ
      (fun x hx => hw.tendsto_at hx)
  exact ⟨phi, Q, hseries.contDiffOn, hw, hseries, hQ⟩

end Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation
