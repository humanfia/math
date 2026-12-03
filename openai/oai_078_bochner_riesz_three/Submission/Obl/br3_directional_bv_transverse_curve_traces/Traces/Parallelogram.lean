import Submission.Obl.br3_directional_bv_transverse_curve_traces.Traces.Defs

noncomputable section

namespace Submission.Obl.br3_directional_bv_transverse_curve_traces.Traces

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

/-!
# From cylinder traces to parallelogram traces

If `F` is bounded and measurable and its average deviation from `T` on the thin cylinder above
(below) the graph of `H` tends to zero at `t₀`, where `H` is differentiable with slope `l`, then
the same holds on every parallelogram with one edge `(a₁, l a₁)` along the tangent and the other
edge `(b₁, b₂)` pointing into the upper (lower) side.

Proof: an affine change of variables (Jacobian `a₁ (b₂ - l b₁)`) maps the parallelogram into the
cylinder of a comparable radius, up to a strip of relative width `O(ε)` near the graph, where `ε`
is the error of the first-order Taylor expansion of `H`. Everything is done with lower integrals
and converted to the interval integrals of `paraDev` and `cylDevUp` at the end. The lower case
follows from the upper one by the reflection `τ ↦ -τ`.
-/

/-- Change of variables for an affine map of the plane (lower integrals). -/
theorem para_lintegral_comp_affine (φ : ℝ × ℝ → ℝ≥0∞) (hφ : Measurable φ)
    (v₁ v₂ a b c d : ℝ) (hdet : a * d - b * c ≠ 0) :
    ∫⁻ p : ℝ × ℝ, φ (v₁ + p.1 * a + p.2 * b, v₂ + p.1 * c + p.2 * d)
      = ENNReal.ofReal |(a * d - b * c)⁻¹| * ∫⁻ q, φ q := by
  set L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
    Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) !![a, b; c, d] with hL
  have hLdet : LinearMap.det L = a * d - b * c := by
    rw [hL, LinearMap.det_toLin, Matrix.det_fin_two_of]
  have hLapp : ∀ p, L p = (a * p.1 + b * p.2, c * p.1 + d * p.2) := fun p => by
    rw [hL, Matrix.toLin_finTwoProd_apply]
  have hmap := MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar
    (μ := (volume : Measure (ℝ × ℝ))) (f := L) (by rw [hLdet]; exact hdet)
  have hLm : Measurable L := L.continuous_of_finiteDimensional.measurable
  have h1 : ∀ p : ℝ × ℝ, φ (v₁ + p.1 * a + p.2 * b, v₂ + p.1 * c + p.2 * d)
      = (fun q => φ ((v₁, v₂) + q)) (L p) := by
    intro p
    simp only [hLapp, Prod.mk_add_mk]
    congr 1
    ext <;> simp <;> ring
  simp_rw [h1]
  rw [← lintegral_map (f := fun q => φ ((v₁, v₂) + q)) (hφ.comp (measurable_const_add _)) hLm,
    hmap, lintegral_smul_measure, lintegral_add_left_eq_self, hLdet]
  rfl

/-- Region between two graphs over an interval, as a measurable set. -/
private theorem para_measurableSet_region {lo hi : ℝ → ℝ} (hlo : Measurable lo)
    (hhi : Measurable hi) (a b : ℝ) :
    MeasurableSet {q : ℝ × ℝ | q.1 ∈ Ioc a b ∧ q.2 ∈ Ioc (lo q.1) (hi q.1)} := by
  have h1 : MeasurableSet {q : ℝ × ℝ | q.1 ∈ Ioc a b} := measurable_fst measurableSet_Ioc
  have h2 : MeasurableSet {q : ℝ × ℝ | lo q.1 < q.2} :=
    measurableSet_lt (hlo.comp measurable_fst) measurable_snd
  have h3 : MeasurableSet {q : ℝ × ℝ | q.2 ≤ hi q.1} :=
    measurableSet_le measurable_snd (hhi.comp measurable_fst)
  exact h1.inter (h2.inter h3)

/-- Tonelli over the region between two graphs. -/
private theorem para_lintegral_region {φ : ℝ × ℝ → ℝ≥0∞} (hφ : Measurable φ) {lo hi : ℝ → ℝ}
    (hlo : Measurable lo) (hhi : Measurable hi) (a b : ℝ) :
    ∫⁻ q, {q : ℝ × ℝ | q.1 ∈ Ioc a b ∧ q.2 ∈ Ioc (lo q.1) (hi q.1)}.indicator φ q
      = ∫⁻ x in Ioc a b, ∫⁻ y in Ioc (lo x) (hi x), φ (x, y) := by
  have hS := para_measurableSet_region hlo hhi a b
  rw [Measure.volume_eq_prod, lintegral_prod _ (hφ.indicator hS).aemeasurable,
    ← lintegral_indicator measurableSet_Ioc]
  congr 1
  funext x
  by_cases hx : x ∈ Ioc a b
  · rw [indicator_of_mem hx, ← lintegral_indicator measurableSet_Ioc]
    congr 1
    funext y
    by_cases hy : y ∈ Ioc (lo x) (hi x)
    · rw [indicator_of_mem hy, indicator_of_mem (show (x, y) ∈
        {q : ℝ × ℝ | q.1 ∈ Ioc a b ∧ q.2 ∈ Ioc (lo q.1) (hi q.1)} from ⟨hx, hy⟩)]
    · rw [indicator_of_notMem hy, indicator_of_notMem (fun h => hy h.2)]
  · rw [indicator_of_notMem hx]
    have : ∀ y,
        {q : ℝ × ℝ | q.1 ∈ Ioc a b ∧ q.2 ∈ Ioc (lo q.1) (hi q.1)}.indicator φ (x, y) = 0 :=
      fun y => indicator_of_notMem (fun h => hx h.1) _
    simp only [this, lintegral_zero]

/-- Measurability of the inner integral over a variable interval. -/
private theorem para_measurable_lintegral_Ioc {φ : ℝ × ℝ → ℝ≥0∞} (hφ : Measurable φ) {lo hi : ℝ → ℝ}
    (hlo : Measurable lo) (hhi : Measurable hi) :
    Measurable fun x => ∫⁻ y in Ioc (lo x) (hi x), φ (x, y) := by
  have hS : MeasurableSet {q : ℝ × ℝ | q.2 ∈ Ioc (lo q.1) (hi q.1)} :=
    (measurableSet_lt (hlo.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (hhi.comp measurable_fst))
  have : (fun x => ∫⁻ y in Ioc (lo x) (hi x), φ (x, y))
      = fun x => ∫⁻ y, {q : ℝ × ℝ | q.2 ∈ Ioc (lo q.1) (hi q.1)}.indicator φ (x, y) := by
    funext x
    rw [← lintegral_indicator measurableSet_Ioc]
    rfl
  rw [this]
  exact (hφ.indicator hS).lintegral_prod_right'

/-- An iterated interval integral of a bounded nonnegative function as a lower integral. -/
private theorem para_iter_toReal {f : ℝ × ℝ → ℝ} (hf : Measurable f) (h0 : ∀ p, 0 ≤ f p) {M : ℝ}
    (hM : ∀ p, f p ≤ M) {lo hi : ℝ → ℝ} (hlo : Measurable lo) (hhi : Measurable hi)
    (hle : ∀ x, lo x ≤ hi x) {a b : ℝ} (hab : a ≤ b) :
    ∫ x in a..b, ∫ y in lo x..hi x, f (x, y)
      = (∫⁻ x in Ioc a b, ∫⁻ y in Ioc (lo x) (hi x), ENNReal.ofReal (f (x, y))).toReal := by
  have hinner : ∀ x, ∫ y in lo x..hi x, f (x, y)
      = (∫⁻ y in Ioc (lo x) (hi x), ENNReal.ofReal (f (x, y))).toReal := by
    intro x
    rw [intervalIntegral.integral_of_le (hle x), integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun y => h0 _) (hf.comp measurable_prodMk_left).aestronglyMeasurable]
  simp only [hinner]
  rw [intervalIntegral.integral_of_le hab, integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun x => ENNReal.toReal_nonneg)
    (para_measurable_lintegral_Ioc hf.ennreal_ofReal hlo hhi).ennreal_toReal.aestronglyMeasurable]
  congr 1
  apply lintegral_congr
  intro x
  apply ENNReal.ofReal_toReal
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal M * volume (Ioc (lo x) (hi x))) ?_ ?_
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  · calc ∫⁻ y in Ioc (lo x) (hi x), ENNReal.ofReal (f (x, y))
        ≤ ∫⁻ y in Ioc (lo x) (hi x), ENNReal.ofReal M :=
          lintegral_mono fun y => ENNReal.ofReal_le_ofReal (hM _)
      _ = ENNReal.ofReal M * volume (Ioc (lo x) (hi x)) := setLIntegral_const _ _

/-- Finiteness of an iterated lower integral over a band of constant width. -/
private theorem para_iter_ne_top {φ : ℝ × ℝ → ℝ≥0∞} {M : ℝ≥0∞} (hM : ∀ p, φ p ≤ M) (hMt : M ≠ ∞)
    (lo : ℝ → ℝ) (w a b : ℝ) :
    ∫⁻ x in Ioc a b, ∫⁻ y in Ioc (lo x) (lo x + w), φ (x, y) ≠ ∞ := by
  refine ne_top_of_le_ne_top (b := ∫⁻ _ in Ioc a b, M * ENNReal.ofReal w) ?_ ?_
  · rw [setLIntegral_const, Real.volume_Ioc]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hMt ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  · refine lintegral_mono fun x => ?_
    calc ∫⁻ y in Ioc (lo x) (lo x + w), φ (x, y) ≤ ∫⁻ y in Ioc (lo x) (lo x + w), M :=
          lintegral_mono fun y => hM _
      _ = M * ENNReal.ofReal w := by
          rw [setLIntegral_const, Real.volume_Ioc, add_sub_cancel_left]

/-- First-order Taylor bound from a derivative. -/
private theorem para_deriv_bound {H : ℝ → ℝ} {l t₀ : ℝ} (hd : HasDerivAt H l t₀) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ t, |t - t₀| < δ → |H t - H t₀ - l * (t - t₀)| ≤ ε * |t - t₀| := by
  have h := (hasDerivAt_iff_isLittleO.1 hd).def hε
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨δ, hδ, fun t ht => ?_⟩
  have := hball (y := t) (by rwa [Real.dist_eq])
  simpa [Real.norm_eq_abs, smul_eq_mul, mul_comm] using this

/-- A squeeze argument with an `ε`-dependent bound. -/
private theorem para_tendsto_of_eps_bound {P Q : ℝ → ℝ} {K₁ K₂ : ℝ}
    (hQ : Tendsto Q (𝓝[>] 0) (𝓝 0))
    (hP0 : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 ≤ P r)
    (hb : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ᶠ r in 𝓝[>] (0:ℝ), P r ≤ K₁ * Q r + K₂ * ε) :
    Tendsto P (𝓝[>] 0) (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun a ha => hP0.mono fun r hr => lt_of_lt_of_le ha hr, fun a ha => ?_⟩
  have hK : Tendsto (fun ε : ℝ => K₂ * ε) (𝓝[>] 0) (𝓝 0) := by
    have := ((continuous_const_mul K₂).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  have hev : ∀ᶠ ε in 𝓝[>] (0:ℝ), K₂ * ε < a / 2 ∧ ε ≤ 1 ∧ 0 < ε :=
    ((tendsto_order.1 hK).2 _ (by linarith)).and
      ((eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds one_pos)).and
        self_mem_nhdsWithin)
  obtain ⟨ε, hε1, hε2, hε3⟩ := hev.exists
  have hQ' : ∀ᶠ r in 𝓝[>] (0:ℝ), K₁ * Q r < a / 2 := by
    have := hQ.const_mul K₁
    rw [mul_zero] at this
    exact (tendsto_order.1 this).2 _ (by linarith)
  filter_upwards [hb ε hε3 hε2, hQ'] with r h1 h2
  linarith

/-- The main estimate, in lower integrals: the parallelogram integral is controlled by the
cylinder integral plus a thin strip. -/
private theorem para_main_ineq {F : ℝ × ℝ → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ p, |F p| ≤ C)
    {H : ℝ → ℝ} (hH : Measurable H) {t₀ l T a₁ b₁ b₂ ε r R : ℝ} (ha₁ : a₁ ≠ 0)
    (hκ : 0 < b₂ - l * b₁) (hε0 : 0 ≤ ε) (hr : 0 < r)
    (hR1 : (|a₁| + |b₁|) * r < R)
    (hR2 : r * (b₂ - l * b₁) + ε * ((|a₁| + |b₁|) * r) ≤ R)
    (hdiff : ∀ t, |t - t₀| ≤ (|a₁| + |b₁|) * r →
      |H t - H t₀ - l * (t - t₀)| ≤ ε * |t - t₀|) :
    ∫⁻ η in Ioc (-r) r, ∫⁻ ξ in Ioc 0 r,
        ENNReal.ofReal |F (t₀ + η * a₁ + ξ * b₁, H t₀ + η * (l * a₁) + ξ * b₂) - T|
      ≤ ENNReal.ofReal |(a₁ * b₂ - b₁ * (l * a₁))⁻¹| *
          (∫⁻ t in Ioc (t₀ - R) (t₀ + R), ∫⁻ τ in Ioc (H t) (H t + R),
            ENNReal.ofReal |F (t, τ) - T|)
        + ENNReal.ofReal (C + |T|) *
          ENNReal.ofReal (2 * r * (ε * ((|a₁| + |b₁|) * r) / (b₂ - l * b₁))) := by
  set κ := b₂ - l * b₁ with hκdef
  set A := |a₁| + |b₁| with hAdef
  set θ := ε * (A * r) / κ with hθdef
  have hG : Measurable fun q : ℝ × ℝ => ENNReal.ofReal |F q - T| := by fun_prop
  have hGM : ∀ q, ENNReal.ofReal |F q - T| ≤ ENNReal.ofReal (C + |T|) := fun q =>
    ENNReal.ofReal_le_ofReal (by
      calc |F q - T| ≤ |F q| + |T| := abs_sub _ _
        _ ≤ C + |T| := by linarith [hC q])
  have hΦ : Measurable fun p : ℝ × ℝ =>
      (t₀ + p.1 * a₁ + p.2 * b₁, H t₀ + p.1 * (l * a₁) + p.2 * b₂) := by fun_prop
  have hCyl := para_measurableSet_region hH (hH.add_const R) (t₀ - R) (t₀ + R)
  have hS₂ : MeasurableSet (Ioc (-r) r ×ˢ Ioc (0:ℝ) θ) :=
    measurableSet_Ioc.prod measurableSet_Ioc
  have hdet : a₁ * b₂ - b₁ * (l * a₁) ≠ 0 := by
    have : a₁ * b₂ - b₁ * (l * a₁) = a₁ * κ := by rw [hκdef]; ring
    rw [this]
    exact mul_ne_zero ha₁ hκ.ne'
  have h1 := para_lintegral_region
    (φ := fun p : ℝ × ℝ => ENNReal.ofReal
      |F (t₀ + p.1 * a₁ + p.2 * b₁, H t₀ + p.1 * (l * a₁) + p.2 * b₂) - T|)
    (hG.comp hΦ) (lo := fun _ => (0:ℝ)) (hi := fun _ => r) measurable_const measurable_const
    (-r) r
  have h2 : ∀ p : ℝ × ℝ,
      {q : ℝ × ℝ | q.1 ∈ Ioc (-r) r ∧ q.2 ∈ Ioc ((fun _ : ℝ => (0:ℝ)) q.1)
        ((fun _ : ℝ => r) q.1)}.indicator
        (fun p : ℝ × ℝ => ENNReal.ofReal
          |F (t₀ + p.1 * a₁ + p.2 * b₁, H t₀ + p.1 * (l * a₁) + p.2 * b₂) - T|) p
      ≤ {q : ℝ × ℝ | q.1 ∈ Ioc (t₀ - R) (t₀ + R) ∧ q.2 ∈ Ioc (H q.1) (H q.1 + R)}.indicator
          (fun q : ℝ × ℝ => ENNReal.ofReal |F q - T|)
          (t₀ + p.1 * a₁ + p.2 * b₁, H t₀ + p.1 * (l * a₁) + p.2 * b₂)
        + (Ioc (-r) r ×ˢ Ioc (0:ℝ) θ).indicator (fun _ => ENNReal.ofReal (C + |T|)) p := by
    intro p
    by_cases hp : p ∈ {q : ℝ × ℝ | q.1 ∈ Ioc (-r) r ∧ q.2 ∈ Ioc ((fun _ : ℝ => (0:ℝ)) q.1)
        ((fun _ : ℝ => r) q.1)}
    · rw [indicator_of_mem hp]
      obtain ⟨⟨hη1, hη2⟩, ⟨hξ1, hξ2⟩⟩ := hp
      by_cases hξ : p.2 ≤ θ
      · rw [indicator_of_mem (show p ∈ Ioc (-r) r ×ˢ Ioc (0:ℝ) θ from
          ⟨⟨hη1, hη2⟩, ⟨hξ1, hξ⟩⟩)]
        exact le_add_left (hGM _)
      · push Not at hξ
        have habs : |p.1 * a₁ + p.2 * b₁| ≤ A * r := by
          calc |p.1 * a₁ + p.2 * b₁| ≤ |p.1 * a₁| + |p.2 * b₁| := abs_add_le _ _
            _ = |p.1| * |a₁| + |p.2| * |b₁| := by rw [abs_mul, abs_mul]
            _ ≤ r * |a₁| + r * |b₁| := by
                gcongr
                · exact abs_le.2 ⟨by linarith, hη2⟩
                · exact abs_le.2 ⟨by linarith, hξ2⟩
            _ = A * r := by rw [hAdef]; ring
        have ht : |(t₀ + p.1 * a₁ + p.2 * b₁) - t₀| ≤ A * r := by
          rw [show (t₀ + p.1 * a₁ + p.2 * b₁) - t₀ = p.1 * a₁ + p.2 * b₁ by ring]
          exact habs
        have he := (hdiff _ ht).trans (mul_le_mul_of_nonneg_left ht hε0)
        obtain ⟨he1, he2⟩ := abs_le.1 he
        obtain ⟨hA1, hA2⟩ := abs_le.1 habs
        have hθκ : θ * κ = ε * (A * r) := by
          rw [hθdef]; field_simp
        have hpκ : θ * κ < p.2 * κ := mul_lt_mul_of_pos_right hξ hκ
        have hp2κ : p.2 * κ ≤ r * κ := mul_le_mul_of_nonneg_right hξ2 hκ.le
        have key : H t₀ + p.1 * (l * a₁) + p.2 * b₂
            = H (t₀ + p.1 * a₁ + p.2 * b₁) + p.2 * κ
              - (H (t₀ + p.1 * a₁ + p.2 * b₁) - H t₀
                - l * ((t₀ + p.1 * a₁ + p.2 * b₁) - t₀)) := by
          rw [hκdef]; ring
        have hmem : (t₀ + p.1 * a₁ + p.2 * b₁, H t₀ + p.1 * (l * a₁) + p.2 * b₂) ∈
            {q : ℝ × ℝ | q.1 ∈ Ioc (t₀ - R) (t₀ + R) ∧ q.2 ∈ Ioc (H q.1) (H q.1 + R)} := by
          refine ⟨⟨by linarith, by linarith⟩, ⟨?_, ?_⟩⟩
          · show H (t₀ + p.1 * a₁ + p.2 * b₁) < H t₀ + p.1 * (l * a₁) + p.2 * b₂
            rw [key]; linarith
          · show H t₀ + p.1 * (l * a₁) + p.2 * b₂ ≤ H (t₀ + p.1 * a₁ + p.2 * b₁) + R
            rw [key]; linarith
        rw [indicator_of_mem hmem]
        exact le_self_add
    · rw [indicator_of_notMem hp]
      exact zero_le
  calc ∫⁻ η in Ioc (-r) r, ∫⁻ ξ in Ioc 0 r,
        ENNReal.ofReal |F (t₀ + η * a₁ + ξ * b₁, H t₀ + η * (l * a₁) + ξ * b₂) - T|
      = ∫⁻ p, {q : ℝ × ℝ | q.1 ∈ Ioc (-r) r ∧ q.2 ∈ Ioc ((fun _ : ℝ => (0:ℝ)) q.1)
        ((fun _ : ℝ => r) q.1)}.indicator
        (fun p : ℝ × ℝ => ENNReal.ofReal
          |F (t₀ + p.1 * a₁ + p.2 * b₁, H t₀ + p.1 * (l * a₁) + p.2 * b₂) - T|) p := h1.symm
    _ ≤ ∫⁻ p : ℝ × ℝ,
        ({q : ℝ × ℝ | q.1 ∈ Ioc (t₀ - R) (t₀ + R) ∧ q.2 ∈ Ioc (H q.1) (H q.1 + R)}.indicator
          (fun q : ℝ × ℝ => ENNReal.ofReal |F q - T|)
          (t₀ + p.1 * a₁ + p.2 * b₁, H t₀ + p.1 * (l * a₁) + p.2 * b₂)
        + (Ioc (-r) r ×ˢ Ioc (0:ℝ) θ).indicator (fun _ => ENNReal.ofReal (C + |T|)) p) :=
          lintegral_mono h2
    _ = (∫⁻ p : ℝ × ℝ,
        {q : ℝ × ℝ | q.1 ∈ Ioc (t₀ - R) (t₀ + R) ∧ q.2 ∈ Ioc (H q.1) (H q.1 + R)}.indicator
          (fun q : ℝ × ℝ => ENNReal.ofReal |F q - T|)
          (t₀ + p.1 * a₁ + p.2 * b₁, H t₀ + p.1 * (l * a₁) + p.2 * b₂))
        + ∫⁻ p : ℝ × ℝ, (Ioc (-r) r ×ˢ Ioc (0:ℝ) θ).indicator
          (fun _ => ENNReal.ofReal (C + |T|)) p :=
          lintegral_add_right _ (measurable_const.indicator hS₂)
    _ = ENNReal.ofReal |(a₁ * b₂ - b₁ * (l * a₁))⁻¹| *
          (∫⁻ q : ℝ × ℝ,
            {q : ℝ × ℝ | q.1 ∈ Ioc (t₀ - R) (t₀ + R) ∧ q.2 ∈ Ioc (H q.1) (H q.1 + R)}.indicator
              (fun q : ℝ × ℝ => ENNReal.ofReal |F q - T|) q)
        + ENNReal.ofReal (C + |T|) * volume (Ioc (-r) r ×ˢ Ioc (0:ℝ) θ) := by
          rw [lintegral_indicator_const hS₂]
          congr 1
          exact para_lintegral_comp_affine _ (hG.indicator hCyl) t₀ (H t₀) a₁ b₁ (l * a₁) b₂
            hdet
    _ = _ := by
          rw [para_lintegral_region hG hH (hH.add_const R), Measure.volume_eq_prod,
            Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc,
            ← ENNReal.ofReal_mul (by linarith)]
          congr 3
          ring

/-- The main estimate in real form. -/
private theorem para_real_bound {F : ℝ × ℝ → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ p, |F p| ≤ C)
    {H : ℝ → ℝ} (hH : Measurable H) {t₀ l T a₁ b₁ b₂ ε r : ℝ} (ha₁ : a₁ ≠ 0)
    (hκ : 0 < b₂ - l * b₁) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hr : 0 < r)
    (hdiff : ∀ t, |t - t₀| ≤ (|a₁| + |b₁|) * r →
      |H t - H t₀ - l * (t - t₀)| ≤ ε * |t - t₀|) :
    paraDev F t₀ (H t₀) a₁ (l * a₁) b₁ b₂ T r
      ≤ |(a₁ * b₂ - b₁ * (l * a₁))⁻¹| * (|a₁| + |b₁| + (b₂ - l * b₁)) ^ 2 *
          cylDevUp F H t₀ T ((|a₁| + |b₁| + (b₂ - l * b₁)) * r)
        + 2 * (C + |T|) * (|a₁| + |b₁|) / (b₂ - l * b₁) * ε := by
  have hA : 0 ≤ |a₁| + |b₁| := by positivity
  have hc : 0 < |a₁| + |b₁| + (b₂ - l * b₁) := by linarith
  have hcr : 0 < (|a₁| + |b₁| + (b₂ - l * b₁)) * r := mul_pos hc hr
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hM : 0 ≤ C + |T| := by positivity
  have hbound : ∀ q, |F q - T| ≤ C + |T| := fun q =>
    (abs_sub _ _).trans (by linarith [hC q])
  have hmain := para_main_ineq hF hC hH ha₁ hκ hε0 hr (T := T)
    (R := (|a₁| + |b₁| + (b₂ - l * b₁)) * r) (by nlinarith [mul_pos hκ hr])
    (by nlinarith [mul_nonneg (sub_nonneg.2 hε1) (mul_nonneg hA hr.le)]) hdiff
  have hP : r ^ 2 * paraDev F t₀ (H t₀) a₁ (l * a₁) b₁ b₂ T r
      = (∫⁻ η in Ioc (-r) r, ∫⁻ ξ in Ioc 0 r,
          ENNReal.ofReal
            |F (t₀ + η * a₁ + ξ * b₁, H t₀ + η * (l * a₁) + ξ * b₂) - T|).toReal := by
    rw [paraDev, ← mul_assoc, mul_one_div_cancel (by positivity), one_mul]
    exact para_iter_toReal (f := fun p : ℝ × ℝ =>
        |F (t₀ + p.1 * a₁ + p.2 * b₁, H t₀ + p.1 * (l * a₁) + p.2 * b₂) - T|)
      (by fun_prop) (fun p => abs_nonneg _) (fun p => hbound _) (lo := fun _ => 0)
      (hi := fun _ => r) measurable_const measurable_const (fun _ => hr.le) (by linarith)
  have hQ : ((|a₁| + |b₁| + (b₂ - l * b₁)) * r) ^ 2 *
        cylDevUp F H t₀ T ((|a₁| + |b₁| + (b₂ - l * b₁)) * r)
      = (∫⁻ t in Ioc (t₀ - (|a₁| + |b₁| + (b₂ - l * b₁)) * r)
            (t₀ + (|a₁| + |b₁| + (b₂ - l * b₁)) * r),
          ∫⁻ τ in Ioc (H t) (H t + (|a₁| + |b₁| + (b₂ - l * b₁)) * r),
            ENNReal.ofReal |F (t, τ) - T|).toReal := by
    rw [cylDevUp, ← mul_assoc, mul_one_div_cancel (by positivity), one_mul]
    exact para_iter_toReal (f := fun p => |F p - T|) (by fun_prop) (fun p => abs_nonneg _)
      hbound hH (hH.add_const _) (fun t => by linarith) (by linarith)
  have hfin := para_iter_ne_top (φ := fun q => ENNReal.ofReal |F q - T|)
    (fun q => ENNReal.ofReal_le_ofReal (hbound q)) ENNReal.ofReal_ne_top H
    ((|a₁| + |b₁| + (b₂ - l * b₁)) * r) (t₀ - (|a₁| + |b₁| + (b₂ - l * b₁)) * r)
    (t₀ + (|a₁| + |b₁| + (b₂ - l * b₁)) * r)
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩) hmain
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top), ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_ofReal hM,
    ENNReal.toReal_ofReal (by positivity), ← hP, ← hQ] at hreal
  have hr2 : 0 < r ^ 2 := by positivity
  refine le_of_mul_le_mul_left ?_ hr2
  calc r ^ 2 * paraDev F t₀ (H t₀) a₁ (l * a₁) b₁ b₂ T r ≤ _ := hreal
    _ = r ^ 2 * (|(a₁ * b₂ - b₁ * (l * a₁))⁻¹| * (|a₁| + |b₁| + (b₂ - l * b₁)) ^ 2 *
          cylDevUp F H t₀ T ((|a₁| + |b₁| + (b₂ - l * b₁)) * r)
        + 2 * (C + |T|) * (|a₁| + |b₁|) / (b₂ - l * b₁) * ε) := by ring

theorem para_of_cylUp {F : ℝ × ℝ → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ p, |F p| ≤ C)
    {H : ℝ → ℝ} (hH : Measurable H) {t₀ l T a₁ a₂ b₁ b₂ : ℝ} (hd : HasDerivAt H l t₀)
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ = l * a₁) (hb : 0 < b₂ - l * b₁)
    (htr : Tendsto (cylDevUp F H t₀ T) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (paraDev F t₀ (H t₀) a₁ a₂ b₁ b₂ T) (𝓝[>] 0) (𝓝 0) := by
  subst ha₂
  have hA : 0 < |a₁| + |b₁| := by have := abs_pos.2 ha₁; positivity
  have hc : 0 < |a₁| + |b₁| + (b₂ - l * b₁) := by linarith
  have hcr : Tendsto (fun r => (|a₁| + |b₁| + (b₂ - l * b₁)) * r) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall
      fun r (hr : 0 < r) => mul_pos hc hr⟩
    have := ((continuous_const_mul (|a₁| + |b₁| + (b₂ - l * b₁))).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  refine para_tendsto_of_eps_bound (htr.comp hcr)
    (K₁ := |(a₁ * b₂ - b₁ * (l * a₁))⁻¹| * (|a₁| + |b₁| + (b₂ - l * b₁)) ^ 2)
    (K₂ := 2 * (C + |T|) * (|a₁| + |b₁|) / (b₂ - l * b₁)) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [paraDev]
    exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by linarith)
      fun η _ => intervalIntegral.integral_nonneg hr.le fun ξ _ => abs_nonneg _)
  · intro ε hε hε1
    obtain ⟨δ, hδ, hdδ⟩ := para_deriv_bound hd hε
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (div_pos hδ hA))]
      with r (hr : 0 < r) hrδ
    have hdiff : ∀ t, |t - t₀| ≤ (|a₁| + |b₁|) * r →
        |H t - H t₀ - l * (t - t₀)| ≤ ε * |t - t₀| := by
      intro t ht
      apply hdδ
      calc |t - t₀| ≤ (|a₁| + |b₁|) * r := ht
        _ < δ := by rwa [lt_div_iff₀ hA, mul_comm] at hrδ
    exact para_real_bound hF hC hH ha₁ hb hε.le hε1 hr hdiff

theorem para_of_cylDown {F : ℝ × ℝ → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ p, |F p| ≤ C)
    {H : ℝ → ℝ} (hH : Measurable H) {t₀ l T a₁ a₂ b₁ b₂ : ℝ} (hd : HasDerivAt H l t₀)
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ = l * a₁) (hb : b₂ - l * b₁ < 0)
    (htr : Tendsto (cylDevDown F H t₀ T) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (paraDev F t₀ (H t₀) a₁ a₂ b₁ b₂ T) (𝓝[>] 0) (𝓝 0) := by
  have hF' : Measurable fun p : ℝ × ℝ => F (p.1, -p.2) := by fun_prop
  have hC' : ∀ p : ℝ × ℝ, |(fun p : ℝ × ℝ => F (p.1, -p.2)) p| ≤ C := fun p => hC _
  have hH' : Measurable fun t => -H t := hH.neg
  have hd' : HasDerivAt (fun t => -H t) (-l) t₀ := hd.neg
  have ha₂' : -a₂ = -l * a₁ := by rw [ha₂]; ring
  have hb' : 0 < -b₂ - (-l) * b₁ := by linarith
  have hcyl : cylDevUp (fun p : ℝ × ℝ => F (p.1, -p.2)) (fun t => -H t) t₀ T
      = cylDevDown F H t₀ T := by
    funext R
    rw [cylDevUp, cylDevDown]
    congr 1
    apply intervalIntegral.integral_congr
    intro t _
    simp only
    rw [intervalIntegral.integral_comp_neg (fun τ => |F (t, τ) - T|)]
    congr 1 <;> ring
  have hpara : paraDev (fun p : ℝ × ℝ => F (p.1, -p.2)) t₀ ((fun t => -H t) t₀) a₁ (-a₂) b₁
      (-b₂) T = paraDev F t₀ (H t₀) a₁ a₂ b₁ b₂ T := by
    funext r
    rw [paraDev, paraDev]
    congr 1
    apply intervalIntegral.integral_congr
    intro η _
    apply intervalIntegral.integral_congr
    intro ξ _
    simp only
    congr 3
    exact Prod.ext rfl (by ring)
  rw [← hpara]
  exact para_of_cylUp hF' hC' hH' hd' ha₁ ha₂' hb' (hcyl ▸ htr)

end Submission.Obl.br3_directional_bv_transverse_curve_traces.Traces
