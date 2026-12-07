import Mathlib

/-!
# The abstract energy argument for `energy_dissipation`

On a finite measure space `(M, μ)`, let `w, v : ℝ → M → ℝ` with `∂ₜ w = v` (for `t > 0`),
`|w| ≤ C`, `|v| ≤ B` for `t ≥ 1`, and the symmetry relation `hsymm`, which is what the
symmetry of the Laplacian gives for the conformal flow. Then the energy
`F(t) = ∫ Q(1,t) dμ`, with the pointwise
`Q(s,t) = -½ (w t - w s) (e^{2 w t}(v t - k) + e^{2 w s}(v s - k)) - (k/2)(e^{2 w t} - e^{2 w s})`,
satisfies `F(t) - F(s) = ∫ Q(s,t) dμ`, hence `F'(t) = -∫ e^{2w} v² dμ`; it is bounded, so
`∫ v(t)² dμ` cannot stay bounded below, and `hlow` turns this into uniform smallness of `v`
at arbitrarily late times.

In the formalization below the energy is `∫ enG k w v t dμ` (it differs from `∫ Q(1,t) dμ`
by a constant), `enQ` is `Q`, and `EnUB` is the class of families of functions which are
continuous and uniformly bounded at times `t ≥ 1` (hence integrable for a finite measure).
-/

open Set Filter Topology MeasureTheory

namespace Submission.Obl.SphereFlow__StationaryLimit__energy_dissipation

section EnergyUB

variable {M : Type*} [TopologicalSpace M]

/-- A family of real functions on `M`, continuous and uniformly bounded at times `t ≥ 1`. -/
def EnUB (f : ℝ → M → ℝ) : Prop :=
  (∀ t, 1 ≤ t → Continuous (f t)) ∧ ∃ K, ∀ t, 1 ≤ t → ∀ x, |f t x| ≤ K

theorem EnUB.add {f g : ℝ → M → ℝ} (hf : EnUB f) (hg : EnUB g) :
    EnUB (fun t x => f t x + g t x) := by
  obtain ⟨hfc, K, hK⟩ := hf
  obtain ⟨hgc, L, hL⟩ := hg
  exact ⟨fun t ht => (hfc t ht).add (hgc t ht), K + L, fun t ht x =>
    (abs_add_le _ _).trans (add_le_add (hK t ht x) (hL t ht x))⟩

theorem EnUB.sub {f g : ℝ → M → ℝ} (hf : EnUB f) (hg : EnUB g) :
    EnUB (fun t x => f t x - g t x) := by
  obtain ⟨hfc, K, hK⟩ := hf
  obtain ⟨hgc, L, hL⟩ := hg
  exact ⟨fun t ht => (hfc t ht).sub (hgc t ht), K + L, fun t ht x =>
    (abs_sub _ _).trans (add_le_add (hK t ht x) (hL t ht x))⟩

theorem EnUB.mul {f g : ℝ → M → ℝ} (hf : EnUB f) (hg : EnUB g) :
    EnUB (fun t x => f t x * g t x) := by
  obtain ⟨hfc, K, hK⟩ := hf
  obtain ⟨hgc, L, hL⟩ := hg
  refine ⟨fun t ht => (hfc t ht).mul (hgc t ht), K * L, fun t ht x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hK t ht x) (hL t ht x) (abs_nonneg _) ((abs_nonneg _).trans (hK t ht x))

theorem EnUB.const (c : ℝ) : EnUB (fun (_ : ℝ) (_ : M) => c) :=
  ⟨fun _ _ => continuous_const, |c|, fun _ _ _ => le_rfl⟩

theorem EnUB.freeze {f : ℝ → M → ℝ} (hf : EnUB f) {s : ℝ} (hs : 1 ≤ s) :
    EnUB (fun (_ : ℝ) x => f s x) := by
  obtain ⟨hfc, K, hK⟩ := hf
  exact ⟨fun _ _ => hfc s hs, K, fun _ _ x => hK s hs x⟩

theorem EnUB.rexp {f : ℝ → M → ℝ} (hf : EnUB f) : EnUB (fun t x => Real.exp (f t x)) := by
  obtain ⟨hfc, K, hK⟩ := hf
  refine ⟨fun t ht => Real.continuous_exp.comp (hfc t ht), Real.exp K, fun t ht x => ?_⟩
  rw [Real.abs_exp]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hK t ht x))

theorem EnUB.sq {f : ℝ → M → ℝ} (hf : EnUB f) : EnUB (fun t x => f t x ^ 2) := by
  simpa only [pow_two] using hf.mul hf

theorem EnUB.integrable [MeasurableSpace M] [OpensMeasurableSpace M] (μ : Measure M)
    [IsFiniteMeasure μ] {f : ℝ → M → ℝ} (hf : EnUB f) {t : ℝ} (ht : 1 ≤ t) :
    Integrable (f t) μ := by
  obtain ⟨hfc, K, hK⟩ := hf
  exact (integrable_const K).mono' (hfc t ht).aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hK t ht x)

end EnergyUB

/-- The pointwise energy increment `Q(s,t)`. -/
noncomputable def enQ {M : Type*} (k : ℝ) (w v : ℝ → M → ℝ) (s t : ℝ) (x : M) : ℝ :=
  -(1/2) * (w t x - w s x) *
      (Real.exp (2 * w t x) * (v t x - k) + Real.exp (2 * w s x) * (v s x - k))
    - (k/2) * (Real.exp (2 * w t x) - Real.exp (2 * w s x))

/-- The energy density at time `t`. -/
noncomputable def enG {M : Type*} (k : ℝ) (w v : ℝ → M → ℝ) (t : ℝ) (x : M) : ℝ :=
  -(1/2) * (w t x - w 1 x) *
      (Real.exp (2 * w t x) * (v t x - k) - Real.exp (2 * w 1 x) * (v 1 x - k))
    - Real.exp (2 * w 1 x) * (v 1 x - k) * (w t x - w 1 x) - (k/2) * Real.exp (2 * w t x)

/-- Mean value inequality for `w`. -/
theorem en_w_lip {M : Type*} {w v : ℝ → M → ℝ} {B : ℝ}
    (hderiv : ∀ x t, 0 < t → HasDerivAt (fun s => w s x) (v t x) t)
    (hvB : ∀ t, 1 ≤ t → ∀ x, |v t x| ≤ B) (x : M) {s t : ℝ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    |w t x - w s x| ≤ B * |t - s| := by
  have := (convex_Ici (1:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => w s x) (f' := fun s => v s x)
    (fun y hy => (hderiv x y (by linarith [mem_Ici.mp hy])).hasDerivWithinAt)
    (fun y hy => by rw [Real.norm_eq_abs]; exact hvB y hy x) (mem_Ici.mpr hs) (mem_Ici.mpr ht)
  simpa only [Real.norm_eq_abs] using this

/-- Mean value inequality for `exp (2 w)`. -/
theorem en_E_lip {M : Type*} {w v : ℝ → M → ℝ} {C B : ℝ}
    (hderiv : ∀ x t, 0 < t → HasDerivAt (fun s => w s x) (v t x) t)
    (hwC : ∀ t, 1 ≤ t → ∀ x, |w t x| ≤ C)
    (hvB : ∀ t, 1 ≤ t → ∀ x, |v t x| ≤ B) (x : M) {s t : ℝ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    |Real.exp (2 * w t x) - Real.exp (2 * w s x)| ≤ Real.exp (2 * C) * (2 * B) * |t - s| := by
  have := (convex_Ici (1:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => Real.exp (2 * w s x)) (f' := fun s => Real.exp (2 * w s x) * (2 * v s x))
    (C := Real.exp (2 * C) * (2 * B))
    (fun y hy => ((hderiv x y (by linarith [mem_Ici.mp hy])).const_mul 2).exp.hasDerivWithinAt)
    (fun y hy => by
      have hy' : 1 ≤ y := hy
      rw [Real.norm_eq_abs, abs_mul, Real.abs_exp, abs_mul, abs_two]
      have h1 : Real.exp (2 * w y x) ≤ Real.exp (2 * C) :=
        Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hwC y hy' x)).2])
      have h2 : |v y x| ≤ B := hvB y hy' x
      exact mul_le_mul h1 (by linarith) (by positivity) (Real.exp_pos _).le)
    (mem_Ici.mpr hs) (mem_Ici.mpr ht)
  simpa only [Real.norm_eq_abs] using this

section EnergyLemmas

variable {M : Type*} [TopologicalSpace M]

theorem enUB_E {w : ℝ → M → ℝ} (hW : EnUB w) : EnUB (fun t x => Real.exp (2 * w t x)) :=
  ((EnUB.const 2).mul hW).rexp

theorem enUB_G (k : ℝ) {w v : ℝ → M → ℝ} (hW : EnUB w) (hV : EnUB v) : EnUB (enG k w v) := by
  have hE := enUB_E hW
  have hW1 := hW.freeze (s := 1) le_rfl
  have hV1 := hV.freeze (s := 1) le_rfl
  have hE1 := hE.freeze (s := 1) le_rfl
  have hk := EnUB.const (M := M) k
  exact ((((EnUB.const _).mul (hW.sub hW1)).mul
    ((hE.mul (hV.sub hk)).sub (hE1.mul (hV1.sub hk)))).sub
    ((hE1.mul (hV1.sub hk)).mul (hW.sub hW1))).sub ((EnUB.const _).mul hE)

theorem enUB_Q (k : ℝ) {w v : ℝ → M → ℝ} (hW : EnUB w) (hV : EnUB v) {s : ℝ} (hs : 1 ≤ s) :
    EnUB (fun t x => enQ k w v s t x) := by
  have hE := enUB_E hW
  have hWs := hW.freeze hs
  have hVs := hV.freeze hs
  have hEs := hE.freeze hs
  have hk := EnUB.const (M := M) k
  exact (((EnUB.const _).mul (hW.sub hWs)).mul
    ((hE.mul (hV.sub hk)).add (hEs.mul (hVs.sub hk)))).sub ((EnUB.const _).mul (hE.sub hEs))

/-- The energy identity `F(t) - F(s) = ∫ Q(s,t)`. -/
theorem en_diff [MeasurableSpace M] [OpensMeasurableSpace M] (μ : Measure M) [IsFiniteMeasure μ]
    (k : ℝ) {w v : ℝ → M → ℝ} (hW : EnUB w) (hV : EnUB v)
    (hsymm : ∀ s t, 1 ≤ s → 1 ≤ t →
      ∫ x, (w s x - w 1 x) *
          (Real.exp (2 * w t x) * (v t x - k) - Real.exp (2 * w 1 x) * (v 1 x - k)) ∂μ =
        ∫ x, (w t x - w 1 x) *
          (Real.exp (2 * w s x) * (v s x - k) - Real.exp (2 * w 1 x) * (v 1 x - k)) ∂μ)
    {s t : ℝ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    ∫ x, enG k w v t x ∂μ - ∫ x, enG k w v s x ∂μ = ∫ x, enQ k w v s t x ∂μ := by
  have hE := enUB_E hW
  have hW1 := hW.freeze (s := 1) le_rfl
  have hV1 := hV.freeze (s := 1) le_rfl
  have hE1 := hE.freeze (s := 1) le_rfl
  have hWs := hW.freeze hs
  have hVs := hV.freeze hs
  have hEs := hE.freeze hs
  have hk := EnUB.const (M := M) k
  have I1 : Integrable (enG k w v t) μ := (enUB_G k hW hV).integrable μ ht
  have I2 : Integrable (enG k w v s) μ := (enUB_G k hW hV).integrable μ hs
  have I12 : Integrable (fun x => enG k w v t x - enG k w v s x) μ := I1.sub I2
  have I3 : Integrable (enQ k w v s t) μ := (enUB_Q k hW hV hs).integrable μ ht
  have I4 : Integrable (fun x => (w s x - w 1 x) *
      (Real.exp (2 * w t x) * (v t x - k) - Real.exp (2 * w 1 x) * (v 1 x - k))) μ :=
    ((hWs.sub hW1).mul ((hE.mul (hV.sub hk)).sub (hE1.mul (hV1.sub hk)))).integrable μ ht
  have I5 : Integrable (fun x => (w t x - w 1 x) *
      (Real.exp (2 * w s x) * (v s x - k) - Real.exp (2 * w 1 x) * (v 1 x - k))) μ :=
    ((hW.sub hW1).mul ((hEs.mul (hVs.sub hk)).sub (hE1.mul (hV1.sub hk)))).integrable μ ht
  have key : ∫ x, (enG k w v t x - enG k w v s x - enQ k w v s t x) ∂μ
      = (1/2) * (∫ x, (w t x - w 1 x) *
          (Real.exp (2 * w s x) * (v s x - k) - Real.exp (2 * w 1 x) * (v 1 x - k)) ∂μ
        - ∫ x, (w s x - w 1 x) *
          (Real.exp (2 * w t x) * (v t x - k) - Real.exp (2 * w 1 x) * (v 1 x - k)) ∂μ) := by
    rw [← integral_sub I5 I4, ← integral_const_mul]
    congr 1
    funext x
    simp only [enG, enQ]
    ring
  rw [integral_sub I12 I3, integral_sub I1 I2, hsymm s t hs ht, sub_self, mul_zero] at key
  linarith

/-- The energy is bounded at times `t ≥ 1`. -/
theorem en_bdd [MeasurableSpace M] (μ : Measure M) [IsFiniteMeasure μ] (k : ℝ)
    {w v : ℝ → M → ℝ} (hW : EnUB w) (hV : EnUB v) :
    ∃ K, ∀ t, 1 ≤ t → |∫ x, enG k w v t x ∂μ| ≤ K := by
  obtain ⟨-, K, hK⟩ := enUB_G k hW hV
  refine ⟨K * μ.real univ, fun t ht => ?_⟩
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := enG k w v t) (C := K)
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hK t ht x)
  rwa [Real.norm_eq_abs] at this

theorem en_abs_comb {a S b k A KS Bb : ℝ} (ha : |a| ≤ A) (hS : |S| ≤ KS) (hb : |b| ≤ Bb) :
    |-(1/2) * a * S - (k/2) * b| ≤ 1/2 * (A * KS) + |k|/2 * Bb := by
  have hA : 0 ≤ A := (abs_nonneg _).trans ha
  have e1 : |-(1/2) * a * S| = 1/2 * (|a| * |S|) := by
    rw [abs_mul, abs_mul]
    norm_num
    ring
  have e2 : |(k/2) * b| = |k|/2 * |b| := by
    rw [abs_mul, abs_div]
    norm_num
  have h1 : |a| * |S| ≤ A * KS := mul_le_mul ha hS (abs_nonneg _) hA
  have h2 : |k|/2 * |b| ≤ |k|/2 * Bb := mul_le_mul_of_nonneg_left hb (by positivity)
  calc |-(1/2) * a * S - (k/2) * b| ≤ |-(1/2) * a * S| + |(k/2) * b| := abs_sub _ _
    _ = 1/2 * (|a| * |S|) + |k|/2 * |b| := by rw [e1, e2]
    _ ≤ 1/2 * (A * KS) + |k|/2 * Bb := by linarith

/-- The derivative of the energy. -/
theorem en_hasDerivAt [MeasurableSpace M] [OpensMeasurableSpace M] (μ : Measure M)
    [IsFiniteMeasure μ] (k C B : ℝ) {w v : ℝ → M → ℝ} (hW : EnUB w) (hV : EnUB v)
    (hderiv : ∀ x t, 0 < t → HasDerivAt (fun s => w s x) (v t x) t)
    (hv_tcont : ∀ x t, 0 < t → ContinuousAt (fun s => v s x) t)
    (hwC : ∀ t, 1 ≤ t → ∀ x, |w t x| ≤ C)
    (hvB : ∀ t, 1 ≤ t → ∀ x, |v t x| ≤ B)
    (hsymm : ∀ s t, 1 ≤ s → 1 ≤ t →
      ∫ x, (w s x - w 1 x) *
          (Real.exp (2 * w t x) * (v t x - k) - Real.exp (2 * w 1 x) * (v 1 x - k)) ∂μ =
        ∫ x, (w t x - w 1 x) *
          (Real.exp (2 * w s x) * (v s x - k) - Real.exp (2 * w 1 x) * (v 1 x - k)) ∂μ)
    {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun s => ∫ x, enG k w v s x ∂μ)
      (-∫ x, Real.exp (2 * w t x) * v t x ^ 2 ∂μ) t := by
  have ht0 : 0 < t := by linarith
  have ht1 : 1 ≤ t := ht.le
  have hE := enUB_E hW
  have hk := EnUB.const (M := M) k
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hev1 : ∀ᶠ h in 𝓝[≠] (0:ℝ), 1 ≤ t + h := by
    have : ∀ᶠ h in 𝓝 (0:ℝ), 1 ≤ t + h := by
      filter_upwards [Ioo_mem_nhds (show 1 - t < (0:ℝ) by linarith)
        (show (0:ℝ) < t - 1 by linarith)] with h hh
      linarith [hh.1]
    exact nhdsWithin_le_nhds this
  have hev0 : ∀ᶠ h in 𝓝[≠] (0:ℝ), h ≠ 0 := self_mem_nhdsWithin
  have heq : (fun h : ℝ => ∫ x, h⁻¹ * enQ k w v t (t + h) x ∂μ) =ᶠ[𝓝[≠] 0]
      (fun h : ℝ => h⁻¹ • (∫ x, enG k w v (t + h) x ∂μ - ∫ x, enG k w v t x ∂μ)) := by
    filter_upwards [hev1] with h hh
    rw [smul_eq_mul, en_diff μ k hW hV hsymm ht1 hh, integral_const_mul]
  refine Tendsto.congr' heq ?_
  rw [← integral_neg]
  obtain ⟨KS, hKS⟩ : ∃ KS, ∀ s, 1 ≤ s → ∀ x,
      |Real.exp (2 * w s x) * (v s x - k) + Real.exp (2 * w t x) * (v t x - k)| ≤ KS :=
    ((hE.mul (hV.sub hk)).add ((hE.mul (hV.sub hk)).freeze ht1)).2
  refine tendsto_integral_filter_of_dominated_convergence
    (fun _ => 1/2 * (B * KS) + |k|/2 * (Real.exp (2 * C) * (2 * B))) ?_ ?_
    (integrable_const _) ?_
  · filter_upwards [hev1] with h hh
    exact (continuous_const.mul ((enUB_Q k hW hV ht1).1 (t + h) hh)).aestronglyMeasurable
  · filter_upwards [hev1, hev0] with h hh hh0
    refine ae_of_all _ fun x => ?_
    have hw' : |w (t + h) x - w t x| ≤ B * |h| := by
      have := en_w_lip hderiv hvB x ht1 hh
      rwa [add_sub_cancel_left] at this
    have hE' : |Real.exp (2 * w (t + h) x) - Real.exp (2 * w t x)| ≤
        Real.exp (2 * C) * (2 * B) * |h| := by
      have := en_E_lip hderiv hwC hvB x ht1 hh
      rwa [add_sub_cancel_left] at this
    have hhpos : 0 < |h| := abs_pos.mpr hh0
    have ha : |h⁻¹ * (w (t + h) x - w t x)| ≤ B := by
      rw [abs_mul, abs_inv, inv_mul_le_iff₀ hhpos]
      linarith
    have hb : |h⁻¹ * (Real.exp (2 * w (t + h) x) - Real.exp (2 * w t x))| ≤
        Real.exp (2 * C) * (2 * B) := by
      rw [abs_mul, abs_inv, inv_mul_le_iff₀ hhpos]
      linarith
    have hrw : h⁻¹ * enQ k w v t (t + h) x =
        -(1/2) * (h⁻¹ * (w (t + h) x - w t x)) *
          (Real.exp (2 * w (t + h) x) * (v (t + h) x - k) + Real.exp (2 * w t x) * (v t x - k))
        - (k/2) * (h⁻¹ * (Real.exp (2 * w (t + h) x) - Real.exp (2 * w t x))) := by
      simp only [enQ]
      ring
    rw [Real.norm_eq_abs, hrw]
    exact en_abs_comb ha (hKS (t + h) hh x) hb
  · refine ae_of_all _ fun x => ?_
    have hlim_t : Tendsto (fun h : ℝ => t + h) (𝓝[≠] 0) (𝓝 t) := by
      have : Tendsto (fun h : ℝ => t + h) (𝓝 0) (𝓝 (t + 0)) :=
        tendsto_const_nhds.add tendsto_id
      rw [add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hwl : Tendsto (fun h => w (t + h) x) (𝓝[≠] 0) (𝓝 (w t x)) :=
      (hderiv x t ht0).continuousAt.tendsto.comp hlim_t
    have hvl : Tendsto (fun h => v (t + h) x) (𝓝[≠] 0) (𝓝 (v t x)) :=
      (hv_tcont x t ht0).tendsto.comp hlim_t
    have hEl : Tendsto (fun h => Real.exp (2 * w (t + h) x)) (𝓝[≠] 0)
        (𝓝 (Real.exp (2 * w t x))) :=
      (Real.continuous_exp.tendsto _).comp (hwl.const_mul 2)
    have hA : Tendsto (fun h : ℝ => h⁻¹ * (w (t + h) x - w t x)) (𝓝[≠] 0) (𝓝 (v t x)) := by
      simpa only [smul_eq_mul] using (hderiv x t ht0).tendsto_slope_zero
    have hB : Tendsto (fun h : ℝ => h⁻¹ * (Real.exp (2 * w (t + h) x) - Real.exp (2 * w t x)))
        (𝓝[≠] 0) (𝓝 (Real.exp (2 * w t x) * (2 * v t x))) := by
      simpa only [smul_eq_mul] using ((hderiv x t ht0).const_mul 2).exp.tendsto_slope_zero
    have hS : Tendsto (fun h => Real.exp (2 * w (t + h) x) * (v (t + h) x - k) +
        Real.exp (2 * w t x) * (v t x - k)) (𝓝[≠] 0)
        (𝓝 (Real.exp (2 * w t x) * (v t x - k) + Real.exp (2 * w t x) * (v t x - k))) :=
      (hEl.mul (hvl.sub_const k)).add_const _
    have hall := ((hA.const_mul (-(1/2))).mul hS).sub (hB.const_mul (k/2))
    have hfun : (fun h : ℝ => h⁻¹ * enQ k w v t (t + h) x) = (fun h : ℝ =>
        -(1/2) * (h⁻¹ * (w (t + h) x - w t x)) *
          (Real.exp (2 * w (t + h) x) * (v (t + h) x - k) + Real.exp (2 * w t x) * (v t x - k))
        - (k/2) * (h⁻¹ * (Real.exp (2 * w (t + h) x) - Real.exp (2 * w t x)))) := by
      funext h
      simp only [enQ]
      ring
    have hval : -(Real.exp (2 * w t x) * v t x ^ 2) =
        -(1/2) * v t x * (Real.exp (2 * w t x) * (v t x - k) + Real.exp (2 * w t x) * (v t x - k))
        - (k/2) * (Real.exp (2 * w t x) * (2 * v t x)) := by
      ring
    rw [← hfun, ← hval] at hall
    exact hall

/-- Lower bound for the dissipation, from `hlow`. -/
theorem en_lower [MeasurableSpace M] [OpensMeasurableSpace M] (μ : Measure M)
    [IsFiniteMeasure μ] (C c : ℝ) {w v : ℝ → M → ℝ} (hW : EnUB w) (hV : EnUB v)
    (hwC : ∀ t, 1 ≤ t → ∀ x, |w t x| ≤ C) {t : ℝ} (ht : 1 ≤ t)
    (hc : c ≤ ∫ x, (v t x) ^ 2 ∂μ) :
    Real.exp (-(2 * C)) * c ≤ ∫ x, Real.exp (2 * w t x) * v t x ^ 2 ∂μ := by
  have I1 : Integrable (fun x => v t x ^ 2) μ := hV.sq.integrable μ ht
  have I2 : Integrable (fun x => Real.exp (2 * w t x) * v t x ^ 2) μ :=
    ((enUB_E hW).mul hV.sq).integrable μ ht
  calc Real.exp (-(2 * C)) * c ≤ Real.exp (-(2 * C)) * ∫ x, v t x ^ 2 ∂μ :=
        mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le
    _ = ∫ x, Real.exp (-(2 * C)) * v t x ^ 2 ∂μ := (integral_const_mul _ _).symm
    _ ≤ ∫ x, Real.exp (2 * w t x) * v t x ^ 2 ∂μ := by
        apply integral_mono (I1.const_mul _) I2
        intro x
        have : Real.exp (-(2 * C)) ≤ Real.exp (2 * w t x) :=
          Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hwC t ht x)).1])
        exact mul_le_mul_of_nonneg_right this (sq_nonneg _)

end EnergyLemmas

/-- A function with derivative `≤ -δ < 0` on `[T, ∞)` is not bounded there. -/
theorem en_contra {F F' : ℝ → ℝ} {T δ K : ℝ} (hδ : 0 < δ)
    (hF : ∀ t, T ≤ t → HasDerivAt F (F' t) t) (hF' : ∀ t, T ≤ t → F' t ≤ -δ)
    (hK : ∀ t, T ≤ t → |F t| ≤ K) : False := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK T le_rfl)
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * K / δ)
  have hnpos : (0:ℝ) < n := lt_of_le_of_lt (div_nonneg (by linarith) hδ.le) hn
  obtain ⟨c, hc, hcF⟩ := exists_hasDerivAt_eq_slope F F' (show T < T + n by linarith)
    (fun y hy => (hF y hy.1).continuousAt.continuousWithinAt)
    (fun y hy => hF y hy.1.le)
  have h1 := hF' c hc.1.le
  rw [hcF, add_sub_cancel_left, div_le_iff₀ hnpos] at h1
  have h2 := abs_le.mp (hK (T + n) (by linarith))
  have h3 := abs_le.mp (hK T le_rfl)
  rw [div_lt_iff₀ hδ] at hn
  nlinarith [h2.1, h2.2, h3.1, h3.2]

/-- The abstract energy argument. -/
theorem energy_abstract {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    (μ : Measure M) [IsFiniteMeasure μ]
    (k C B : ℝ) (w v : ℝ → M → ℝ)
    (hw_cont : ∀ t, 1 ≤ t → Continuous (w t))
    (hv_cont : ∀ t, 1 ≤ t → Continuous (v t))
    (hderiv : ∀ x t, 0 < t → HasDerivAt (fun s => w s x) (v t x) t)
    (hv_tcont : ∀ x t, 0 < t → ContinuousAt (fun s => v s x) t)
    (hwC : ∀ t, 1 ≤ t → ∀ x, |w t x| ≤ C)
    (hvB : ∀ t, 1 ≤ t → ∀ x, |v t x| ≤ B)
    (hsymm : ∀ s t, 1 ≤ s → 1 ≤ t →
      ∫ x, (w s x - w 1 x) *
          (Real.exp (2 * w t x) * (v t x - k) - Real.exp (2 * w 1 x) * (v 1 x - k)) ∂μ =
        ∫ x, (w t x - w 1 x) *
          (Real.exp (2 * w s x) * (v s x - k) - Real.exp (2 * w 1 x) * (v 1 x - k)) ∂μ)
    (hlow : ∀ ε > 0, ∃ c > 0, ∀ t, 1 ≤ t → (∃ x, ε < |v t x|) → c ≤ ∫ x, (v t x) ^ 2 ∂μ) :
    ∀ T ε : ℝ, 0 < ε → ∃ t : ℝ, T ≤ t ∧ ∀ x : M, |v t x| ≤ ε := by
  intro T ε hε
  by_contra hcon
  push Not at hcon
  obtain ⟨c, hc, hlowc⟩ := hlow ε hε
  have hW : EnUB w := ⟨hw_cont, C, hwC⟩
  have hV : EnUB v := ⟨hv_cont, B, hvB⟩
  obtain ⟨K, hK⟩ := en_bdd μ k hW hV
  have hT1 : ∀ t, max T 2 ≤ t → 1 ≤ t := fun t ht => by linarith [le_max_right T 2]
  have hTT : ∀ t, max T 2 ≤ t → T ≤ t := fun t ht => (le_max_left T 2).trans ht
  refine en_contra (F := fun s => ∫ x, enG k w v s x ∂μ)
    (F' := fun t => -∫ x, Real.exp (2 * w t x) * v t x ^ 2 ∂μ) (T := max T 2)
    (δ := Real.exp (-(2 * C)) * c) (K := K) (mul_pos (Real.exp_pos _) hc) ?_ ?_ ?_
  · intro t ht
    exact en_hasDerivAt μ k C B hW hV hderiv hv_tcont hwC hvB hsymm
      (by linarith [le_max_right T 2])
  · intro t ht
    have := en_lower μ C c hW hV hwC (hT1 t ht) (hlowc t (hT1 t ht) (hcon t (hTT t ht)))
    show -∫ x, Real.exp (2 * w t x) * v t x ^ 2 ∂μ ≤ -(Real.exp (-(2 * C)) * c)
    linarith
  · intro t ht
    exact hK t (hT1 t ht)

end Submission.Obl.SphereFlow__StationaryLimit__energy_dissipation
