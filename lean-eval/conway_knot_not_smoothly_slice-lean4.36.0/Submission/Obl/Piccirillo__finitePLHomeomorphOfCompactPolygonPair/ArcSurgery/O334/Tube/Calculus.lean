
import Mathlib

noncomputable section

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Filter Topology
open scoped ContDiff

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.FlagAdapted, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Calculus.lean:22-27, lib 73afa41051ce.
/-- A linear map of `ℝ × ℝ × ℝ` adapted to the flag of a tube: it maps `e₁ ↦ (m₁, 0, 0)`,
`e₂ ↦ (x, m₂, 0)` and `e₃ ↦ (y, 0, m₃)` with `m₁, m₂, m₃ > 0`. -/
def FlagAdapted (M : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ) : Prop :=
  0 < (M (1, 0, 0)).1 ∧ (M (1, 0, 0)).2 = 0 ∧
  0 < (M (0, 1, 0)).2.1 ∧ (M (0, 1, 0)).2.2 = 0 ∧
  (M (0, 0, 1)).2.1 = 0 ∧ 0 < (M (0, 0, 1)).2.2

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.flag_apply_basis, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Calculus.lean:29-34, lib 73afa41051ce.
/-- Decomposition of a linear map of `ℝ³` along the standard basis. -/
private theorem flag_apply_basis (M : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ) (a b c : ℝ) :
    M (a, b, c) = a • M (1, 0, 0) + b • M (0, 1, 0) + c • M (0, 0, 1) := by
  rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
  congr 1
  simp

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.FlagAdapted.injective, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Calculus.lean:36-70, lib 73afa41051ce.
theorem FlagAdapted.injective {M : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ} (h : FlagAdapted M) :
    Function.Injective M := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have h2a : (M (1, 0, 0)).2.1 = 0 := by rw [h2]; rfl
  have h2b : (M (1, 0, 0)).2.2 = 0 := by rw [h2]; rfl
  rw [injective_iff_map_eq_zero]
  rintro ⟨a, b, c⟩ hv
  rw [flag_apply_basis] at hv
  have hc : c * (M (0, 0, 1)).2.2 = 0 := by
    have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hv
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_zero, h2b, h4] at this
    linarith
  have hc' : c = 0 := by
    rcases mul_eq_zero.mp hc with h | h
    · exact h
    · exact absurd h h6.ne'
  have hb : b * (M (0, 1, 0)).2.1 = 0 := by
    have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hv
    simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul,
      Prod.snd_zero, Prod.fst_zero, h2a, h5] at this
    linarith
  have hb' : b = 0 := by
    rcases mul_eq_zero.mp hb with h | h
    · exact h
    · exact absurd h h3.ne'
  have ha : a * (M (1, 0, 0)).1 = 0 := by
    have := congrArg (fun p : ℝ × ℝ × ℝ => p.1) hv
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero, hb', hc'] at this
    linarith
  have ha' : a = 0 := by
    rcases mul_eq_zero.mp ha with h | h
    · exact h
    · exact absurd h h1.ne'
  rw [ha', hb', hc']
  rfl

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.flagAdapted_id, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Calculus.lean:78-79, lib 73afa41051ce.
theorem flagAdapted_id : FlagAdapted (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.flagAdapted_iff_coords, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Calculus.lean:81-88, lib 73afa41051ce.
/-- `FlagAdapted` with the vanishing of `(M e₁).2` split into its two coordinates. -/
private theorem flagAdapted_iff_coords (M : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ) :
    FlagAdapted M ↔ 0 < (M (1, 0, 0)).1 ∧ (M (1, 0, 0)).2.1 = 0 ∧ (M (1, 0, 0)).2.2 = 0 ∧
      0 < (M (0, 1, 0)).2.1 ∧ (M (0, 1, 0)).2.2 = 0 ∧
      (M (0, 0, 1)).2.1 = 0 ∧ 0 < (M (0, 0, 1)).2.2 := by
  unfold FlagAdapted
  rw [Prod.ext_iff]
  simp only [Prod.fst_zero, Prod.snd_zero, and_assoc]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.flag_sum_pos, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Calculus.lean:90-99, lib 73afa41051ce.
private theorem flag_sum_pos {ι : Type*} (s : Finset ι) (w a : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (ha : ∀ i ∈ s, 0 < w i → 0 < a i) (hpos : ∃ i ∈ s, 0 < w i) :
    0 < ∑ i ∈ s, w i * a i := by
  apply Finset.sum_pos'
  · intro i hi
    rcases eq_or_lt_of_le (hw i hi) with h | h
    · rw [← h, zero_mul]
    · exact (mul_pos h (ha i hi h)).le
  · obtain ⟨i, hi, h⟩ := hpos
    exact ⟨i, hi, mul_pos h (ha i hi h)⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.flag_sum_zero, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Calculus.lean:101-108, lib 73afa41051ce.
private theorem flag_sum_zero {ι : Type*} (s : Finset ι) (w a : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (ha : ∀ i ∈ s, 0 < w i → a i = 0) :
    ∑ i ∈ s, w i * a i = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  rcases eq_or_lt_of_le (hw i hi) with h | h
  · rw [← h, zero_mul]
  · rw [ha i hi h, mul_zero]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.flag_sum_fst, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Calculus.lean:110-114, lib 73afa41051ce.
private theorem flag_sum_fst {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (M : ι → (ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ)) (v : ℝ × ℝ × ℝ) :
    ((∑ i ∈ s, w i • M i) v).1 = ∑ i ∈ s, w i * (M i v).1 := by
  rw [sum_apply, Prod.fst_sum]
  rfl

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.flag_sum_snd_fst, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Calculus.lean:116-120, lib 73afa41051ce.
private theorem flag_sum_snd_fst {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (M : ι → (ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ)) (v : ℝ × ℝ × ℝ) :
    ((∑ i ∈ s, w i • M i) v).2.1 = ∑ i ∈ s, w i * (M i v).2.1 := by
  rw [sum_apply, Prod.snd_sum, Prod.fst_sum]
  rfl

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.flag_sum_snd_snd, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Calculus.lean:122-126, lib 73afa41051ce.
private theorem flag_sum_snd_snd {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (M : ι → (ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ)) (v : ℝ × ℝ × ℝ) :
    ((∑ i ∈ s, w i • M i) v).2.2 = ∑ i ∈ s, w i * (M i v).2.2 := by
  rw [sum_apply, Prod.snd_sum, Prod.snd_sum]
  rfl

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.flagAdapted_sum, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Calculus.lean:128-142, lib 73afa41051ce.
theorem flagAdapted_sum {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (M : ι → (ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ)) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hM : ∀ i ∈ s, 0 < w i → FlagAdapted (M i)) (hpos : ∃ i ∈ s, 0 < w i) :
    FlagAdapted (∑ i ∈ s, w i • M i) := by
  have hM' : ∀ i ∈ s, 0 < w i → _ := fun i hi hwi =>
    (flagAdapted_iff_coords (M i)).1 (hM i hi hwi)
  rw [flagAdapted_iff_coords, flag_sum_fst, flag_sum_snd_fst, flag_sum_snd_snd, flag_sum_snd_fst,
    flag_sum_snd_snd, flag_sum_snd_fst, flag_sum_snd_snd]
  exact ⟨flag_sum_pos s w _ hw (fun i hi hwi => (hM' i hi hwi).1) hpos,
    flag_sum_zero s w _ hw (fun i hi hwi => (hM' i hi hwi).2.1),
    flag_sum_zero s w _ hw (fun i hi hwi => (hM' i hi hwi).2.2.1),
    flag_sum_pos s w _ hw (fun i hi hwi => (hM' i hi hwi).2.2.2.1) hpos,
    flag_sum_zero s w _ hw (fun i hi hwi => (hM' i hi hwi).2.2.2.2.1),
    flag_sum_zero s w _ hw (fun i hi hwi => (hM' i hi hwi).2.2.2.2.2.1),
    flag_sum_pos s w _ hw (fun i hi hwi => (hM' i hi hwi).2.2.2.2.2.2) hpos⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.FlagAdapted.scale_fst, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Calculus.lean:144-150, lib 73afa41051ce.
/-- Rescaling the first coordinate by a positive factor keeps a map adapted. -/
theorem FlagAdapted.scale_fst {M : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ} (h : FlagAdapted M) {g : ℝ}
    (hg : 0 < g) :
    FlagAdapted ((g • (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp M).prod
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp M)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨mul_pos hg h1, h2, h3, h4, h5, h6⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.HasDerivAt.nonneg_of_eventually_pos, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Calculus.lean:152-158, lib 73afa41051ce.
/-- A one-sided sign condition bounds a derivative. -/
theorem HasDerivAt.nonneg_of_eventually_pos {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' 0)
    (h0 : f 0 = 0) (hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < f t) : 0 ≤ f' := by
  apply ge_of_tendsto hf.tendsto_slope_zero_right
  filter_upwards [hpos, self_mem_nhdsWithin] with t ht ht0
  rw [zero_add, h0, sub_zero, smul_eq_mul]
  exact (mul_pos (inv_pos.mpr ht0) ht).le

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.flag_curve_hasDerivAt, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Calculus.lean:160-171, lib 73afa41051ce.
/-- Derivatives of the coordinates of `T` along a line through `x₀`. -/
private theorem flag_curve_hasDerivAt {T : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {M : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ} {x₀ : ℝ × ℝ × ℝ} (hT : HasFDerivAt T M x₀)
    (e : ℝ × ℝ × ℝ) (φ : ℝ × ℝ × ℝ →L[ℝ] ℝ) :
    HasDerivAt (fun u : ℝ => φ (T (x₀ + u • e))) (φ (M e)) 0 := by
  have hγ : HasDerivAt (fun u : ℝ => x₀ + u • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x₀
  have hT' : HasFDerivAt T M (x₀ + (0 : ℝ) • e) := by simpa using hT
  have h1 : HasFDerivAt (fun x => φ (T x)) (φ.comp M) (x₀ + (0 : ℝ) • e) :=
    φ.hasFDerivAt.comp _ hT'
  have h2 := h1.comp_hasDerivAt (0 : ℝ) hγ
  exact h2

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.flag_curve_tendsto, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Calculus.lean:173-176, lib 73afa41051ce.
private theorem flag_curve_tendsto (x₀ e : ℝ × ℝ × ℝ) :
    Tendsto (fun u : ℝ => x₀ + u • e) (𝓝 0) (𝓝 x₀) := by
  have : Continuous (fun u : ℝ => x₀ + u • e) := by fun_prop
  simpa using this.tendsto 0

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.flag_deriv_eq_zero_of_eventually, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Calculus.lean:178-182, lib 73afa41051ce.
private theorem flag_deriv_eq_zero_of_eventually {g : ℝ → ℝ} {g' : ℝ} (hg : HasDerivAt g g' 0)
    (hz : ∀ᶠ u in 𝓝 (0 : ℝ), g u = 0) : g' = 0 := by
  have h2 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) g' 0 :=
    hg.congr_of_eventuallyEq (hz.mono fun u hu => hu.symm)
  exact h2.unique (hasDerivAt_const 0 0)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.flag_curve_coords, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Calculus.lean:184-194, lib 73afa41051ce.
private theorem flag_curve_coords {T : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {M : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ} {x₀ : ℝ × ℝ × ℝ} (hT : HasFDerivAt T M x₀)
    (e : ℝ × ℝ × ℝ) :
    HasDerivAt (fun u : ℝ => (T (x₀ + u • e)).1) (M e).1 0 ∧
    HasDerivAt (fun u : ℝ => (T (x₀ + u • e)).2.1) (M e).2.1 0 ∧
    HasDerivAt (fun u : ℝ => (T (x₀ + u • e)).2.2) (M e).2.2 0 :=
  ⟨flag_curve_hasDerivAt hT e (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)),
    flag_curve_hasDerivAt hT e
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))),
    flag_curve_hasDerivAt hT e
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.flagAdapted_of_preserves, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Calculus.lean:196-293, lib 73afa41051ce.
/-- **Adapted derivatives.** A map of `ℝ³` that, near a point of the `a`-axis, preserves the
planes `c = 0` and `b = 0`, the half-spaces `b > 0` and `c > 0`, and the direction of the
`a`-axis, and has injective derivative, has an adapted derivative there. -/
theorem flagAdapted_of_preserves {T : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {M : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ}
    {x₀ : ℝ × ℝ × ℝ} (hT : HasFDerivAt T M x₀) (hM : Function.Injective M) (hx₀ : x₀.2 = 0)
    (hα : ∀ᶠ x in 𝓝 x₀, x.2.2 = 0 → (T x).2.2 = 0)
    (hβ : ∀ᶠ x in 𝓝 x₀, x.2.1 = 0 → (T x).2.1 = 0)
    (hb : ∀ᶠ x in 𝓝 x₀, 0 < x.2.1 → 0 < (T x).2.1)
    (hc : ∀ᶠ x in 𝓝 x₀, 0 < x.2.2 → 0 < (T x).2.2)
    (ha : ∀ᶠ u in 𝓝[>] (0 : ℝ), (T x₀).1 < (T (x₀ + (u, 0, 0))).1) :
    FlagAdapted M := by
  have hx1 : x₀.2.1 = 0 := by rw [hx₀]; rfl
  have hx2 : x₀.2.2 = 0 := by rw [hx₀]; rfl
  obtain ⟨d11, d12, d13⟩ := flag_curve_coords hT (1, 0, 0)
  obtain ⟨-, d22, d23⟩ := flag_curve_coords hT (0, 1, 0)
  obtain ⟨-, d32, d33⟩ := flag_curve_coords hT (0, 0, 1)
  have t1 := flag_curve_tendsto x₀ (1, 0, 0)
  have t2 := flag_curve_tendsto x₀ (0, 1, 0)
  have t3 := flag_curve_tendsto x₀ (0, 0, 1)
  have m12 : (M (1, 0, 0)).2.1 = 0 := by
    apply flag_deriv_eq_zero_of_eventually d12
    filter_upwards [t1.eventually hβ] with u hu
    apply hu
    simp [hx1]
  have m13 : (M (1, 0, 0)).2.2 = 0 := by
    apply flag_deriv_eq_zero_of_eventually d13
    filter_upwards [t1.eventually hα] with u hu
    apply hu
    simp [hx2]
  have m11 : 0 ≤ (M (1, 0, 0)).1 := by
    apply HasDerivAt.nonneg_of_eventually_pos (d11.sub_const (T x₀).1)
    · simp
    · filter_upwards [ha] with u hu
      have e1 : x₀ + u • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = x₀ + (u, 0, 0) := by simp
      rw [e1]
      linarith
  have m23 : (M (0, 1, 0)).2.2 = 0 := by
    apply flag_deriv_eq_zero_of_eventually d23
    filter_upwards [t2.eventually hα] with u hu
    apply hu
    simp [hx2]
  have m22 : 0 ≤ (M (0, 1, 0)).2.1 := by
    apply HasDerivAt.nonneg_of_eventually_pos d22
    · simp only [zero_smul, add_zero]
      exact hβ.self_of_nhds hx1
    · filter_upwards [(t2.mono_left nhdsWithin_le_nhds).eventually hb, self_mem_nhdsWithin]
        with u hu hu0
      apply hu
      simpa [hx1] using hu0
  have m32 : (M (0, 0, 1)).2.1 = 0 := by
    apply flag_deriv_eq_zero_of_eventually d32
    filter_upwards [t3.eventually hβ] with u hu
    apply hu
    simp [hx1]
  have m33 : 0 ≤ (M (0, 0, 1)).2.2 := by
    apply HasDerivAt.nonneg_of_eventually_pos d33
    · simp only [zero_smul, add_zero]
      exact hα.self_of_nhds hx2
    · filter_upwards [(t3.mono_left nhdsWithin_le_nhds).eventually hc, self_mem_nhdsWithin]
        with u hu hu0
      apply hu
      simpa [hx2] using hu0
  have p1 : 0 < (M (1, 0, 0)).1 := by
    refine lt_of_le_of_ne m11 (fun h0 => ?_)
    have key : M (1, 0, 0) = M 0 := by
      rw [map_zero]
      exact Prod.ext h0.symm (Prod.ext m12 m13)
    have := congrArg Prod.fst (hM key)
    simp at this
  have p2 : 0 < (M (0, 1, 0)).2.1 := by
    refine lt_of_le_of_ne m22 (fun h0 => ?_)
    have key : M (((M (0, 1, 0)).1 / (M (1, 0, 0)).1) • ((1 : ℝ), (0 : ℝ), (0 : ℝ))) =
        M (0, 1, 0) := by
      rw [map_smul]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp only [Prod.smul_fst, smul_eq_mul]
        exact div_mul_cancel₀ _ p1.ne'
      · simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul, m12, mul_zero]
        exact h0
      · simp only [Prod.smul_snd, smul_eq_mul, m13, mul_zero]
        exact m23.symm
    have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) (hM key)
    simp at this
  have p3 : 0 < (M (0, 0, 1)).2.2 := by
    refine lt_of_le_of_ne m33 (fun h0 => ?_)
    have key : M (((M (0, 0, 1)).1 / (M (1, 0, 0)).1) • ((1 : ℝ), (0 : ℝ), (0 : ℝ))) =
        M (0, 0, 1) := by
      rw [map_smul]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp only [Prod.smul_fst, smul_eq_mul]
        exact div_mul_cancel₀ _ p1.ne'
      · simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul, m12, mul_zero]
        exact m32.symm
      · simp only [Prod.smul_snd, smul_eq_mul, m13, mul_zero]
        exact h0
    have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (hM key)
    simp at this
  exact ⟨p1, Prod.ext m12 m13, p2, m23, m32, p3⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.wavg_term_hasFDerivAt, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Calculus.lean:295-310, lib 73afa41051ce.
/-- The terms `wᵢ • (fᵢ - P)` of a weighted average centered at `P`. -/
private theorem wavg_term_hasFDerivAt {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {w : X → ℝ} {f : X → F} {x : X} {P : F}
    {Dw : X →L[ℝ] ℝ} {Df : X →L[ℝ] F}
    (hw : HasFDerivAt w Dw x) (hf : HasFDerivAt f Df x)
    (hnonneg : ∀ y, 0 ≤ w y) (hP : w x ≠ 0 → f x = P) :
    HasFDerivAt (fun y => w y • (f y - P)) (w x • Df) x := by
  have h := hw.fun_smul (hf.sub_const P)
  by_cases hwx : w x = 0
  · have hmin : IsLocalMin w x := Filter.Eventually.of_forall fun y => by
      rw [hwx]; exact hnonneg y
    have hD : Dw = 0 := hmin.hasFDerivAt_eq_zero hw
    rw [hD, ContinuousLinearMap.zero_smulRight, add_zero] at h
    exact h
  · rw [hP hwx, sub_self, ContinuousLinearMap.smulRight_zero, add_zero] at h
    exact h

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.hasFDerivAt_weighted_average, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Calculus.lean:312-339, lib 73afa41051ce.
/-- **Derivative of a weighted average** of maps that agree at `x` wherever their weight does
not vanish there: the weights' derivatives drop out. -/
theorem hasFDerivAt_weighted_average {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} (s : Finset ι)
    {w : ι → X → ℝ} {f : ι → X → F} {x : X} {P : F}
    {Dw : ι → X →L[ℝ] ℝ} {Df : ι → X →L[ℝ] F}
    (hw : ∀ i ∈ s, HasFDerivAt (w i) (Dw i) x) (hf : ∀ i ∈ s, HasFDerivAt (f i) (Df i) x)
    (hnonneg : ∀ i ∈ s, ∀ y, 0 ≤ w i y) (hP : ∀ i ∈ s, w i x ≠ 0 → f i x = P)
    (hW : (∑ i ∈ s, w i x) ≠ 0) :
    HasFDerivAt (fun y => (∑ i ∈ s, w i y)⁻¹ • ∑ i ∈ s, w i y • f i y)
      ((∑ i ∈ s, w i x)⁻¹ • ∑ i ∈ s, w i x • Df i) x := by
  have hG : HasFDerivAt (fun y => ∑ i ∈ s, w i y • (f i y - P)) (∑ i ∈ s, w i x • Df i) x :=
    HasFDerivAt.fun_sum fun i hi =>
      wavg_term_hasFDerivAt (hw i hi) (hf i hi) (hnonneg i hi) (hP i hi)
  have hG0 : ∑ i ∈ s, w i x • (f i x - P) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    by_cases hwi : w i x = 0
    · rw [hwi, zero_smul]
    · rw [hP i hi hwi, sub_self, smul_zero]
  have hWd : HasFDerivAt (fun y => ∑ i ∈ s, w i y) (∑ i ∈ s, Dw i) x := HasFDerivAt.fun_sum hw
  have hWinv : DifferentiableAt ℝ (fun y => (∑ i ∈ s, w i y)⁻¹) x :=
    hWd.differentiableAt.fun_inv hW
  have hmain := hWinv.hasFDerivAt.fun_smul hG
  rw [hG0, ContinuousLinearMap.smulRight_zero, add_zero] at hmain
  refine (hmain.add_const P).congr_of_eventuallyEq ?_
  filter_upwards [hWd.continuousAt.eventually_ne hW] with y hy
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, smul_smul, inv_mul_cancel₀ hy,
    one_smul, sub_add_cancel]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.smoothExt_cutoff, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Calculus.lean:341-376, lib 73afa41051ce.
/-- A smooth cutoff with values in `[0, 1]`, equal to `1` on `[x₁, x₂]` and vanishing outside
a compact subinterval `[a, b]` of `(u, v)`. -/
private theorem smoothExt_cutoff {u v x₁ x₂ : ℝ} (hux : u < x₁) (hxv : x₂ < v) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ t, 0 ≤ χ t) ∧ (∀ t, χ t ≤ 1) ∧
      (∀ t ∈ Icc x₁ x₂, χ t = 1) ∧
      ∃ a b, u < a ∧ b < v ∧ ∀ t, t ≤ a ∨ b ≤ t → χ t = 0 := by
  have ha : (u + x₁) / 2 < x₁ := by linarith
  have hb : x₂ < (x₂ + v) / 2 := by linarith
  refine ⟨fun t => Real.smoothTransition ((t - (u + x₁) / 2) / (x₁ - (u + x₁) / 2)) *
      Real.smoothTransition (((x₂ + v) / 2 - t) / ((x₂ + v) / 2 - x₂)), ?_, ?_, ?_, ?_,
      (u + x₁) / 2, (x₂ + v) / 2, by linarith, by linarith, ?_⟩
  · have h1 : ContDiff ℝ ∞ (fun t : ℝ => (t - (u + x₁) / 2) / (x₁ - (u + x₁) / 2)) := by
      fun_prop
    have h2 : ContDiff ℝ ∞ (fun t : ℝ => ((x₂ + v) / 2 - t) / ((x₂ + v) / 2 - x₂)) := by
      fun_prop
    exact (Real.smoothTransition.contDiff.comp h1).mul (Real.smoothTransition.contDiff.comp h2)
  · intro t
    exact mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  · intro t
    exact (mul_le_of_le_one_left (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)
  · intro t ht
    dsimp only
    rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, mul_one]
    · rw [le_div_iff₀ (by linarith)]
      linarith [ht.2]
    · rw [le_div_iff₀ (by linarith)]
      linarith [ht.1]
  · intro t ht
    dsimp only
    rcases ht with ht | ht
    · rw [Real.smoothTransition.zero_of_nonpos, zero_mul]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    · rw [Real.smoothTransition.zero_of_nonpos (x := ((x₂ + v) / 2 - t) / ((x₂ + v) / 2 - x₂)),
        mul_zero]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.exists_smooth_strictMono_extension, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Calculus.lean:378-440, lib 73afa41051ce.
/-- **Smooth increasing extension.** A smooth function with positive derivative on an open
interval agrees on any compact subinterval with a smooth function on `ℝ` of positive
derivative. -/
theorem exists_smooth_strictMono_extension {h : ℝ → ℝ} {u v x₁ x₂ : ℝ} (hux : u < x₁)
    (hxv : x₂ < v) (hh : ContDiffOn ℝ ∞ h (Ioo u v)) (hpos : ∀ x ∈ Ioo u v, 0 < deriv h x) :
    ∃ G : ℝ → ℝ, ContDiff ℝ ∞ G ∧ (∀ x, 0 < deriv G x) ∧ ∀ x ∈ Icc x₁ x₂, G x = h x := by
  obtain ⟨χ, hχ, hχ0, hχ1, hχI, a, b, hua, hbv, hχab⟩ := smoothExt_cutoff hux hxv
  have hd : ContDiffOn ℝ ∞ (deriv h) (Ioo u v) :=
    ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).mp hh).2
  -- `χ` vanishes outside `(u, v)`
  have hχout : ∀ t, t ∉ Ioo u v → χ t = 0 := by
    intro t ht
    rcases not_and_or.mp ht with ht | ht
    · exact hχab t (Or.inl (by linarith [not_lt.mp ht]))
    · exact hχab t (Or.inr (by linarith [not_lt.mp ht]))
  have hg : ContDiff ℝ ∞ (fun t => χ t * deriv h t) := by
    rw [contDiff_iff_contDiffAt]
    intro t
    by_cases ht : t ∈ Ioo u v
    · exact hχ.contDiffAt.mul (hd.contDiffAt (isOpen_Ioo.mem_nhds ht))
    · have hev : (fun s => χ s * deriv h s) =ᶠ[𝓝 t] fun _ => 0 := by
        rcases not_and_or.mp ht with ht | ht
        · filter_upwards [Iio_mem_nhds (show t < a by linarith [not_lt.mp ht])] with s hs
          rw [hχab s (Or.inl (le_of_lt hs)), zero_mul]
        · filter_upwards [Ioi_mem_nhds (show b < t by linarith [not_lt.mp ht])] with s hs
          rw [hχab s (Or.inr (le_of_lt hs)), zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  -- the integrand
  have hk : ContDiff ℝ ∞ (fun t => χ t * deriv h t + (1 - χ t)) := hg.add (contDiff_const.sub hχ)
  have hkpos : ∀ t, 0 < χ t * deriv h t + (1 - χ t) := by
    intro t
    by_cases ht : t ∈ Ioo u v
    · rcases eq_or_lt_of_le (hχ0 t) with h0 | h0
      · rw [← h0]
        norm_num
      · have := mul_pos h0 (hpos t ht)
        linarith [hχ1 t]
    · rw [hχout t ht]
      norm_num
  have hGd : ∀ x, HasDerivAt (fun x => h x₁ + ∫ t in x₁..x, (χ t * deriv h t + (1 - χ t)))
      (χ x * deriv h x + (1 - χ x)) x := fun x =>
    ((hk.continuous.integral_hasStrictDerivAt x₁ x).hasDerivAt).const_add (h x₁)
  have hderiv : deriv (fun x => h x₁ + ∫ t in x₁..x, (χ t * deriv h t + (1 - χ t))) =
      fun t => χ t * deriv h t + (1 - χ t) := funext fun x => (hGd x).deriv
  refine ⟨fun x => h x₁ + ∫ t in x₁..x, (χ t * deriv h t + (1 - χ t)), ?_, ?_, ?_⟩
  · rw [contDiff_infty_iff_deriv, hderiv]
    exact ⟨fun x => (hGd x).differentiableAt, hk⟩
  · intro x
    rw [hderiv]
    exact hkpos x
  · intro x hx
    have hI : ∫ t in x₁..x, (χ t * deriv h t + (1 - χ t)) = h x - h x₁ := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · intro t ht
        rw [uIcc_of_le hx.1] at ht
        have htI : t ∈ Ioo u v := ⟨by linarith [ht.1], by linarith [ht.2, hx.2]⟩
        have hχt : χ t = 1 := hχI t ⟨ht.1, ht.2.trans hx.2⟩
        rw [hχt, one_mul, sub_self, add_zero]
        exact ((hh.contDiffAt (isOpen_Ioo.mem_nhds htI)).differentiableAt
          (by simp)).hasDerivAt
      · exact hk.continuous.intervalIntegrable _ _
    simp only [hI]
    ring

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.strictMonoOn_uIcc_trans, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Calculus.lean:442-461, lib 73afa41051ce.
/-- Strict monotonicity on `[[x, y]]` and on `[[y, z]]` gives strict monotonicity on
`[[x, z]]`. -/
private theorem strictMonoOn_uIcc_trans {α β : Type*} [LinearOrder α] [Preorder β]
    {f : α → β} {x y z : α} (h1 : StrictMonoOn f (uIcc x y)) (h2 : StrictMonoOn f (uIcc y z)) :
    StrictMonoOn f (uIcc x z) := by
  rcases le_total x y with hxy | hxy <;> rcases le_total y z with hyz | hyz
  · rw [uIcc_of_le hxy] at h1
    rw [uIcc_of_le hyz] at h2
    rw [uIcc_of_le (hxy.trans hyz), ← Icc_union_Icc_eq_Icc hxy hyz]
    exact h1.union h2 (isGreatest_Icc hxy) (isLeast_Icc hyz)
  · rcases le_total x z with hxz | hxz
    · exact h1.mono (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc.mpr (Or.inl ⟨hxz, hyz⟩)))
    · exact h2.mono (uIcc_subset_uIcc (mem_uIcc.mpr (Or.inr ⟨hxz, hxy⟩)) right_mem_uIcc)
  · rcases le_total x z with hxz | hxz
    · exact h2.mono (uIcc_subset_uIcc (mem_uIcc.mpr (Or.inl ⟨hxy, hxz⟩)) right_mem_uIcc)
    · exact h1.mono (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc.mpr (Or.inr ⟨hyz, hxz⟩)))
  · rw [uIcc_of_ge hxy] at h1
    rw [uIcc_of_ge hyz] at h2
    rw [uIcc_of_ge (hyz.trans hxy), ← Icc_union_Icc_eq_Icc hyz hxy]
    exact h2.union h1 (isGreatest_Icc hyz) (isLeast_Icc hxy)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.strictMono_of_locally_strictMonoOn_aux, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Calculus.lean:463-477, lib 73afa41051ce.
/-- On a preconnected linearly ordered space, a locally strictly increasing function is strictly
increasing. -/
private theorem strictMono_of_locally_strictMonoOn_aux {α β : Type*} [LinearOrder α]
    [TopologicalSpace α] [OrderTopology α] [PreconnectedSpace α] [Preorder β] {f : α → β}
    (h : ∀ x, ∃ N ∈ 𝓝 x, StrictMonoOn f N) : StrictMono f := by
  have key : ∀ x y, StrictMonoOn f (uIcc x y) := by
    refine PreconnectedSpace.induction₂' (fun x y => StrictMonoOn f (uIcc x y)) (fun x => ?_)
      ⟨fun x y z => strictMonoOn_uIcc_trans⟩
    obtain ⟨N, hN, hfN⟩ := h x
    have ht : Tendsto (fun y => uIcc x y) (𝓝 x) (𝓝 x).smallSets :=
      tendsto_const_nhds.uIcc tendsto_id
    filter_upwards [ht.eventually (eventually_smallSets_subset.mpr hN)] with y hy
    exact ⟨hfN.mono hy, uIcc_comm y x ▸ hfN.mono hy⟩
  intro a b hab
  exact key a b left_mem_uIcc right_mem_uIcc hab

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.strictMono_of_locally_strictMonoOn, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Calculus.lean:479-483, lib 73afa41051ce.
/-- A function on `[0, 1]` that is strictly increasing near every point is strictly
increasing. -/
theorem strictMono_of_locally_strictMonoOn {f : unitInterval → ℝ}
    (h : ∀ x, ∃ N ∈ 𝓝 x, StrictMonoOn f N) : StrictMono f := by
  exact strictMono_of_locally_strictMonoOn_aux h

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end
end

end
