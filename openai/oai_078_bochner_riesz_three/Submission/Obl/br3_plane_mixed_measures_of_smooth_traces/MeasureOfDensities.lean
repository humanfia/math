import Mathlib

open MeasureTheory Filter Topology Set
open scoped Manifold ContDiff CompactlySupported

namespace Submission.Obl.br3_plane_mixed_measures_of_smooth_traces

theorem exists_cutoff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K W : Set E} (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ χ : E → ℝ, ContDiff ℝ 1 χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ W ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ ∀ x ∈ K, χ x = 1 := by
  obtain ⟨δ, hδ, hδW⟩ := hK.exists_cthickening_subset_open hW hKW
  have hsub : K ⊆ interior (Metric.cthickening (δ / 2) K) := by
    intro x hx
    apply interior_mono (Metric.thickening_subset_cthickening _ _)
    rw [(Metric.isOpen_thickening).interior_eq]
    exact Metric.self_subset_thickening (by linarith) K hx
  obtain ⟨f, hf1, hf0, hf01⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (𝓘(ℝ, E)) (n := 1) hK.isClosed hsub
  have hcomp : IsCompact (Metric.cthickening (δ / 2) K) := hK.cthickening
  have hts : tsupport f ⊆ Metric.cthickening (δ / 2) K := by
    apply closure_minimal _ Metric.isClosed_cthickening
    intro x hx
    by_contra h
    exact hx (hf0 x h)
  refine ⟨f, ?_, ?_, ?_, fun x => hf01 x, fun x hx => (hf1.self_of_nhdsSet x hx)⟩
  · exact contMDiff_iff_contDiff.mp f.contMDiff
  · exact HasCompactSupport.intro hcomp (fun x hx => hf0 x hx)
  · exact hts.trans ((Metric.cthickening_mono (by linarith) K).trans hδW)

/-- Continuous densities `ρ l` which are eventually nonnegative on every compact part of an open
set `W`, and whose integrals against every `C¹` test function supported in `W` converge, converge
against these tests to a measure that is finite on the compact parts of `W`. The measure comes from
the Riesz–Markov–Kakutani theorem on `W`, applied to an ultrafilter limit of the densities. -/
theorem exists_measure_of_densities {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ0 : Measure E) [IsFiniteMeasureOnCompacts μ0]
    {W : Set E} (hW : IsOpen W)
    (ρ : ℕ → E → ℝ) (hρc : ∀ l, Continuous (ρ l))
    (hρpos : ∀ Q : Set E, IsCompact Q → Q ⊆ W → ∀ᶠ l in atTop, ∀ q ∈ Q, 0 ≤ ρ l q)
    (hconv : ∀ φ : E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ W →
       ∃ L, Tendsto (fun l => ∫ q, φ q * ρ l q ∂μ0) atTop (𝓝 L)) :
    ∃ μ : Measure E, (∀ Q, IsCompact Q → Q ⊆ W → μ Q < ⊤) ∧
      ∀ φ : E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ W →
        Tendsto (fun l => ∫ q, φ q * ρ l q ∂μ0) atTop (𝓝 (∫ q, φ q ∂μ)) := by
  classical
  have : LocallyCompactSpace W := hW.locallyCompactSpace
  set μW : Measure W := μ0.comap Subtype.val with hμW
  have hemb : MeasurableEmbedding (Subtype.val : W → E) :=
    MeasurableEmbedding.subtype_coe hW.measurableSet
  have : IsFiniteMeasureOnCompacts μW := ⟨fun K hK => by
    rw [hemb.comap_apply]
    exact (hK.image continuous_subtype_val).measure_lt_top⟩
  -- the functionals at level `l`
  set a : ℕ → C_c(W, ℝ) → ℝ := fun l f => ∫ x, f x * ρ l x ∂μW with ha
  have hint : ∀ l (f : C_c(W, ℝ)), Integrable (fun x : W => f x * ρ l x) μW := by
    intro l f
    apply Continuous.integrable_of_hasCompactSupport
    · exact f.continuous.mul ((hρc l).comp continuous_subtype_val)
    · exact f.hasCompactSupport.mul_right
  have hext : ∀ (φ : E → ℝ), (∀ x ∉ W, φ x = 0) → ∫ x : W, φ x ∂μW = ∫ x, φ x ∂μ0 := by
    intro φ hφ
    rw [integral_subtype_comap hW.measurableSet]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero hφ
  have hKf : ∀ f : C_c(W, ℝ), IsCompact (Subtype.val '' tsupport f) ∧
      Subtype.val '' tsupport f ⊆ W := fun f =>
    ⟨f.hasCompactSupport.isCompact.image continuous_subtype_val,
      by rintro _ ⟨x, -, rfl⟩; exact x.2⟩
  -- eventual bounds
  have hbound : ∀ f : C_c(W, ℝ), ∃ B : ℝ, ∀ᶠ l in atTop, a l f ∈ Icc (-B) B := by
    intro f
    obtain ⟨hK, hKW⟩ := hKf f
    obtain ⟨χ, hχc, hχs, hχW, hχ01, hχ1⟩ := exists_cutoff hK hW hKW
    obtain ⟨L, hL⟩ := hconv χ hχc hχs hχW
    obtain ⟨M, hM⟩ := f.continuous.bounded_above_of_compact_support f.hasCompactSupport
    set M' := max M 0
    refine ⟨M' * (|L| + 1), ?_⟩
    have h2 : ∀ᶠ l in atTop, ∫ q, χ q * ρ l q ∂μ0 ≤ |L| + 1 :=
      (hL.eventually (Iio_mem_nhds (show L < |L| + 1 by
        linarith [le_abs_self L]))).mono fun l hl => le_of_lt hl
    filter_upwards [hρpos _ hχs.isCompact hχW, h2] with l hl1 hl2
    have hpt : ∀ x : W, |f x * ρ l x| ≤ M' * (χ x * ρ l x) := by
      intro x
      have hfx : |f x| ≤ M' := (Real.norm_eq_abs _ ▸ hM x).trans (le_max_left _ _)
      by_cases hx : x ∈ tsupport f
      · have hχx : χ x = 1 := hχ1 x ⟨x, hx, rfl⟩
        have hxs : (x : E) ∈ tsupport χ :=
          subset_tsupport _ (by rw [Function.mem_support, hχx]; exact one_ne_zero)
        have hρx := hl1 x hxs
        rw [abs_mul, abs_of_nonneg hρx, hχx, one_mul]
        exact mul_le_mul_of_nonneg_right hfx hρx
      · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, abs_zero]
        apply mul_nonneg (le_max_right _ _)
        by_cases hxs : (x : E) ∈ tsupport χ
        · exact mul_nonneg (hχ01 x).1 (hl1 x hxs)
        · rw [image_eq_zero_of_notMem_tsupport hxs, zero_mul]
    have hχint : Integrable (fun x : W => χ x * ρ l x) μW := by
      apply Continuous.integrable_of_hasCompactSupport
      · exact (hχc.continuous.comp continuous_subtype_val).mul
          ((hρc l).comp continuous_subtype_val)
      · apply HasCompactSupport.intro (K := Subtype.val ⁻¹' tsupport χ)
        · rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.mpr hχW]
          exact hχs.isCompact
        · intro x hx
          rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
    have habs : |a l f| ≤ M' * ∫ q, χ q * ρ l q ∂μ0 := by
      calc |a l f| ≤ ∫ x, |f x * ρ l x| ∂μW := abs_integral_le_integral_abs
        _ ≤ ∫ x, M' * (χ x * ρ l x) ∂μW :=
          integral_mono (hint l f).abs (hχint.const_mul M') hpt
        _ = M' * ∫ x, χ x * ρ l x ∂μW := integral_const_mul _ _
        _ = M' * ∫ q, χ q * ρ l q ∂μ0 := by
          rw [hext (fun q => χ q * ρ l q) (fun x hx => by
            rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hχW h)), zero_mul])]
    have := habs.trans (mul_le_mul_of_nonneg_left hl2 (le_max_right _ _))
    exact abs_le.mp this
  -- the ultrafilter limit
  set U : Ultrafilter ℕ := Filter.hyperfilter ℕ with hUdef
  have hU : (U : Filter ℕ) ≤ atTop := by
    have := Filter.hyperfilter_le_cofinite (α := ℕ)
    rwa [Nat.cofinite_eq_atTop] at this
  have hlim : ∀ f : C_c(W, ℝ), ∃ x, Tendsto (fun l => a l f) U (𝓝 x) := by
    intro f
    obtain ⟨B, hB⟩ := hbound f
    obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := -B) (b := B)).ultrafilter_le_nhds
      (U.map (fun l => a l f)) (by
        rw [Ultrafilter.coe_map, le_principal_iff]
        exact hU hB)
    exact ⟨x, by rwa [Ultrafilter.coe_map] at hx⟩
  set Λ0 : C_c(W, ℝ) → ℝ := fun f => limUnder (U : Filter ℕ) (fun l => a l f) with hΛ0def
  have hΛ0 : ∀ f, Tendsto (fun l => a l f) U (𝓝 (Λ0 f)) := fun f => tendsto_nhds_limUnder (hlim f)
  have hadd : ∀ l (f g : C_c(W, ℝ)), a l (f + g) = a l f + a l g := by
    intro l f g
    simp only [ha, CompactlySupportedContinuousMap.coe_add, Pi.add_apply, add_mul]
    exact integral_add (hint l f) (hint l g)
  have hsmul : ∀ l (r : ℝ) (f : C_c(W, ℝ)), a l (r • f) = r * a l f := by
    intro l r f
    simp only [ha, CompactlySupportedContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
    exact integral_const_mul r _
  let Λlin : C_c(W, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := Λ0
      map_add' := fun f g => tendsto_nhds_unique (hΛ0 (f + g))
        (by simp_rw [hadd]; exact (hΛ0 f).add (hΛ0 g))
      map_smul' := fun r f => tendsto_nhds_unique (hΛ0 (r • f))
        (by simp_rw [hsmul]; exact (hΛ0 f).const_mul r) }
  have hpos : ∀ f : C_c(W, ℝ), 0 ≤ f → 0 ≤ Λlin f := by
    intro f hf
    rw [CompactlySupportedContinuousMap.le_def] at hf
    apply ge_of_tendsto (hΛ0 f)
    apply hU
    obtain ⟨hK, hKW⟩ := hKf f
    filter_upwards [hρpos _ hK hKW] with l hl
    apply integral_nonneg
    intro x
    by_cases hx : x ∈ tsupport f
    · exact mul_nonneg (hf x) (hl x ⟨x, hx, rfl⟩)
    · show (0 : ℝ) ≤ f x * ρ l x
      rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  let Λ : C_c(W, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ Λlin hpos
  set μW' := RealRMK.rieszMeasure Λ with hμW'
  refine ⟨μW'.map Subtype.val, ?_, ?_⟩
  · intro Q hQ hQW
    rw [Measure.map_apply continuous_subtype_val.measurable hQ.isClosed.measurableSet]
    apply IsCompact.measure_lt_top
    rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.mpr hQW]
    exact hQ
  · intro φ hφc hφs hφW
    obtain ⟨L, hL⟩ := hconv φ hφc hφs hφW
    have hcs : HasCompactSupport (fun x : W => φ x) := by
      apply HasCompactSupport.intro (K := Subtype.val ⁻¹' tsupport φ)
      · rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.mpr hφW]
        exact hφs.isCompact
      · intro x hx
        exact image_eq_zero_of_notMem_tsupport hx
    let fφ : C_c(W, ℝ) := ⟨⟨fun x => φ x, hφc.continuous.comp continuous_subtype_val⟩, hcs⟩
    have h1 : ∫ q, φ q ∂(μW'.map Subtype.val) = Λ fφ := by
      rw [hemb.integral_map]
      exact RealRMK.integral_rieszMeasure Λ fφ
    have h2 : ∀ l, a l fφ = ∫ q, φ q * ρ l q ∂μ0 := by
      intro l
      exact hext (fun q => φ q * ρ l q) (fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hφW h)), zero_mul])
    have h3 : Tendsto (fun l => a l fφ) U (𝓝 L) := by
      simp_rw [h2]; exact hL.mono_left hU
    have h4 : L = Λ fφ := tendsto_nhds_unique h3 (hΛ0 fφ)
    rw [h1, ← h4]
    exact hL

end Submission.Obl.br3_plane_mixed_measures_of_smooth_traces
