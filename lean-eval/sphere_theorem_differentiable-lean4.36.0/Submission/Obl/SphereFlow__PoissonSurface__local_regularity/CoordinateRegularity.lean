import Submission.Obl.SphereFlow__PoissonSurface__local_regularity.HaarRegularity

open Set MeasureTheory

namespace Submission.Obl.SphereFlow__PoissonSurface__local_regularity

open Submission.Obl.SphereFlow__SurfaceParabolic__short_time

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem memLp_changeCoordinates
    {W : Type*} [NormedAddCommGroup W] (e : E ≃L[ℝ] R2) (μ : Measure E)
    {U : Set E} {f : E → W}
    (hf : ∀ K : Set E, IsCompact K → K ⊆ U → MemLp f 2 (μ.restrict K)) :
    ∀ K : Set R2, IsCompact K → K ⊆ e '' U →
      MemLp (fun y => f (e.symm y)) 2 ((μ.map e).restrict K) := by
  intro K hK hKU
  have he : MeasurableEmbedding (e : E → R2) := e.toHomeomorph.measurableEmbedding
  rw [he.restrict_map, he.memLp_map_measure_iff]
  have hpre : e ⁻¹' K ⊆ U := by
    intro x hx
    obtain ⟨y, hy, heq⟩ := hKU hx
    exact e.injective heq ▸ hy
  simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using
    hf (e ⁻¹' K) (e.toHomeomorph.isCompact_preimage.mpr hK) hpre

/-- Coordinate-invariant local elliptic regularity on a two-dimensional real
normed space, for any normalization of additive Haar measure. -/
theorem local_regularity_in_coordinates (e : E ≃L[ℝ] R2)
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {U : Set E} (hU : IsOpen U) {A : E → (E →L[ℝ] ℝ) →L[ℝ] E}
    {u F : E → ℝ} {G : E → E →L[ℝ] ℝ}
    (hA : ContDiffOn ℝ (⊤ : ℕ∞) A U)
    (hpos : ∀ y ∈ U, ∀ ℓ : E →L[ℝ] ℝ, ℓ ≠ 0 → 0 < ℓ (A y ℓ))
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U)
    (hu : ∀ K : Set E, IsCompact K → K ⊆ U → MemLp u 2 (μ.restrict K))
    (hG : ∀ K : Set E, IsCompact K → K ⊆ U → MemLp G 2 (μ.restrict K))
    (hgrad : HasWeakGradientOn μ U u G)
    (hdiv : HasWeakDivergenceOn μ U (fun y => A y (G y)) F) :
    ∃ w : E → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) w U ∧ u =ᵐ[μ.restrict U] w := by
  let P : (R2 →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ E R2 ℝ).flip e.toContinuousLinearMap
  let Q : (E →L[ℝ] ℝ) →L[ℝ] (R2 →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ R2 E ℝ).flip e.symm.toContinuousLinearMap
  let B : R2 → (R2 →L[ℝ] ℝ) →L[ℝ] R2 :=
    fun y => e.toContinuousLinearMap.comp ((A (e.symm y)).comp P)
  let G' : R2 → R2 →L[ℝ] ℝ := fun y => (G (e.symm y)).comp e.symm.toContinuousLinearMap
  have hVU : MapsTo e.symm (e '' U) U := by
    rintro _ ⟨x, hx, rfl⟩
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hx
  have hV : IsOpen (e '' U) := e.toHomeomorph.isOpenMap U hU
  have hB : ContDiffOn ℝ (⊤ : ℕ∞) B (e '' U) :=
    contDiffOn_const.clm_comp
      ((hA.comp e.symm.contDiff.contDiffOn hVU).clm_comp contDiffOn_const)
  have hBpos : ∀ y ∈ e '' U, ∀ ℓ : R2 →L[ℝ] ℝ, ℓ ≠ 0 → 0 < ℓ (B y ℓ) := by
    intro y hy ℓ hℓ
    have hP : P ℓ ≠ 0 := by
      intro hz
      apply hℓ
      ext v
      have hh := congrArg (fun T : E →L[ℝ] ℝ => T (e.symm v)) hz
      simpa [P] using hh
    exact hpos (e.symm y) (hVU hy) (P ℓ) hP
  have hF' : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => F (e.symm y)) (e '' U) :=
    hF.comp e.symm.contDiff.contDiffOn hVU
  have hG' (K : Set R2) (hK : IsCompact K) (hKV : K ⊆ e '' U) :
      MemLp G' 2 ((μ.map e).restrict K) :=
    Q.comp_memLp' (memLp_changeCoordinates e μ hG K hK hKV)
  have hPG (y : R2) : P (G' y) = G (e.symm y) := by
    ext z
    simp [P, G']
  have hdiv' : HasWeakDivergenceOn (μ.map e) (e '' U) (fun y => B y (G' y))
      (fun y => F (e.symm y)) := by
    have heq : (fun y => B y (G' y)) = fun y => e (A (e.symm y) (G (e.symm y))) := by
      funext y
      change e (A (e.symm y) (P (G' y))) = _
      rw [hPG]
    rw [heq]
    exact hdiv.changeCoordinates e
  obtain ⟨w, hw, hae⟩ := local_regularity_R2_haar (μ.map e) hV hB hBpos hF'
    (memLp_changeCoordinates e μ hu) hG' (hgrad.changeCoordinates e) hdiv'
  refine ⟨fun x => w (e x), hw.comp e.contDiff.contDiffOn (mapsTo_image e U), ?_⟩
  have he : MeasurableEmbedding (e : E → R2) := e.toHomeomorph.measurableEmbedding
  rw [he.restrict_map, Set.preimage_image_eq U e.injective] at hae
  have hh := he.ae_map_iff.mp hae
  filter_upwards [hh] with x hx
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using hx

end Submission.Obl.SphereFlow__PoissonSurface__local_regularity
