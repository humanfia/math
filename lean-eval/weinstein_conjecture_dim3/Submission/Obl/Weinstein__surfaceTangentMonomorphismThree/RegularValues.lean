import Mathlib

/-! # Regular values of maps from manifolds of equal dimension -/

open MeasureTheory Set Function Module Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.Weinstein__surfaceTangentMonomorphismThree

variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M]

/-- The critical values of a smooth map between spaces of equal dimension form a null set.
The countable chart cover suffices even for a noncompact domain such as a tangent bundle. -/
theorem ae_regular_value_of_chart_cover [MeasurableSpace F] [BorelSpace F]
    (μ : Measure F) [μ.IsAddHaarMeasure] (hd : finrank ℝ E = finrank ℝ F)
    {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) {ι : Type*} [Countable ι]
    (p : ι → M) (hp : ∀ x, ∃ i, x ∈ (chartAt H (p i)).source) :
    ∀ᵐ y ∂μ, ∀ x, f x = y → Surjective (mfderiv I 𝓘(ℝ, F) f x) := by
  let A : F ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq hd.symm
  let φ (i : ι) := extChartAt I (p i)
  let ψ (i : ι) := (φ i).symm ∘ A
  let U (i : ι) := A ⁻¹' (φ i).target
  let g (i : ι) := f ∘ ψ i
  let S (i : ι) := {z | z ∈ U i ∧ ¬ Surjective (mfderiv I 𝓘(ℝ, F) f (ψ i z))}
  have null (i : ι) : μ (g i '' S i) = 0 := by
    have hψ (z : F) (hz : z ∈ U i) : MDifferentiableAt 𝓘(ℝ, F) I (ψ i) z := by
      have he := (contMDiffOn_extChartAt_symm (I := I) (n := ∞) (p i)).contMDiffAt
        ((isOpen_extChartAt_target (I := I) (p i)).mem_nhds hz)
      exact (he.mdifferentiableAt (by simp)).comp z A.differentiableAt.mdifferentiableAt
    have hmf (z : F) (hz : z ∈ U i) :
        MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, F) (g i) z :=
      ((hf (ψ i z)).mdifferentiableAt (by simp)).comp z (hψ z hz)
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ (f' := fderiv ℝ (g i))
    · intro z hz
      exact ((hmf z hz.1).differentiableAt.hasFDerivAt).hasFDerivWithinAt
    · intro z hz
      apply LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
      intro hker
      have hg : Surjective (fderiv ℝ (g i) z) :=
        LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hker)
      have hM : Surjective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (g i) z) := by
        rwa [mfderiv_eq_fderiv]
      rw [show g i = f ∘ ψ i from rfl, mfderiv_comp z ((hf _).mdifferentiableAt (by simp))
        (hψ z hz.1)] at hM
      apply hz.2
      intro w
      obtain ⟨u, hu⟩ := hM w
      exact ⟨_, hu⟩
  rw [ae_iff]
  apply measure_mono_null _ (measure_iUnion_null null)
  intro y hy
  simp only [mem_ofPred_eq, not_forall] at hy
  obtain ⟨x, hxy, hsing⟩ := hy
  obtain ⟨i, hi⟩ := hp x
  have hx : x ∈ (φ i).source := by simpa [φ] using hi
  let z := A.symm (φ i x)
  have haz : A z = φ i x := A.apply_symm_apply _
  have hψz : ψ i z = x := by simp [ψ, haz, (φ i).left_inv hx]
  exact mem_iUnion.mpr ⟨i, z, ⟨by simpa [U, haz] using (φ i).map_source hx, hψz ▸ hsing⟩,
    (congrArg f hψz).trans hxy⟩

end Submission.Obl.Weinstein__surfaceTangentMonomorphismThree
