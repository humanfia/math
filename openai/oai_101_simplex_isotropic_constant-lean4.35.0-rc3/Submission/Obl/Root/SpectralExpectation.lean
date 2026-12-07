import Submission.Obl.Root.ContinuousLTwo
import Submission.Lib.GaussianTransport.GaussianInverse

open MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator

namespace Submission.Obl.Root

/-- On a common compact spectrum, matrix `L²` convergence preserves expectations of
continuous scalar functional calculus. No matrix Lipschitz theorem is required. -/
theorem tendsto_integral_cfc_of_LTwo
    {Ω α ι : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [OpensMeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {μ : Measure Ω} [IsFiniteMeasure μ]
    {l : Filter α} [l.IsCountablyGenerated]
    {u : α → Ω → Matrix ι ι ℝ} {v : Ω → Matrix ι ι ℝ}
    {s : Set ℝ} {f : ℝ → ℝ} (hs : IsCompact s) (hf : ContinuousOn f s)
    (hu : ∀ n i j, MemLp (fun x => u n x i j) 2 μ)
    (hv : ∀ i j, MemLp (fun x => v x i j) 2 μ)
    (huc : ∀ n, Continuous (u n))
    (huh : ∀ n x, (u n x).IsHermitian) (hvh : ∀ x, (v x).IsHermitian)
    (hus : ∀ n x, spectrum ℝ (u n x) ⊆ s) (hvs : ∀ x, spectrum ℝ (v x) ⊆ s)
    (hlim : Tendsto (fun n => ∫ x, frobSq (u n x - v x) ∂μ) l (𝓝 0)) :
    Tendsto (fun n => ∫ x, cfc f (u n x) ∂μ) l (𝓝 (∫ x, cfc f (v x) ∂μ)) := by
  obtain ⟨R, hR⟩ := hs.exists_bound_of_continuousOn hf
  have hcont (n : α) : Continuous (fun x => cfc f (u n x)) :=
    Continuous.cfc' hs f (huc n) (hus n) hf (fun x => (huh n x).isSelfAdjoint)
  apply tendsto_integral_matrix_observation_of_LTwo
    (K := {A : Matrix ι ι ℝ | IsSelfAdjoint A ∧ spectrum ℝ A ⊆ s})
    hu hv hlim (continuousOn_cfc (Matrix ι ι ℝ) hs f hf)
    (fun n x => ⟨(huh n x).isSelfAdjoint, hus n x⟩)
    (fun x => ⟨(hvh x).isSelfAdjoint, hvs x⟩)
    (fun n => (hcont n).aestronglyMeasurable) (integrable_const (max R 0))
  intro n
  exact Filter.Eventually.of_forall fun x => norm_cfc_le (le_max_right _ _)
    (fun t ht => (hR t (hus n x ht)).trans (le_max_left _ _))

/-- The inverse Gaussian-hazard normalization parameter has continuous expectation
under strong Jacobian convergence and common positive spectral bounds. -/
theorem tendsto_integral_inverse_hazard_cfc_of_LTwo
    {Ω α ι : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [OpensMeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {μ : Measure Ω} [IsFiniteMeasure μ]
    {l : Filter α} [l.IsCountablyGenerated]
    {u : α → Ω → Matrix ι ι ℝ} {v : Ω → Matrix ι ι ℝ} {a b : ℝ} (ha : 0 < a)
    (hu : ∀ n i j, MemLp (fun x => u n x i j) 2 μ)
    (hv : ∀ i j, MemLp (fun x => v x i j) 2 μ)
    (huc : ∀ n, Continuous (u n))
    (huh : ∀ n x, (u n x).IsHermitian) (hvh : ∀ x, (v x).IsHermitian)
    (hus : ∀ n x, spectrum ℝ (u n x) ⊆ Set.Icc a b)
    (hvs : ∀ x, spectrum ℝ (v x) ⊆ Set.Icc a b)
    (hlim : Tendsto (fun n => ∫ x, frobSq (u n x - v x) ∂μ) l (𝓝 0)) :
    Tendsto (fun n => ∫ x, cfc Submission.Lib.GaussianTransport.inverseGaussianHazard (u n x) ∂μ)
      l (𝓝 (∫ x, cfc Submission.Lib.GaussianTransport.inverseGaussianHazard (v x) ∂μ)) := by
  apply tendsto_integral_cfc_of_LTwo isCompact_Icc
    (Submission.Lib.GaussianTransport.continuousOn_inverseGaussianHazard.mono ?_)
    hu hv huc huh hvh hus hvs hlim
  exact fun t ht => ha.trans_le ht.1

end Submission.Obl.Root
