import Submission.Obl.Entropy__affine_limit_density.L2Limits
import Submission.Obl.Root.LogDetConvergence

open MeasureTheory Filter Topology

namespace Submission.Obl.Root

/-- A dominated continuous observation is stable under strong `L²` convergence.
Only continuity on the common range of the fields is required. -/
theorem tendsto_integral_continuous_observation_of_LTwo
    {Ω α E F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure Ω} {l : Filter α} [l.IsCountablyGenerated]
    {u : α → Ω → E} {v : Ω → E} {ψ : E → F} {K : Set E} {bound : Ω → ℝ}
    (hu : ∀ n, MemLp (u n) 2 μ) (hv : MemLp v 2 μ)
    (hlim : Tendsto (fun n => ∫ x, ‖u n x - v x‖ ^ 2 ∂μ) l (𝓝 0))
    (hψ : ContinuousOn ψ K) (huK : ∀ n x, u n x ∈ K) (hvK : ∀ x, v x ∈ K)
    (hmeas : ∀ n, AEStronglyMeasurable (fun x => ψ (u n x)) μ)
    (hint : Integrable bound μ) (hbound : ∀ n, ∀ᵐ x ∂μ, ‖ψ (u n x)‖ ≤ bound x) :
    Tendsto (fun n => ∫ x, ψ (u n x) ∂μ) l (𝓝 (∫ x, ψ (v x) ∂μ)) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ms, _, hms⟩ :=
    Submission.Obl.Entropy__affine_limit_density.exists_ae_subsequence_of_integral_sq
      (fun n => hu (ns n)) hv (hlim.comp hns)
  refine ⟨ms, tendsto_integral_of_dominated_convergence bound
    (fun n => hmeas (ns (ms n))) hint (fun n => hbound (ns (ms n))) ?_⟩
  filter_upwards [hms] with x hx
  exact (hψ (v x) (hvK x)).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨hx, Filter.Eventually.of_forall fun n => huK _ x⟩)

/-- Coordinate flattening identifies the matrix Frobenius energy with Euclidean energy. -/
noncomputable def matrixVector {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) : EuclideanSpace ℝ (ι × κ) :=
  WithLp.toLp 2 (fun p => A p.1 p.2)

lemma matrixVector_norm_sq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) : ‖matrixVector A‖ ^ 2 = frobSq A := by
  simp only [EuclideanSpace.real_norm_sq_eq, matrixVector,
    Fintype.sum_prod_type, frobSq]

lemma matrixVector_sub {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A B : Matrix ι κ ℝ) : matrixVector (A - B) = matrixVector A - matrixVector B := by
  rfl

noncomputable def matrixOfVector {ι κ : Type*} [Fintype ι] [Fintype κ]
    (v : EuclideanSpace ℝ (ι × κ)) : Matrix ι κ ℝ := fun i j => v (i, j)

lemma continuous_matrixOfVector {ι κ : Type*} [Fintype ι] [Fintype κ] :
    Continuous (matrixOfVector : EuclideanSpace ℝ (ι × κ) → Matrix ι κ ℝ) := by
  unfold matrixOfVector
  fun_prop

lemma matrixOfVector_matrixVector {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) : matrixOfVector (matrixVector A) = A := rfl

/-- Dominated continuous matrix observations preserve convergence in Frobenius `L²`. -/
theorem tendsto_integral_matrix_observation_of_LTwo
    {Ω α ι κ F : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure Ω} {l : Filter α} [l.IsCountablyGenerated]
    {u : α → Ω → Matrix ι κ ℝ} {v : Ω → Matrix ι κ ℝ}
    {ψ : Matrix ι κ ℝ → F} {K : Set (Matrix ι κ ℝ)} {bound : Ω → ℝ}
    (hu : ∀ n i j, MemLp (fun x => u n x i j) 2 μ)
    (hv : ∀ i j, MemLp (fun x => v x i j) 2 μ)
    (hlim : Tendsto (fun n => ∫ x, frobSq (u n x - v x) ∂μ) l (𝓝 0))
    (hψ : ContinuousOn ψ K) (huK : ∀ n x, u n x ∈ K) (hvK : ∀ x, v x ∈ K)
    (hmeas : ∀ n, AEStronglyMeasurable (fun x => ψ (u n x)) μ)
    (hint : Integrable bound μ) (hbound : ∀ n, ∀ᵐ x ∂μ, ‖ψ (u n x)‖ ≤ bound x) :
    Tendsto (fun n => ∫ x, ψ (u n x) ∂μ) l (𝓝 (∫ x, ψ (v x) ∂μ)) := by
  have hu' (n : α) : MemLp (fun x => matrixVector (u n x)) 2 μ :=
    MemLp.of_eval_piLp fun p => hu n p.1 p.2
  have hv' : MemLp (fun x => matrixVector (v x)) 2 μ :=
    MemLp.of_eval_piLp fun p => hv p.1 p.2
  have ht : Tendsto (fun n => ∫ x, ‖matrixVector (u n x) - matrixVector (v x)‖ ^ 2 ∂μ)
      l (𝓝 0) := by
    simpa only [← matrixVector_sub, matrixVector_norm_sq] using hlim
  exact tendsto_integral_continuous_observation_of_LTwo
    (u := fun n x => matrixVector (u n x)) (v := fun x => matrixVector (v x))
    (ψ := ψ ∘ matrixOfVector) (K := matrixOfVector ⁻¹' K) hu' hv' ht
    (hψ.comp continuous_matrixOfVector.continuousOn (fun _ h => h)) huK hvK hmeas hint hbound

end Submission.Obl.Root
