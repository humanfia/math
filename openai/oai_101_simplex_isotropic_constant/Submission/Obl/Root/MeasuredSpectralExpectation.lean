import Submission.Obl.Root.ContinuousLTwo
import Submission.Obl.Root.LogDetSpectralBounds
import Submission.Lib.GaussianTransport.GaussianInverse

/-! Strong matrix L2 convergence preserves continuous spectral expectations under
almost-everywhere spectral bounds. No continuity of the matrix fields is needed. -/

open MeasureTheory Filter Topology
open scoped MatrixOrder Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.MeasuredSpectralExpectation

variable {Ω α ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℝ

/-- The continuous-observation limit only needs membership in its continuity set
almost everywhere. -/
theorem matrix_observation_tendsto {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {μ : Measure Ω} {l : Filter α} [l.IsCountablyGenerated]
    {u : α → Ω → Mat} {v : Ω → Mat} {ψ : Mat → Y} {K : Set Mat} {bound : Ω → ℝ}
    (hu : ∀ n i j, MemLp (fun x => u n x i j) 2 μ)
    (hv : ∀ i j, MemLp (fun x => v x i j) 2 μ)
    (hlim : Tendsto (fun n => ∫ x, frobSq (u n x-v x) ∂μ) l (𝓝 0))
    (hψ : ContinuousOn ψ K) (huK : ∀ n, ∀ᵐ x ∂μ, u n x ∈ K)
    (hvK : ∀ᵐ x ∂μ, v x ∈ K)
    (hmeas : ∀ n, AEStronglyMeasurable (fun x => ψ (u n x)) μ)
    (hint : Integrable bound μ) (hbound : ∀ n, ∀ᵐ x ∂μ, ‖ψ (u n x)‖ ≤ bound x) :
    Tendsto (fun n => ∫ x, ψ (u n x) ∂μ) l (𝓝 (∫ x, ψ (v x) ∂μ)) := by
  have hu' (n) : MemLp (fun x => matrixVector (u n x)) 2 μ :=
    MemLp.of_eval_piLp fun p => hu n p.1 p.2
  have hv' : MemLp (fun x => matrixVector (v x)) 2 μ :=
    MemLp.of_eval_piLp fun p => hv p.1 p.2
  have ht : Tendsto (fun n => ∫ x, ‖matrixVector (u n x)-matrixVector (v x)‖^2 ∂μ)
      l (𝓝 0) := by
    simpa only [← matrixVector_sub,matrixVector_norm_sq] using hlim
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ms,_,hms⟩ :=
    Submission.Obl.Entropy__affine_limit_density.exists_ae_subsequence_of_integral_sq
      (fun n => hu' (ns n)) hv' (ht.comp hns)
  refine ⟨ms,tendsto_integral_of_dominated_convergence bound
    (fun n => hmeas (ns (ms n))) hint (fun n => hbound (ns (ms n))) ?_⟩
  have hmem : ∀ᵐ x ∂μ, ∀ n : ℕ, u (ns (ms n)) x ∈ K :=
    ae_all_iff.2 (fun n => huK _)
  filter_upwards [hms,hvK,hmem] with x hx hvx hux
  have hc : Tendsto (fun n => u (ns (ms n)) x) atTop (𝓝 (v x)) := by
    simpa only [Function.comp_def,matrixOfVector_matrixVector] using
      continuous_matrixOfVector.continuousAt.tendsto.comp hx
  exact (hψ (v x) hvx).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨hc,Eventually.of_forall hux⟩)

/-- Spectral functions are ae measurable on an ae bounded Hermitian field. -/
lemma aestronglyMeasurable_cfc {μ : Measure Ω} {A : Ω → Mat} {a b : ℝ} {f : ℝ → ℝ}
    (hA : AEStronglyMeasurable A μ) (hf : ContinuousOn f (Set.Icc a b))
    (hb : ∀ᵐ x ∂μ, (A x).IsHermitian ∧ spectrum ℝ (A x) ⊆ Set.Icc a b) :
    AEStronglyMeasurable (fun x => cfc f (A x)) μ := by
  classical
  letI : MeasurableSpace Mat := borel Mat
  letI : BorelSpace Mat := ⟨rfl⟩
  let K : Set Mat := {B | a • (1 : Mat) ≤ B ∧ B ≤ b • (1 : Mat)}
  have hKm : MeasurableSet K :=
    (isClosed_le continuous_const continuous_id).measurableSet.inter
      (isClosed_le continuous_id continuous_const).measurableSet
  have hKH (B : Mat) (hB : B ∈ K) : B.IsHermitian := by
    have hpos := Matrix.le_iff.mp hB.1
    have hsym : (a • (1 : Mat)).IsHermitian := Matrix.isHermitian_one.smul (IsSelfAdjoint.all a)
    simpa only [sub_add_cancel] using hpos.isHermitian.add hsym
  have hKs (B : Mat) (hB : B ∈ K) : spectrum ℝ B ⊆ Set.Icc a b := by
    have hlo := (algebraMap_le_cfc_iff (fun t : ℝ => t) a B
      continuous_id.continuousOn (hKH B hB).isSelfAdjoint).mp
      (by simpa only [cfc_id' ℝ B (hKH B hB).isSelfAdjoint,
        Algebra.algebraMap_eq_smul_one] using hB.1)
    have hhi := (cfc_le_algebraMap_iff (fun t : ℝ => t) b B
      continuous_id.continuousOn (hKH B hB).isSelfAdjoint).mp
      (by simpa only [cfc_id' ℝ B (hKH B hB).isSelfAdjoint,
        Algebra.algebraMap_eq_smul_one] using hB.2)
    exact fun t ht => ⟨hlo t ht,hhi t ht⟩
  have hc : ContinuousOn (cfc f : Mat → Mat) K :=
    (continuousOn_cfc Mat isCompact_Icc f hf).mono
      (fun B hB => ⟨(hKH B hB).isSelfAdjoint,hKs B hB⟩)
  have hm := (hc.measurable_piecewise (g := fun _ => (0:Mat)) continuous_const.continuousOn hKm).comp_aemeasurable
    hA.aemeasurable
  apply hm.aestronglyMeasurable.congr
  filter_upwards [hb] with x hx
  exact Set.piecewise_eq_of_mem K (cfc f) (fun _ => (0:Mat))
    (matrix_order_bounds_of_spectrum hx.1 hx.2)

/-- Almost-everywhere compact spectral bounds suffice for convergence of any
continuous spectral expectation. -/
theorem cfc_tendsto {μ : Measure Ω} [IsFiniteMeasure μ]
    {l : Filter α} [l.IsCountablyGenerated]
    {u : α → Ω → Mat} {v : Ω → Mat} {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b))
    (hu : ∀ n i j, MemLp (fun x => u n x i j) 2 μ)
    (hv : ∀ i j, MemLp (fun x => v x i j) 2 μ)
    (huH : ∀ n, ∀ᵐ x ∂μ, (u n x).IsHermitian ∧ spectrum ℝ (u n x) ⊆ Set.Icc a b)
    (hvH : ∀ᵐ x ∂μ, (v x).IsHermitian ∧ spectrum ℝ (v x) ⊆ Set.Icc a b)
    (hlim : Tendsto (fun n => ∫ x, frobSq (u n x-v x) ∂μ) l (𝓝 0)) :
    Tendsto (fun n => ∫ x, cfc f (u n x) ∂μ) l (𝓝 (∫ x, cfc f (v x) ∂μ)) := by
  obtain ⟨R,hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hm (n) : AEStronglyMeasurable (u n) μ := by
    have hh : MemLp (fun x => matrixVector (u n x)) 2 μ :=
      MemLp.of_eval_piLp fun p => hu n p.1 p.2
    exact continuous_matrixOfVector.comp_aestronglyMeasurable hh.aestronglyMeasurable
  apply matrix_observation_tendsto hu hv hlim
    (continuousOn_cfc Mat isCompact_Icc f hf)
    (fun n => (huH n).mono (fun x hx => ⟨hx.1.isSelfAdjoint,hx.2⟩))
    (hvH.mono (fun x hx => ⟨hx.1.isSelfAdjoint,hx.2⟩))
    (fun n => aestronglyMeasurable_cfc (hm n) hf (huH n)) (integrable_const (max R 0))
  intro n
  filter_upwards [huH n] with x hx
  exact norm_cfc_le (le_max_right _ _) (fun t ht =>
    (hR t (hx.2 ht)).trans (le_max_left _ _))

end Submission.Obl.Root.MeasuredSpectralExpectation
