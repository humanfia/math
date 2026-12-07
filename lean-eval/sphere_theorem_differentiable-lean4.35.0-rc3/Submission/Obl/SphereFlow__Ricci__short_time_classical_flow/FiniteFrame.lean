import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.SystemAtlas
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.CoordinateGauge

/-! A finite collection of smooth vector fields with a smooth right inverse. -/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
namespace SystemGeometry

open Submission.Obl.SphereFlow__quarter_pinched_pic2
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

/-- Smoothness of a scalar function localized in an open set. -/
lemma contMDiff_mul_of_tsupport {φ ψ : M → ℝ} {U : Set M}
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hU : IsOpen U)
    (hsupp : tsupport φ ⊆ U) (hψ : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ ψ U) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => φ x * ψ x) := by
  intro x
  by_cases hx : x ∈ tsupport φ
  · exact (hφ x).mul (hψ.contMDiffAt (hU.mem_nhds (hsupp hx)))
  · apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with y hy
    rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]

/-- A finite smooth spanning family, together with a smooth linear choice of coefficients. -/
structure SmoothSpanningFrame (κ : Type) [Fintype κ] where
  field : κ → Fields I M
  coefficients : (x : M) → TangentSpace I x →ₗ[ℝ] (κ → ℝ)
  reconstruct : ∀ x v, ∑ a, coefficients x v a • field a x = v
  smooth_coefficients : ∀ a (Y : Fields I M),
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => coefficients x (Y x) a)

lemma coordinateFrame_contMDiffAt {x₀ x : M} (hx : x ∈ (chartAt H x₀).source) (u : E) :
    ContMDiffAt I I.tangent ∞ (fun y => TotalSpace.mk' E y (frameMap I x₀ y u)) x := by
  apply ((trivializationAt E (TangentSpace I) x₀).contMDiffAt_symmL (IB := I) (n := ∞)
    (mem_baseSet_of_mem_chart hx)).clm_bundle_apply
  rw [contMDiffAt_section]
  exact contMDiffAt_const

variable {ι : Type} [Fintype ι] {d : ℕ}
  (b : Module.Basis (Fin d) ℝ E) (pt : ι → M) (σ : ι → M → ℝ)
  (hσ : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (σ i))
  (hsupp : ∀ i, tsupport (σ i) ⊆ (chartAt H (pt i)).source)
  (hsum : ∀ x, ∑ i, σ i x ^ 2 = 1)

/-- A coordinate vector localized by a partition function. -/
noncomputable def partitionFrameField (p : ι × Fin d) : Fields I M :=
  ⟨fun x => σ p.1 x • frameMap I (pt p.1) x (b p.2),
    (hσ p.1).contMDiffOn.smul_section_of_tsupport
      (chartAt H (pt p.1)).open_source (hsupp p.1)
      (fun _x hx => (coordinateFrame_contMDiffAt hx (b p.2)).contMDiffWithinAt)⟩

/-- The matching coefficient map uses the same partition function. -/
noncomputable def partitionFrameCoefficients (x : M) :
    TangentSpace I x →ₗ[ℝ] ((ι × Fin d) → ℝ) where
  toFun v p := σ p.1 x * b.repr
    ((trivializationAt E (TangentSpace I) (pt p.1)).continuousLinearMapAt ℝ x v) p.2
  map_add' v w := by ext p; simp [mul_add]
  map_smul' a v := by ext p; simp [mul_left_comm]

include hσ hsupp in
lemma partitionFrameCoefficients_smooth (p : ι × Fin d) (Y : Fields I M) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => partitionFrameCoefficients (I := I) b pt σ x (Y x) p) := by
  apply contMDiff_mul_of_tsupport (hσ p.1) (chartAt H (pt p.1)).open_source (hsupp p.1)
  intro x hx
  have hb := mem_baseSet_of_mem_chart (I := I) hx
  have hcoord := ((trivializationAt E (TangentSpace I) (pt p.1)).contMDiffAt_section_iff hb).mp
    Y.contMDiff.contMDiffAt
  have h := ((b.coord p.2).toContinuousLinearMap.contDiff.contMDiff.contMDiffAt).comp x hcoord
  apply h.contMDiffWithinAt.congr_of_eventuallyEq _ ?_
  · apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [(chartAt H (pt p.1)).open_source.mem_nhds hx] with y hy
    rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ (mem_baseSet_of_mem_chart hy)]
    rfl
  · rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hb]
    rfl

include hsum in
lemma partitionFrame_reconstruct (x : M) (v : TangentSpace I x) :
    ∑ p : ι × Fin d, partitionFrameCoefficients (I := I) b pt σ x v p •
      partitionFrameField b pt σ hσ hsupp p x = v := by
  classical
  have hi (i : ι) : (∑ a : Fin d,
      (σ i x * b.repr ((trivializationAt E (TangentSpace I) (pt i)).continuousLinearMapAt ℝ x v) a) •
        (σ i x • frameMap I (pt i) x (b a))) = (σ i x ^ 2) • v := by
    by_cases hz : σ i x = 0
    · simp [hz]
    have hx : x ∈ (chartAt H (pt i)).source :=
      hsupp i (subset_closure (Function.mem_support.mpr hz))
    have hframe : (∑ a : Fin d,
        b.repr ((trivializationAt E (TangentSpace I) (pt i)).continuousLinearMapAt ℝ x v) a •
          frameMap I (pt i) x (b a)) = v := by
      simp_rw [← map_smul]
      rw [← map_sum, b.sum_repr]
      exact (trivializationAt E (TangentSpace I) (pt i)).symmL_continuousLinearMapAt
        (mem_baseSet_of_mem_chart hx) v
    calc
      _ = ∑ a : Fin d, (σ i x ^ 2) •
          (b.repr ((trivializationAt E (TangentSpace I) (pt i)).continuousLinearMapAt ℝ x v) a •
            frameMap I (pt i) x (b a)) := by
        apply Finset.sum_congr rfl
        intro a _
        simp only [smul_smul]
        rw [show (σ i x * b.repr
          ((trivializationAt E (TangentSpace I) (pt i)).continuousLinearMapAt ℝ x v) a) * σ i x =
          σ i x ^ 2 * b.repr
          ((trivializationAt E (TangentSpace I) (pt i)).continuousLinearMapAt ℝ x v) a by ring]
      _ = (σ i x ^ 2) • v := by rw [← Finset.smul_sum, hframe]
  change (∑ p : ι × Fin d,
    (σ p.1 x * b.repr ((trivializationAt E (TangentSpace I) (pt p.1)).continuousLinearMapAt ℝ x v) p.2) •
      (σ p.1 x • frameMap I (pt p.1) x (b p.2))) = v
  rw [Fintype.sum_prod_type]
  simp_rw [hi]
  rw [← Finset.sum_smul, hsum, one_smul]

/-- The normalized finite atlas supplies a smooth right inverse to evaluation of its frame. -/
noncomputable def partitionSpanningFrame : SmoothSpanningFrame (I := I) (M := M) (ι × Fin d) where
  field := partitionFrameField b pt σ hσ hsupp
  coefficients := partitionFrameCoefficients b pt σ
  reconstruct := partitionFrame_reconstruct b pt σ hσ hsupp hsum
  smooth_coefficients := partitionFrameCoefficients_smooth b pt σ hσ hsupp

end SystemGeometry
end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
