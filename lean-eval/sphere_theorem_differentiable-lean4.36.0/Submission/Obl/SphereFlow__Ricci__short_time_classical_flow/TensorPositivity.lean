import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.TensorMetric
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.MetricCoordinates

/-! Uniform short-time preservation of the positive reconstructed metric cone. -/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
namespace SystemGeometry

section CompactTube

variable {X V : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace V]

/-- A continuous family over a compact space remains in any prescribed open
admissible set for a common positive interval. -/
lemma shortTime_open_property {T : ℝ} (hT : 0 < T) (f : ℝ → X → V)
    (hf : ContinuousOn (Function.uncurry f) (Ico 0 T ×ˢ univ))
    {U : Set (X × V)} (hU : IsOpen U) (h0 : ∀ x, (x, f 0 x) ∈ U) :
    ∃ S : ℝ, 0 < S ∧ S < T ∧ ∀ t ∈ Icc 0 S, ∀ x, (x, f t x) ∈ U := by
  have hhalf : 0 < T / 2 := half_pos hT
  let f' : ℝ → X → V := fun t x => f (projIcc 0 (T / 2) hhalf.le t) x
  have hf' : Continuous (fun p : ℝ × X => (p.2, f' p.1 p.2)) := by
    apply continuous_snd.prodMk
    have ha : Continuous (fun p : ℝ × X => ((projIcc 0 (T / 2) hhalf.le p.1 : ℝ), p.2)) :=
      ((continuous_subtype_val.comp continuous_projIcc).comp continuous_fst).prodMk continuous_snd
    exact hf.comp_continuous ha (fun p => ⟨⟨(projIcc 0 (T / 2) hhalf.le p.1).property.1,
      lt_of_le_of_lt (projIcc 0 (T / 2) hhalf.le p.1).property.2 (half_lt_self hT)⟩, mem_univ _⟩)
  have hevent : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ (univ : Set X), (x, f' t x) ∈ U := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro x _
    apply hf'.continuousAt (hU.mem_nhds ?_)
    change (x, f (projIcc 0 (T / 2) hhalf.le 0) x) ∈ U
    rw [projIcc_of_mem hhalf.le (show (0 : ℝ) ∈ Icc 0 (T / 2) from ⟨le_rfl, hhalf.le⟩)]
    exact h0 x
  obtain ⟨S, hS, hs⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (nhdsWithin_le_nhds hevent)
  refine ⟨min S (T / 2), lt_min hS hhalf, (min_le_right _ _).trans_lt (half_lt_self hT), ?_⟩
  intro t ht x
  have hh := hs (show t ∈ Icc 0 S from ⟨ht.1, ht.2.trans (min_le_left _ _)⟩) x (mem_univ _)
  change (x, f (projIcc 0 (T / 2) hhalf.le t) x) ∈ U at hh
  rw [projIcc_of_mem hhalf.le ⟨ht.1, ht.2.trans (min_le_right _ _)⟩] at hh
  exact hh

end CompactTube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

noncomputable local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  inferInstanceAs (NormedAddCommGroup E)

noncomputable local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  inferInstanceAs (NormedSpace ℝ E)

noncomputable local instance (x : M) : IsNormableSpace ℝ (TangentSpace I x) :=
  inferInstanceAs (IsNormableSpace ℝ E)

namespace SmoothSpanningFrame

open Submission.Obl.SphereFlow__quarter_pinched_pic2
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {κ : Type} [Fintype κ] (F : SmoothSpanningFrame (I := I) (M := M) κ)

lemma coefficients_frame_continuousAt {x₀ x : M} (hx : x ∈ (chartAt H x₀).source)
    (v : E) (a : κ) :
    ContinuousAt (fun q => F.coefficients q (frameMap I x₀ q v) a) x := by
  obtain ⟨X, hX, hXe⟩ := crl_exists_field (I := I) x₀ x hx v
  have hh := (F.smooth_coefficients a ⟨X, hX⟩).continuous.continuousAt (x := x)
  apply hh.congr_of_eventuallyEq
  filter_upwards [hXe] with q hq
  change F.coefficients q (frameMap I x₀ q v) a = F.coefficients q (X q) a
  rw [hq]

set_option maxHeartbeats 20000000 in
/-- Admissibility of the redundant tensor coefficients is open jointly in the
manifold point and the scalar coefficient matrix. -/
lemma isOpen_positive : IsOpen {p : M × (κ → κ → ℝ) | F.Positive p.1 p.2} := by
  let : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  rw [isOpen_iff_mem_nhds]
  intro p hp
  let B : M × (κ → κ → ℝ) → E →L[ℝ] E →L[ℝ] ℝ := fun q =>
    (F.decodeContinuous q.1 q.2).bilinearComp (frameMap I p.1 q.1) (frameMap I p.1 q.1)
  have hB : ContinuousAt B p := by
    apply continuousAt_clm_apply.mpr
    intro v
    apply continuousAt_clm_apply.mpr
    intro w
    rw [show (fun q => B q v w) = (fun q : M × (κ → κ → ℝ) => ∑ a, ∑ b, q.2 a b *
      F.coefficients q.1 (frameMap I p.1 q.1 v) a *
      F.coefficients q.1 (frameMap I p.1 q.1 w) b) from funext fun q => rfl]
    apply tendsto_finsetSum
    intro a _
    apply tendsto_finsetSum
    intro b _
    have hc (v : E) (a : κ) : ContinuousAt
        (fun q : M × (κ → κ → ℝ) => F.coefficients q.1 (frameMap I p.1 q.1 v) a) p :=
      (F.coefficients_frame_continuousAt (mem_chart_source H p.1) v a).comp continuous_fst.continuousAt
    have hu : ContinuousAt (fun q : M × (κ → κ → ℝ) => q.2 a b) p :=
      ((continuous_apply b).comp ((continuous_apply a).comp continuous_snd)).continuousAt
    exact (hu.mul (hc v a)).mul (hc w b)
  have hpos : ∀ v : E, v ≠ 0 → 0 < B p v v := by
    intro v hv
    apply hp (frameMap I p.1 p.1 v)
    intro hz
    let L : E →L[ℝ] E := mfderiv I 𝓘(ℝ, E) (extChartAt I p.1) p.1
    have hh : L (frameMap I p.1 p.1 v) = v := crl_mfderiv_frame (mem_chart_source H p.1) v
    have hh' : L (frameMap I p.1 p.1 v) = 0 := by
      rw [hz]
      exact L.map_zero
    exact hv (hh.symm.trans hh')
  have hgood := hB (isOpen_positive_bilinear.mem_nhds hpos)
  have hsource : ∀ᶠ q : M × (κ → κ → ℝ) in 𝓝 p, q.1 ∈ (chartAt H p.1).source :=
    continuous_fst.continuousAt ((chartAt H p.1).open_source.mem_nhds (mem_chart_source H p.1))
  filter_upwards [hgood, hsource] with q hq hqs
  intro v hv
  let z : E := mfderiv I 𝓘(ℝ, E) (extChartAt I p.1) q.1 v
  have hz : frameMap I p.1 q.1 z = v := frame_chart_derivative hqs v
  have hzn : z ≠ 0 := by
    intro heq
    apply hv
    rw [heq, map_zero] at hz
    exact hz.symm
  have hh := hq z hzn
  change 0 < F.decode q.1 q.2 (frameMap I p.1 q.1 z) (frameMap I p.1 q.1 z) at hh
  rwa [hz] at hh

/-- Positivity at the initial time persists uniformly over a compact manifold. -/
lemma shortTime_positive [CompactSpace M] {T : ℝ} (hT : 0 < T)
    (U : ℝ → M → κ → κ → ℝ)
    (hU : ∀ a b, ContinuousOn (fun p : ℝ × M => U p.1 p.2 a b) (Ico 0 T ×ˢ univ))
    (h0 : ∀ x, F.Positive x (U 0 x)) :
    ∃ S : ℝ, 0 < S ∧ S < T ∧ ∀ t ∈ Icc 0 S, ∀ x, F.Positive x (U t x) := by
  exact shortTime_open_property hT U (by
    intro p hp
    apply continuousWithinAt_pi.mpr
    intro a
    apply continuousWithinAt_pi.mpr
    intro b
    exact hU a b p hp) F.isOpen_positive h0

end SmoothSpanningFrame
end SystemGeometry
end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
