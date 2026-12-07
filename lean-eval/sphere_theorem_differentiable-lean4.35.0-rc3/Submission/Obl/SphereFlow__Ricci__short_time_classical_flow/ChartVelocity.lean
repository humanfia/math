import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.ChartExtension
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.CoordinateGauge

/-! A time dependent field supported in a chart becomes a compactly supported Euclidean field. -/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
namespace ChartFlow

open SystemGeometry
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] {d : ℕ}
  (e : E ≃L[ℝ] Sys.Rn d) (x₀ : M)
  (W : ℝ → (x : M) → TangentSpace I x)

/-- Components of the vector field in the fixed Euclidean chart. -/
noncomputable def fieldInChart (t : ℝ) (z : Sys.Rn d) : Sys.Rn d :=
  e ((trivializationAt E (TangentSpace I) x₀)
    ⟨(euclideanChart (I := I) e x₀).symm z, W t ((euclideanChart (I := I) e x₀).symm z)⟩).2

lemma fieldInChart_jointlySmooth {D : Set ℝ} (hW : JointlySmoothField W D) :
    ContDiffOn ℝ ∞ (Function.uncurry (fieldInChart e x₀ W))
      (D ×ˢ (euclideanChart (I := I) e x₀).target) := by
  let c := euclideanChart (I := I) e x₀
  have harg : ContMDiffOn 𝓘(ℝ, ℝ × Sys.Rn d) (𝓘(ℝ, ℝ).prod I) ∞
      (fun p : ℝ × Sys.Rn d => (p.1, c.symm p.2)) (D ×ˢ c.target) := by
    apply (contDiff_fst.contMDiff.contMDiffOn).prodMk
    intro p hp
    exact (euclideanChart_symm_contMDiffAt e x₀ hp.2).comp_contMDiffWithinAt p
      contDiff_snd.contMDiff.contMDiffAt.contMDiffWithinAt
  have hcomp := hW.comp harg (fun p hp => ⟨hp.1, mem_univ _⟩)
  have hcoord := ((trivializationAt E (TangentSpace I) x₀).contMDiffOn_iff (by
    intro p hp
    change c.symm p.2 ∈ (trivializationAt E (TangentSpace I) x₀).baseSet
    apply mem_baseSet_of_mem_chart
    simpa [c] using c.map_target hp.2)).mp hcomp
  exact contMDiffOn_iff_contDiffOn.mp
    (e.contDiff.contMDiff.comp_contMDiffOn hcoord.2)

lemma fieldInChart_apply {y : M} (hy : y ∈ (chartAt H x₀).source) (t : ℝ) :
    fieldInChart e x₀ W t (euclideanChart (I := I) e x₀ y) =
      e ((trivializationAt E (TangentSpace I) x₀) ⟨y, W t y⟩).2 := by
  unfold fieldInChart
  rw [(euclideanChart (I := I) e x₀).left_inv (by simpa using hy)]

/-- Zero extension of the coordinate vector field. -/
noncomputable def localizedVelocity (t : ℝ) (z : Sys.Rn d) : Sys.Rn d := by
  classical
  exact if z ∈ (euclideanChart (I := I) e x₀).target then fieldInChart e x₀ W t z else 0

lemma localizedVelocity_of_mem (t : ℝ) {z : Sys.Rn d}
    (hz : z ∈ (euclideanChart (I := I) e x₀).target) :
    localizedVelocity e x₀ W t z = fieldInChart e x₀ W t z := by
  classical
  exact ite_eq_left hz

lemma localizedVelocity_support {D : Set ℝ} {K : Set M}
    (_hK : K ⊆ (chartAt H x₀).source)
    (hsupp : ∀ t ∈ D, Function.support (W t) ⊆ K) {t : ℝ} (ht : t ∈ D) :
    Function.support (localizedVelocity e x₀ W t) ⊆ euclideanChart (I := I) e x₀ '' K := by
  intro z hz
  have hne := Function.mem_support.mp hz
  by_cases hz' : z ∈ (euclideanChart (I := I) e x₀).target
  · refine ⟨(euclideanChart (I := I) e x₀).symm z, ?_,
      (euclideanChart (I := I) e x₀).right_inv hz'⟩
    apply hsupp t ht
    apply Function.mem_support.mpr
    intro hzero
    apply hne
    rw [localizedVelocity_of_mem e x₀ W t hz']
    unfold fieldInChart
    have hx : (euclideanChart (I := I) e x₀).symm z ∈ (chartAt H x₀).source := by
      simpa using (euclideanChart (I := I) e x₀).map_target hz'
    rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℝ
      (trivializationAt E (TangentSpace I) x₀) (mem_baseSet_of_mem_chart (I := I) hx)]
    rw [hzero]
    exact (congrArg e ((trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ
      ((euclideanChart (I := I) e x₀).symm z)).map_zero).trans e.map_zero
  · exact (hne (by
      unfold localizedVelocity
      exact ite_eq_right hz')).elim

lemma localizedVelocity_jointlySmooth {D : Set ℝ} (hW : JointlySmoothField W D)
    {K : Set M} (hK : IsCompact K) (hKs : K ⊆ (chartAt H x₀).source)
    (hsupp : ∀ t ∈ D, Function.support (W t) ⊆ K) :
    ContDiffOn ℝ ∞ (Function.uncurry (localizedVelocity e x₀ W)) (D ×ˢ univ) := by
  let c := euclideanChart (I := I) e x₀
  have hKs' : K ⊆ c.source := by simpa [c] using hKs
  have himg : IsCompact (c '' K) := hK.image_of_continuousOn (c.continuousOn.mono hKs')
  intro p hp
  by_cases hz : p.2 ∈ c.target
  · have hlocal : D ×ˢ c.target ∈ 𝓝[D ×ˢ univ] p := by
      filter_upwards [self_mem_nhdsWithin,
        continuousWithinAt_snd (c.open_target.mem_nhds hz)] with q hq hqt
      exact ⟨hq.1, hqt⟩
    apply ((fieldInChart_jointlySmooth e x₀ W hW p ⟨hp.1, hz⟩).mono_of_mem_nhdsWithin hlocal).congr_of_eventuallyEq_of_mem _ hp
    filter_upwards [continuousWithinAt_snd (c.open_target.mem_nhds hz)] with q hq
    exact localizedVelocity_of_mem e x₀ W q.1 hq
  · have hzK : p.2 ∉ c '' K := by
      rintro ⟨x, hx, heq⟩
      exact hz (heq ▸ c.map_source (hKs' hx))
    apply (contDiffWithinAt_const (c := (0 : Sys.Rn d))).congr_of_eventuallyEq_of_mem _ hp
    filter_upwards [continuousWithinAt_snd (himg.isClosed.isOpen_compl.mem_nhds hzK),
      self_mem_nhdsWithin] with q hq hqD
    exact Function.notMem_support.mp (fun h => hq
      (localizedVelocity_support e x₀ W hKs hsupp hqD.1 h))

lemma euclideanChart_mfderiv_apply {y : M} (hy : y ∈ (chartAt H x₀).source)
    (v : TangentSpace I y) :
    mfderiv I 𝓘(ℝ, Sys.Rn d) (euclideanChart (I := I) e x₀) y v =
      e ((trivializationAt E (TangentSpace I) x₀) ⟨y, v⟩).2 := by
  have hchain := mfderiv_comp (I := I) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, Sys.Rn d)) y
    e.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
    (mdifferentiableAt_extChartAt (I := I) hy)
  have he : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Sys.Rn d) e (extChartAt I x₀ y) = e.toContinuousLinearMap := by
    rw [mfderiv_eq_fderiv]
    exact e.hasFDerivAt.fderiv
  change mfderiv I 𝓘(ℝ, Sys.Rn d) (euclideanChart (I := I) e x₀) y = _ at hchain
  rw [hchain, he]
  change e (mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) y v) = _
  rw [← TangentBundle.continuousLinearMapAt_trivializationAt (I := I) hy]
  exact congrArg e (Trivialization.continuousLinearMapAt_apply_of_mem ℝ _
    (mem_baseSet_of_mem_chart (I := I) hy) v)

lemma inverseChart_fieldInChart (t : ℝ) {z : Sys.Rn d}
    (hz : z ∈ (euclideanChart (I := I) e x₀).target) :
    mfderiv 𝓘(ℝ, Sys.Rn d) I (euclideanChart (I := I) e x₀).symm z
      (fieldInChart e x₀ W t z) = W t ((euclideanChart (I := I) e x₀).symm z) := by
  let c := euclideanChart (I := I) e x₀
  have hy : c.symm z ∈ c.source := c.map_target hz
  have hy' : c.symm z ∈ (chartAt H x₀).source := by simpa [c] using hy
  have hv : fieldInChart e x₀ W t z =
      mfderiv I 𝓘(ℝ, Sys.Rn d) c (c.symm z) (W t (c.symm z)) := by
    rw [euclideanChart_mfderiv_apply e x₀ hy']
    rfl
  have h := chart_mfderiv_leftInverse c
    (fun y hy => euclideanChart_contMDiffAt e x₀ hy)
    (fun y hy => euclideanChart_symm_contMDiffAt e x₀ hy) hy (W t (c.symm z))
  change mfderiv 𝓘(ℝ, Sys.Rn d) I c.symm z (fieldInChart e x₀ W t z) = _
  rw [hv]
  let dc : Sys.Rn d → Sys.Rn d →L[ℝ] E := fun z => mfderiv 𝓘(ℝ, Sys.Rn d) I c.symm z
  change dc (c (c.symm z)) (mfderiv I 𝓘(ℝ, Sys.Rn d) c (c.symm z) (W t (c.symm z))) = _ at h
  rw [c.right_inv hz] at h
  exact h

end ChartFlow
end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
