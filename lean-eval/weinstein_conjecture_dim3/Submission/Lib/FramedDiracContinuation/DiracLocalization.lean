-- Adapted from: here:o008
import Submission.Lib.FramedDiracContinuation.DiracOperators

/-! # Localization of smooth spinors and scalar functions -/

noncomputable section

namespace Submission.Lib.FramedDiracContinuation

open Set Filter Function
open scoped Manifold ContDiff Topology

variable {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [CompactSpace M] [T2Space M] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A smooth cutoff which is one near a closed set and has closed support in the given open set. -/
theorem local_cutoff (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] {K U : Set M}
    (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ b : C^∞⟮I,M;ℝ⟯, (∀ᶠ x in 𝓝ˢ K, b x = 1) ∧ tsupport ⇑b ⊆ U ∧ ∀ x, b x ∈ Icc 0 1 := by
  obtain ⟨b,h0,h1,hb⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed I hU.isClosed_compl hK
    (disjoint_compl_left_iff_subset.mpr hKU) (n := (⊤ : ENat))
  refine ⟨b,h1,fun x hx => ?_,hb⟩
  by_contra h
  exact (notMem_tsupport_iff_eventuallyEq.mpr (h0.filter_mono (nhds_le_nhdsSet h))) hx

/-- Extend a field smooth on `U` to a global smooth field agreeing with it
near `K`. This works for spinors and for the defining function of a chart ball. -/
theorem extend_near {K U : Set M} (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U)
    (v : M → V) (hv : ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ,V) ∞ v x) :
    ∃ w : C^∞⟮I,M;𝓘(ℝ,V),V⟯, (⇑w =ᶠ[𝓝ˢ K] v) ∧ tsupport ⇑w ⊆ U := by
  obtain ⟨b,h1,hb,_⟩ := local_cutoff I hK hU hKU
  let w (x : M) := b x • v x
  have hz (x : M) (hx : x ∉ tsupport ⇑b) : w =ᶠ[𝓝 x] 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    change b y = 0 at hy
    simp [w,hy]
  have hs : ContMDiff I 𝓘(ℝ,V) ∞ w := by
    intro x
    by_cases h : x ∈ U
    · exact (b.contMDiff x).smul (hv x h)
    · exact contMDiffAt_const.congr_of_eventuallyEq (hz x (fun hi => h (hb hi)))
  refine ⟨⟨w,hs⟩,?_,fun x hx => ?_⟩
  · filter_upwards [h1] with x hx
    change b x • v x = v x
    rw [hx,one_smul]
  · exact hb (by by_contra h; exact (notMem_tsupport_iff_eventuallyEq.mpr (hz x h)) hx)

end Submission.Lib.FramedDiracContinuation
