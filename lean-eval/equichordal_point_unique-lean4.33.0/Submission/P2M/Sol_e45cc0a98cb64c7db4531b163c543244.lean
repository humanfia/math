import Submission.P2M.Context_25dcb381de98429785eed77aff2f64d9
import Submission.Theorems.Thm_Geometry_Equichordal_analyticAt_of_comp_nonconstant
import Mathlib.Topology.OpenPartialHomeomorph.Continuity
                                                                       
                                                        

open Geometry.Equichordal Topology Filter Set

theorem _root_.P2M_Sol_e45cc0a98cb64c7db4531b163c543244.solution {M E : Type*} [TopologicalSpace M]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (A : OpenPartialHomeomorph ℂ M) (f : ℂ → M) (g : M → E) (a : ℂ)
    (ha : f a ∈ A.target)
    (hopen : Filter.map f (𝓝 a) = 𝓝 (f a))
    (hparam : AnalyticAt ℂ (A.symm ∘ f) a)
    (hcomp : AnalyticAt ℂ (g ∘ f) a) :
    AnalyticAt ℂ (g ∘ A) (A.symm (f a)) := by
  let h : ℂ → ℂ := A.symm ∘ f
  have hmap : Filter.map h (𝓝 a) = 𝓝 (h a) := by
    rw [show h = A.symm ∘ f from rfl, ← Filter.map_map, hopen,
      A.symm.map_nhds_eq ha]
    rfl
  have hnon : ¬ ∀ᶠ z in 𝓝 a, h z = h a := by
    intro heq
    have hn : 𝓝 (h a) = pure (h a) := by
      rw [← hmap, Filter.map_congr heq, Filter.map_const]
    exact not_isOpen_singleton (h a) ((isOpen_singleton_iff_nhds_eq_pure _).mpr hn)
  have heq : (g ∘ f) =ᶠ[𝓝 a] (g ∘ A) ∘ h := by
    have hf : ContinuousAt f a := hopen.le
    filter_upwards [hf.preimage_mem_nhds (A.open_target.mem_nhds ha)] with z hz
    simp only [h, Function.comp_apply, A.right_inv hz]
  exact analyticAt_of_comp_nonconstant h (g ∘ A) a hparam hnon (hcomp.congr heq)

