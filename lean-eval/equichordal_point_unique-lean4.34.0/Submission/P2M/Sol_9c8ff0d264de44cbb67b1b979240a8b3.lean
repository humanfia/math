import Submission.P2M.Context_454dd0eeba60402194629f0669cc1c2e
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import Mathlib.Topology.DiscreteSubset
                                              
                                     
                                                        
                                      

open Topology Filter Set

theorem _root_.P2M_Sol_9c8ff0d264de44cbb67b1b979240a8b3.solution {X Y E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : X → Y) (s : X → OpenPartialHomeomorph ℂ X)
    (hs : ∀ x, x ∈ (s x).target) (k : X → Y → E)
    (han : ∀ x, AnalyticAt ℂ (fun z => k x (f (s x z))) ((s x).symm x))
    (hnon : ∀ x, ¬ ∀ᶠ z in 𝓝 ((s x).symm x), k x (f (s x z)) = k x (f x)) :
    ∀ y : Y, IsDiscrete (f ⁻¹' {y}) := by
  intro y
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro x hx
  have hfx : f x = y := hx
  let e := s x
  have he : x ∈ e.target := hs x
  have hne := ((han x).eventually_eq_or_eventually_ne analyticAt_const).resolve_left (hnon x)
  have hev : ∀ᶠ z in 𝓝 (e.symm x), z ∈ e.source ∧
      (f (e z) = f x → z = e.symm x) := by
    filter_upwards [e.open_source.mem_nhds (e.map_target he),
      eventually_nhdsWithin_iff.mp hne] with z hz hn
    refine ⟨hz, fun hfz => ?_⟩
    by_contra hza
    exact hn hza (congrArg (k x) hfz)
  obtain ⟨U, hUsub, hU, hxU⟩ := mem_nhds_iff.mp hev
  refine ⟨e '' U, e.isOpen_image_of_subset_source hU (fun z hz => (hUsub hz).1), ?_⟩
  ext p
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hfy⟩
    have hzx := (hUsub hz).2 ((show f (e z) = y from hfy).trans hfx.symm)
    simpa only [mem_singleton_iff, hzx, e.right_inv he]
  · intro hp
    have hpx : p = x := hp
    subst p
    exact ⟨⟨e.symm x, hxU, e.right_inv he⟩, hx⟩

