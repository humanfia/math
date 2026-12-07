import Submission.P2M.Context_1a5487a15b2b4583a325ac02a184601d
import Mathlib.Topology.Covering.Quotient
import Mathlib.Tactic
                                         
                     

open Topology Filter

theorem _root_.P2M_Sol_acd66c94866a41958c476532a0aaf6f1.solution {X Y G : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [AddGroup G] [AddAction G X] (f : X → Y)
    (hf : IsAddQuotientCoveringMap f G)
    (e : OpenPartialHomeomorph Y X) (he : (e.symm : X → Y) = f)
    (x : X) (hx : f x ∈ e.source) :
    ∃ g : G, e (f x) = g +ᵥ x ∧
      (fun z => e (f z)) =ᶠ[𝓝 x] (fun z => g +ᵥ z) := by
  haveI : ContinuousConstVAdd G X := hf.toContinuousConstVAdd
  -- Equality under the quotient projection identifies one translating group element.
  have hfx : f (e (f x)) = f x := by
    simpa only [he] using e.left_inv hx
  obtain ⟨g, hg⟩ := hf.apply_eq_iff_mem_orbit.mp hfx
  change g +ᵥ x = e (f x) at hg
  refine ⟨g, hg.symm, ?_⟩
  -- The chosen translate remains in the open sheet on a neighborhood of x.
  have ht : e.target ∈ 𝓝 (g +ᵥ x) := by
    rw [hg]
    exact e.open_target.mem_nhds (e.map_source hx)
  filter_upwards [(continuous_const_vadd g).continuousAt ht] with z hz
  have hz' := e.right_inv hz
  rw [he, hf.map_vadd] at hz'
  exact hz'

