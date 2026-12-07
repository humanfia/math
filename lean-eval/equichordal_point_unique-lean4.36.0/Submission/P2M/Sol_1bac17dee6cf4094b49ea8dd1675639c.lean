import Submission.P2M.Context_39c952a43cc94af58acce90ec435c67e
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic
                                                       
                     

open Topology Filter Metric Set

theorem _root_.P2M_Sol_1bac17dee6cf4094b49ea8dd1675639c.solution {E : Type*} [TopologicalSpace E]
    (C : Set E) (p : E) (hp : p ∈ C)
    (hcircle : Nonempty (C ≃ₜ Circle)) :
    ∃ q : ℝ → E, Continuous q ∧ q 0 = p ∧
      Filter.map q (𝓝 0) = 𝓝[C] p ∧
      ∃ U ∈ 𝓝 (0 : ℝ), Set.InjOn q U := by
  let e : C ≃ₜ Circle := Classical.choice hcircle
  let pc : C := ⟨p, hp⟩
  let ζ : Circle := e pc
  let rot : Circle ≃ₜ Circle := Homeomorph.mulLeft ζ
  let qC : ℝ → C := fun t ↦ e.symm (rot (Circle.exp t))
  let q : ℝ → E := fun t ↦ (qC t : E)
  have hqCont : Continuous q := by
    exact continuous_subtype_val.comp
      (e.symm.continuous.comp (rot.continuous.comp Circle.exp.continuous))
  have hq0 : q 0 = p := by
    change (e.symm (rot (Circle.exp 0)) : C).1 = p
    simp [rot, ζ, pc]
  have hqMap : Filter.map q (𝓝 0) = 𝓝[C] p := by
    calc
      Filter.map q (𝓝 0) =
          Filter.map ((↑) : C → E)
            (Filter.map e.symm
              (Filter.map rot (Filter.map Circle.exp (𝓝 0)))) := by
            simp only [q, qC, Filter.map_map, Function.comp_def]
      _ = Filter.map ((↑) : C → E)
            (Filter.map e.symm (Filter.map rot (𝓝 (1 : Circle)))) := by
          rw [isLocalHomeomorph_circleExp.map_nhds_eq]
          simp
      _ = Filter.map ((↑) : C → E)
            (Filter.map e.symm (𝓝 ζ)) := by
          rw [rot.map_nhds_eq]
          simp [rot]
      _ = Filter.map ((↑) : C → E) (𝓝 pc) := by
          rw [e.symm.map_nhds_eq]
          simp [ζ, pc]
      _ = 𝓝[C] p := by
          simpa [pc] using map_nhds_subtype_val pc
  have hqInj : ∃ U ∈ 𝓝 (0 : ℝ), Set.InjOn q U := by
    obtain ⟨U, hUopen, h0U, hUinj⟩ :=
      isLocalHomeomorph_circleExp.isLocallyInjective 0
    refine ⟨U, hUopen.mem_nhds h0U, ?_⟩
    intro s hs t ht hst
    apply hUinj hs ht
    apply rot.injective
    apply e.symm.injective
    apply Subtype.ext
    exact hst
  exact ⟨q, hqCont, hq0, hqMap, hqInj⟩


