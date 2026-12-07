import Submission.P2M.Context_cc4738b9f5274d15a3cb5d71f889765a
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Separation.Hausdorff
                                        
                                            

open Set Function

theorem _root_.P2M_Sol_da412d3947384cad98b2f218abd934ca.solution {I X Y : Type*} [Finite I]
    [TopologicalSpace X] [PreconnectedSpace X] [Nonempty X]
    [TopologicalSpace Y] [T2Space Y]
    (f : X → Y) (g : I → X → Y)
    (hf : Continuous f) (hg : ∀ i, Continuous (g i))
    (hsep : ∀ i j, g i = g j ∨ ∀ x, g i x ≠ g j x)
    (hmem : ∀ x, ∃ i, f x = g i x) :
    ∃ i, f = g i := by
  classical
  let x₀ : X := Classical.choice inferInstance
  obtain ⟨i, hi⟩ := hmem x₀
  let S : Set X := {x | f x = g i x}
  have hSc : IsClosed S := isClosed_eq hf (hg i)
  have hcompl : Sᶜ = ⋃ j : {j : I // g j ≠ g i}, {x | f x = g j.val x} := by
    ext x
    simp only [mem_compl_iff, mem_iUnion, mem_ofPred_eq]
    constructor
    · intro hx
      obtain ⟨j, hj⟩ := hmem x
      refine ⟨⟨j, ?_⟩, hj⟩
      intro heq
      exact hx (hj.trans (congrFun heq x))
    · rintro ⟨j, hj⟩ hx
      exact ((hsep j.val i).resolve_left j.property x) (hj.symm.trans hx)
  have hSo : IsOpen S := by
    rw [← isClosed_compl_iff, hcompl]
    exact isClosed_iUnion_of_finite (fun j => isClosed_eq hf (hg j.val))
  have hSu : S = univ := (show IsClopen S from ⟨hSc, hSo⟩).eq_univ ⟨x₀, hi⟩
  refine ⟨i, funext fun x => ?_⟩
  have hx : x ∈ S := by rw [hSu]; trivial
  exact hx

