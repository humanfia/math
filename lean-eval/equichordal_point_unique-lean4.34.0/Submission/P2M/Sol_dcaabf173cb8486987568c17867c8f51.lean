import Submission.P2M.Context_57861aeb73a342149d3c35ecfade1c47
import Mathlib.Order.DirectedInverseSystem
import Mathlib.Topology.Constructions
import Mathlib.Topology.ContinuousMap.Basic
                                          
                                     
                                           

open Set Topology

theorem _root_.P2M_Sol_dcaabf173cb8486987568c17867c8f51.solution {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
    (X : ι → Type*) [∀ i, TopologicalSpace (X i)]
    (f : ∀ i j, i ≤ j → C(X i, X j)) [DirectedSystem X (f · · ·)]
    (hf : ∀ i j h, IsOpenEmbedding (f i j h)) :
    ∀ i, IsOpenEmbedding (fun x : X i => (⟦⟨i, x⟩⟧ : DirectLimit X f)) := by
  intro i
  let q : ∀ j, X j → DirectLimit X f := fun j x => ⟦⟨j, x⟩⟧
  have hpre (j : ι) (U : Set (X i)) :
      q j ⁻¹' (q i '' U) =
        ⋃ (k : ι) (hi : i ≤ k) (hj : j ≤ k), f j k hj ⁻¹' (f i k hi '' U) := by
    ext y
    constructor
    · rintro ⟨x, hx, heq⟩
      obtain ⟨k, hi, hj, hxy⟩ := Quotient.eq.mp heq
      exact mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hi, mem_iUnion.mpr ⟨hj, x, hx, hxy⟩⟩⟩
    · intro hy
      rcases mem_iUnion.mp hy with ⟨k, hy⟩
      rcases mem_iUnion.mp hy with ⟨hi, hy⟩
      rcases mem_iUnion.mp hy with ⟨hj, x, hx, hxy⟩
      exact ⟨x, hx, Quotient.sound ⟨k, hi, hj, hxy⟩⟩
  have hopen : IsOpenMap (q i) := by
    intro U hU
    change IsOpen ((Quotient.mk (DirectLimit.setoid f)) ⁻¹' (q i '' U))
    apply isOpen_sigma_iff.mpr
    intro j
    change IsOpen (q j ⁻¹' (q i '' U))
    rw [hpre]
    exact isOpen_iUnion fun k => isOpen_iUnion fun hi => isOpen_iUnion fun hj =>
      (hf j k hj).continuous.isOpen_preimage _ ((hf i k hi).isOpenMap U hU)
  exact IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_quotient_mk'.comp continuous_sigmaMk)
    (DirectLimit.mk_injective f (fun i j h => (hf i j h).injective) i) hopen

