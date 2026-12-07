import Submission.P2M.Sol_3e0d46ad9b534d8ca0c095615e96ef9c
import Mathlib.Order.DirectedInverseSystem
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Constructions
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Data.Set.Card

open Set Topology Function
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.directLimit_map_stage_preimages_fibers {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
    (X Y : ι → Type*) [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (Y i)]
    (f : ∀ i j, i ≤ j → C(X i, X j)) [DirectedSystem X (f · · ·)]
    (g : ∀ i j, i ≤ j → C(Y i, Y j)) [DirectedSystem Y (g · · ·)]
    (hf : ∀ i j h, IsOpenEmbedding (f i j h))
    (p : ∀ i, X i → Y i)
    (hcomm : ∀ i j h x, g i j h (p i x) = p j (f i j h x))
    (hpull : ∀ i j h (x : Y i) (y : X j),
      p j y = g i j h x → ∃ z : X i, p i z = x ∧ f i j h z = y) :
    let P := DirectLimit.map f g p hcomm
    (∀ i (S : Set (Y i)),
      P ⁻¹' ((fun y : Y i => (⟦⟨i, y⟩⟧ : DirectLimit Y g)) '' S) =
      (fun x : X i => (⟦⟨i, x⟩⟧ : DirectLimit X f)) '' (p i ⁻¹' S)) ∧
    (∀ i (y : Y i),
      ∃ e : {x : X i // p i x = y} ≃ₜ
        {x : DirectLimit X f // P x = ⟦⟨i, y⟩⟧},
        ∀ x, (e x).val = (⟦⟨i, x.val⟩⟧ : DirectLimit X f)) ∧
    (∀ i (y : Y i), (P ⁻¹' {(⟦⟨i, y⟩⟧ : DirectLimit Y g)}).ncard =
      (p i ⁻¹' {y}).ncard) := by
  first
    | (revert ι X Y f g hf p hcomm hpull; exact @_root_.P2M_Sol_3e0d46ad9b534d8ca0c095615e96ef9c.solution)
    | (revert ι X Y f g hf p hcomm hpull; exact no_implicit_lambda% _root_.P2M_Sol_3e0d46ad9b534d8ca0c095615e96ef9c.solution)
    | (revert ι X Y f g hf p hcomm hpull; exact _root_.P2M_Sol_3e0d46ad9b534d8ca0c095615e96ef9c.solution)
    | (apply _root_.P2M_Sol_3e0d46ad9b534d8ca0c095615e96ef9c.solution <;> assumption)
    | exact _root_.P2M_Sol_3e0d46ad9b534d8ca0c095615e96ef9c.solution
    | (intros; apply _root_.P2M_Sol_3e0d46ad9b534d8ca0c095615e96ef9c.solution <;> assumption)
