import Submission.P2M.Sol_601f782fdacd421ba8d9afb6b87746e9
import Mathlib.Order.DirectedInverseSystem
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Constructions
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Data.Set.Card
import Mathlib.Topology.Maps.Proper.Basic

open Set Topology Function
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.directLimit_map_proper {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
    (X Y : ι → Type*) [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (Y i)]
    (f : ∀ i j, i ≤ j → C(X i, X j)) [DirectedSystem X (f · · ·)]
    (g : ∀ i j, i ≤ j → C(Y i, Y j)) [DirectedSystem Y (g · · ·)]
    (hf : ∀ i j h, IsOpenEmbedding (f i j h))
    (p : ∀ i, X i → Y i) (hp : ∀ i, IsProperMap (p i))
    (hcomm : ∀ i j h x, g i j h (p i x) = p j (f i j h x))
    (hpull : ∀ i j h (x : Y i) (y : X j),
      p j y = g i j h x → ∃ z : X i, p i z = x ∧ f i j h z = y) :
    let P := DirectLimit.map f g p hcomm
    IsProperMap P ∧
    (IsOpenMap P ↔ ∀ i, IsOpenMap (p i)) ∧
    (Surjective P ↔ ∀ i, Surjective (p i)) ∧
    ((∀ y, (P ⁻¹' {y}).Finite) ↔ ∀ i y, (p i ⁻¹' {y}).Finite) ∧
    (∀ i (S : Set (Y i)),
      P ⁻¹' ((fun y : Y i => (⟦⟨i, y⟩⟧ : DirectLimit Y g)) '' S) =
      (fun x : X i => (⟦⟨i, x⟩⟧ : DirectLimit X f)) '' (p i ⁻¹' S)) ∧
    (∀ i (y : Y i), (P ⁻¹' {(⟦⟨i, y⟩⟧ : DirectLimit Y g)}).ncard =
      (p i ⁻¹' {y}).ncard) := by
  first
    | (revert ι X Y f g hf p hp hcomm hpull; exact @_root_.P2M_Sol_601f782fdacd421ba8d9afb6b87746e9.solution)
    | (revert ι X Y f g hf p hp hcomm hpull; exact no_implicit_lambda% _root_.P2M_Sol_601f782fdacd421ba8d9afb6b87746e9.solution)
    | (revert ι X Y f g hf p hp hcomm hpull; exact _root_.P2M_Sol_601f782fdacd421ba8d9afb6b87746e9.solution)
    | (apply _root_.P2M_Sol_601f782fdacd421ba8d9afb6b87746e9.solution <;> assumption)
    | exact _root_.P2M_Sol_601f782fdacd421ba8d9afb6b87746e9.solution
    | (intros; apply _root_.P2M_Sol_601f782fdacd421ba8d9afb6b87746e9.solution <;> assumption)
