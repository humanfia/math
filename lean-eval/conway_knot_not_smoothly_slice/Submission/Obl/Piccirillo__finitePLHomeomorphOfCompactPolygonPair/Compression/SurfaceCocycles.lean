-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/SurfaceCocycles.lean.
import Mathlib

/-! Two-sheeted covers associated to mod-two transition functions. A section
reads off a constant sheet over each connected member of the open cover. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open Set Topology

/-- Each covering with precisely two points over every point has a section. -/
def DoubleCoversSplit (X : Type) [TopologicalSpace X] : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] (p : Y → X), IsCoveringMap p →
    (∀ x, Nat.card ↥(p ⁻¹' {x}) = 2) →
    ∃ s : X → Y, Continuous s ∧ ∀ x, p (s x) = x

theorem coboundary_of_split_covers {X ι : Type} [TopologicalSpace X]
    (split : DoubleCoversSplit X) (U : ι → Set X) (op : ∀ i, IsOpen (U i))
    (conn : ∀ i, IsPreconnected (U i)) (cover : ∀ x, ∃ i, x ∈ U i)
    (ε : ι → ι → ZMod 2) (diag : ∀ i, ε i i = 0)
    (triangle : ∀ i j k, (U i ∩ U j ∩ U k).Nonempty → ε i j + ε j k = ε i k) :
    ∃ c : ι → ZMod 2, ∀ i j, (U i ∩ U j).Nonempty → c j = c i + ε i j := by
  classical
  let Z : FiberBundleCore ι X (ZMod 2) := {
    baseSet := U
    isOpen_baseSet := op
    indexAt := fun x => (cover x).choose
    mem_baseSet_at := fun x => (cover x).choose_spec
    coordChange := fun i j _ a => a + ε i j
    coordChange_self := fun i _ _ a => by rw [diag, add_zero]
    continuousOn_coordChange := fun i j =>
      ((continuous_of_discreteTopology (f := fun a : ZMod 2 => a + ε i j)).comp
        continuous_snd).continuousOn
    coordChange_comp := fun i j k x hx a => by
      rw [add_assoc, triangle i j k ⟨x, hx⟩] }
  have two (x : X) : Nat.card ↥(Z.proj ⁻¹' {x}) = 2 := by
    rw [Nat.card_congr ((Z.localTrivAt x).preimageSingletonHomeomorph
      (Z.mem_localTrivAt_baseSet x)).toEquiv]
    exact Nat.card_zmod 2
  obtain ⟨s, cs, commutes⟩ := split Z.TotalSpace Z.proj
    (FiberBundle.isCoveringMap (F := ZMod 2) (E := Z.Fiber)) two
  let label (i : ι) (x : X) : ZMod 2 := ((Z.localTriv i) (s x)).2
  have continuousLabel (i : ι) : ContinuousOn (label i) (U i) := by
    apply ContinuousOn.snd
    apply (Z.localTriv i).continuousOn.comp cs.continuousOn
    intro x hx
    change Z.proj (s x) ∈ U i
    rwa [commutes]
  have constantLabel (i : ι) : ∃ a : ZMod 2, ∀ x ∈ U i, label i x = a := by
    rcases (U i).eq_empty_or_nonempty with he | ⟨x, hx⟩
    · exact ⟨0, by simp [he]⟩
    · exact ⟨label i x, fun y hy => (conn i).constant (continuousLabel i) hy hx⟩
  choose c hc using constantLabel
  refine ⟨c, fun i j ⟨x, hi, hj⟩ => ?_⟩
  rw [← hc _ _ hj, ← hc _ _ hi]
  let k := Z.indexAt (s x).1
  have hk : x ∈ U k := commutes x ▸ Z.mem_baseSet_at (s x).1
  let a : ZMod 2 := (s x).2
  change a + ε k j = a + ε k i + ε i j
  rw [add_assoc, triangle k i j ⟨x, ⟨hk, hi⟩, hj⟩]

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
