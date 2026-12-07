-- Adapted from this LOT tree, o022/x0272 at 891cb6e, Submission/Lib/TriangulatedSurfaceSpheres/CoverCocycles.lean.
-- Adapted from: here:o022
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.PlaneFacts

open Submission.Lib.LiftedPolyhedra Submission.Lib.LiftedPolyhedra.MarkedWeights

open Set Function

open Submission.Lib
namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres

/-- Constant binary transition functions on a preconnected open cover are
vertex differences whenever every double cover of its base admits a section. -/
theorem cover_cocycle_is_difference {X : Type} [TopologicalSpace X] {ι : Type}
    (split : DoubleCoverSections X) (U : ι → Set X) (op : ∀ i, IsOpen (U i))
    (pre : ∀ i, IsPreconnected (U i)) (cover : ∀ x, ∃ i, x ∈ U i)
    (a : ι → ι → ZMod 2) (zero : ∀ i, (U i).Nonempty → a i i = 0)
    (add : ∀ i j k, (U i ∩ U j ∩ U k).Nonempty → a i j + a j k = a i k) :
    ∃ b : ι → ZMod 2, ∀ i j, (U i ∩ U j).Nonempty → b i + a i j = b j := by
  classical
  choose atIndex atMem using cover
  let Z : FiberBundleCore ι X (ZMod 2) := {
    baseSet := U
    isOpen_baseSet := op
    indexAt := atIndex
    mem_baseSet_at := atMem
    coordChange := fun i j _ t => t + a i j
    coordChange_self := fun i x hx t => by rw [zero i ⟨x,hx⟩,add_zero]
    continuousOn_coordChange := fun i j => ((continuous_of_discreteTopology (f := fun t : ZMod 2 => t + a i j)).comp continuous_snd).continuousOn
    coordChange_comp := fun i j k x hx t => by rw [add_assoc,add i j k ⟨x,hx⟩] }
  have chart (x : X) : x ∈ (Z.localTriv (atIndex x)).baseSet := atMem x
  have coverZ : IsCoveringMap Z.proj := IsFiberBundle.isCoveringMap (fun x => ⟨_,chart x⟩)
  have two (x : X) : Nat.card (Z.proj ⁻¹' {x}) = 2 := by
    rw [Nat.card_congr ((Z.localTriv (atIndex x)).preimageSingletonHomeomorph (chart x)).toEquiv,
      Nat.card_eq_fintype_card,ZMod.card]
  obtain ⟨s,cs,sec⟩ := split Z.TotalSpace Z.proj coverZ two
  let val (i : ι) (x : X) := (Z.localTriv i (s x)).2
  have cval (i : ι) : ContinuousOn (val i) (U i) := continuous_snd.comp_continuousOn
    ((Z.localTriv i).continuousOn.comp cs.continuousOn (fun x hx => (Z.mem_localTriv_source i _).mpr
      (show Z.proj (s x) ∈ U i from (sec x).symm ▸ hx)))
  have const (i : ι) : ∃ b : ZMod 2, ∀ x ∈ U i, val i x = b := by
    by_cases h : (U i).Nonempty
    · obtain ⟨x,hx⟩ := h
      exact ⟨val i x,fun y hy => (pre i).constant (cval i) hy hx⟩
    · exact ⟨0,fun x hx => (h ⟨x,hx⟩).elim⟩
  choose b value using const
  refine ⟨b,fun i j ⟨x,hi,hj⟩ => ?_⟩
  rw [← value i x hi,← value j x hj]
  let t : ZMod 2 := (s x).2
  change (t + a (atIndex (Z.proj (s x))) i) + a i j = t + a (atIndex (Z.proj (s x))) j
  rw [add_assoc,sec x,add _ _ _ ⟨x,⟨atMem x,hi⟩,hj⟩]

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres
