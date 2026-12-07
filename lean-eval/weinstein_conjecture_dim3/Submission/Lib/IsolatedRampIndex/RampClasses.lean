-- Adapted from: here:o060
import Submission.Lib.IsolatedRampIndex.MovingJoin
import Submission.Lib.IsolatedRampIndex.RampMinmax

/-! # Transport of relative classes over a path-connected family -/

noncomputable section

namespace Submission.Lib.IsolatedRampIndex.FiniteIsolation.Segments

open Set Topology ExitQuotient
open Submission.Lib.ModTwoSingularChains Submission.Lib.RelativeModTwoChains
open Submission.Lib.ModTwoRectangleHomology.ReducedChains (induced_id)
open Submission.Lib.ModTwoCompactSupports (map_carried)

variable {X A : Type*} [TopologicalSpace X] [TopologicalSpace A]
  {φ : A → Flow ℝ X} {N : Set X} {T L : ℝ}
  (C : Segments φ N T L) (hT : 0 ≤ T) (hN : IsClosed N)

theorem preserves_exit (p q : A) : MapsTo (C.map hT hN p q) (live (φ p) N T)ᶜ (live (φ q) N T)ᶜ := by
  intro _ hv
  obtain rfl : _ = point _ := Classical.not_not.mp hv
  exact not_not.mpr rfl

theorem preserves_cycles (p q : A) {k : ℕ} {z : Chains (PointedIndex (φ p) N T) (k+1)}
    (hz : bd _ k z ∈ carried (live (φ p) N T)ᶜ k) :
    bd _ k (inducedChain (C.map hT hN p q) (k+1) z) ∈ carried (live (φ q) N T)ᶜ k := by
  rw [← inducedChain_boundary]
  exact map_carried _ (C.preserves_exit hT hN p q) hz

omit [TopologicalSpace A] in
private theorem transport {p q : A} (S : Segment unitInterval (φ p) (φ q) N T)
    {f g : C(PointedIndex (φ p) N T, PointedIndex (φ q) N T)}
    (hf : S.mapAt hT hN 0 = f) (hg : S.mapAt hT hN 1 = g)
    {k : ℕ} {z : Chains (PointedIndex (φ p) N T) (k+1)}
    (hz : bd _ k z ∈ carried (live (φ p) N T)ᶜ k)
    {w : Chains (PointedIndex (φ q) N T) (k+1)}
    (hw : inducedChain f (k+1) z - w ∈ relBoundaries (live (φ q) N T) (k+1)) :
    inducedChain g (k+1) z - w ∈ relBoundaries (live (φ q) N T) (k+1) := by
  subst f g
  apply Prism.transport_class (S.homotopy hT hN) _ hz hw
  intro _ _ hv
  obtain rfl : _ = point _ := Classical.not_not.mp hv
  exact not_not.mpr rfl

/-- The constant-parameter leg acts as the identity on relative homology. -/
theorem diagonal_class (p : A) {k : ℕ} {z : Chains (PointedIndex (φ p) N T) (k+1)}
    (hz : bd _ k z ∈ carried (live (φ p) N T)ᶜ k) :
    inducedChain (C.map hT hN p p) (k+1) z - z ∈ relBoundaries (live (φ p) N T) (k+1) := by
  have hL : 0 ≤ L := C.length_eq p p ▸ (C.leg p p).nonneg ()
  let len : C(unitInterval,ℝ) := ⟨fun t => (t:ℝ)*L,by fun_prop⟩
  let S := Segment.autonomous (φ p) len (fun t => mul_nonneg t.property.1 hL) (C.isolates_midpoint p)
  have zero : S.mapAt hT hN 0 = ContinuousMap.id _ :=
    S.mapAt_zero_length hT hN 0 (by change (0:ℝ)*L = 0; ring)
  have one : S.mapAt hT hN 1 = C.map hT hN p p := by
    apply Segment.mapAt_congr
    · change (1:ℝ)*L = (C.leg p p).length ()
      rw [one_mul,C.length_eq]
    · intro x t _
      exact (C.diagonal p t x).symm
  exact transport hT hN S zero one hz (by simp [Submission.Lib.ModTwoRectangleHomology.ReducedChains.induced_id])

variable [PathConnectedSpace A] (hL : T ≤ L)
include hL

/-- Sliding the intermediate parameter along a path from p to q proves the
composition law on a class. Isolation of individual legs suffices throughout
the homotopy with the intermediate flow varying. -/
theorem compose_class (p q r : A) {k : ℕ} {z : Chains (PointedIndex (φ p) N T) (k+1)}
    (hz : bd _ k z ∈ carried (live (φ p) N T)ᶜ k) :
    inducedChain (C.map hT hN q r) (k+1) (inducedChain (C.map hT hN p q) (k+1) z) -
      inducedChain (C.map hT hN p r) (k+1) z ∈ relBoundaries (live (φ r) N T) (k+1) := by
  let m := PathConnectedSpace.somePath p q
  let S := C.join hT hL p r m.toContinuousMap
  have start : S.mapAt hT hN 0 = (C.map hT hN p r).comp (C.map hT hN p p) := by
    exact (C.join_map hT hL p r m.toContinuousMap hN 0).trans
      (congrArg (fun s => (C.map hT hN s r).comp (C.map hT hN p s)) m.source)
  have finish : S.mapAt hT hN 1 = (C.map hT hN q r).comp (C.map hT hN p q) := by
    exact (C.join_map hT hL p r m.toContinuousMap hN 1).trans
      (congrArg (fun s => (C.map hT hN s r).comp (C.map hT hN p s)) m.target)
  have hd := RelativeMinmax.map_relBoundaries _ (C.preserves_exit hT hN p r)
    (C.diagonal_class hT hN p hz)
  rw [map_sub] at hd
  have hs : inducedChain ((C.map hT hN p r).comp (C.map hT hN p p)) (k+1) z -
      inducedChain (C.map hT hN p r) (k+1) z ∈ relBoundaries (live (φ r) N T) (k+1) := by
    simpa only [inducedChain_comp,LinearMap.comp_apply] using hd
  simpa only [inducedChain_comp,LinearMap.comp_apply] using transport hT hN S start finish hz hs

/-- A transported nonboundary remains nonzero. Its reverse continuation
would otherwise make the reference class a boundary. -/
theorem reflects_boundaries (p q : A) {k : ℕ} {z : Chains (PointedIndex (φ p) N T) (k+1)}
    (hz : bd _ k z ∈ carried (live (φ p) N T)ᶜ k)
    (himage : inducedChain (C.map hT hN p q) (k+1) z ∈ relBoundaries (live (φ q) N T) (k+1)) :
    z ∈ relBoundaries (live (φ p) N T) (k+1) := by
  have back := RelativeMinmax.map_relBoundaries _ (C.preserves_exit hT hN q p) himage
  have diff := C.compose_class hT hN hL p q p hz
  have idiff := C.diagonal_class hT hN p hz
  have mem := (relBoundaries (live (φ p) N T) (k+1)).sub_mem back
    ((relBoundaries _ _).add_mem diff idiff)
  simpa only [sub_add_sub_cancel, sub_sub_cancel] using mem

end Submission.Lib.IsolatedRampIndex.FiniteIsolation.Segments
