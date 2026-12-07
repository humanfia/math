-- Adapted from: here:o060
import Submission.Lib.IsolatedRampIndex.RampClasses

/-! # Transported minimax classes for a physical family of isolated ramps -/

noncomputable section

namespace Submission.Lib.IsolatedRampIndex.FiniteIsolation

open Set Topology ExitQuotient
open Submission.Lib.ModTwoSingularChains Submission.Lib.RelativeModTwoChains
open scoped NNReal

variable {X A : Type*} [TopologicalSpace X] [TopologicalSpace A] {φ : A → Flow ℝ X}
  {W T : ℝ} {N : Set X}

structure RampFamily (φ : A → Flow ℝ X) (W : ℝ) where
  ramp : ∀ p q, RampProcess Unit (φ p) (φ q) W
  continuous : Continuous (fun z : (A × A) × ((ℝ × ℝ) × X) =>
    (ramp z.1.1 z.1.2).evolve () z.2.1.1 z.2.1.2 z.2.2)
  diagonal : ∀ p s t x, (ramp p p).evolve () s t x = φ p (t-s) x

namespace RampFamily

variable (R : RampFamily φ W)

def Window (N : Set X) (T : ℝ) := ∀ p q, (R.ramp p q).Window N T

private def skewFlow (e : C(A × A,A)) : Flow ℝ ((A × A) × X) where
  toFun t z := (z.1,φ (e z.1) t z.2)
  cont' := by
    have hc := R.continuous.comp (f := fun z : ℝ × ((A × A) × X) =>
      ((e z.2.1,e z.2.1),(0,z.1),z.2.2)) (by fun_prop)
    exact continuous_snd.fst.prodMk (by simpa [R.diagonal,Function.comp_def] using hc)
  map_add' _ _ _ := Prod.ext rfl (Flow.map_add _ _ _ _)
  map_zero' _ := Prod.ext rfl (Flow.map_zero_apply _ _)

private def skew : RampProcess Unit (R.skewFlow ContinuousMap.fst) (R.skewFlow ContinuousMap.snd) W where
  evolve _ s t z := (z.1,(R.ramp z.1.1 z.1.2).evolve () s t z.2)
  continuous := continuous_snd.snd.fst.prodMk (R.continuous.comp
    (f := fun z : (Unit × ℝ) × (ℝ × ((A × A) × X)) =>
      (z.2.2.1,(z.1.2,z.2.1),z.2.2.2)) (by fun_prop))
  refl _ _ z := Prod.ext rfl ((R.ramp z.1.1 z.1.2).refl _ _ _)
  trans _ _ _ _ z := Prod.ext rfl ((R.ramp z.1.1 z.1.2).trans _ _ _ _ _)
  left _ _ _ z h₁ h₂ := Prod.ext rfl ((R.ramp z.1.1 z.1.2).left _ _ _ _ h₁ h₂)
  right _ _ _ z h₁ h₂ := Prod.ext rfl ((R.ramp z.1.1 z.1.2).right _ _ _ _ h₁ h₂)

/-- Uniformity over both endpoints of the ramp follows by retaining their
parameters as constant coordinates during the flow. Constant ramps supply
the autonomous ends in the translated-profile compactness argument. -/
theorem uniform_window [CompactSpace A] (hc : IsCompact N) (hN : IsClosed N)
    (iso : ∀ p q s x, (∀ t, (R.ramp p q).evolve () s t x ∈ N) → x ∈ interior N) :
    ∃ T, 0 ≤ T ∧ R.Window N T := by
  let K := (univ : Set (A × A)) ×ˢ N
  have hin {z : (A × A) × X} (h : z.2 ∈ interior N) : z ∈ interior K := by
    rw [show K = univ ×ˢ N from rfl,interior_prod_eq,interior_univ]
    exact ⟨trivial,h⟩
  have hdiag (e : C(A × A,A)) : Isolates (R.skewFlow e) K := by
    intro z hz
    apply hin
    apply iso (e z.1) (e z.1) 0
    intro t
    rw [R.diagonal,sub_zero]
    exact (hz t).2
  obtain ⟨T,hT,hwin⟩ := R.skew.window_of_isolation (isCompact_univ.prod hc)
    (isClosed_univ.prod hN) (hdiag _) (hdiag _) (fun _ t z hz =>
      hin (iso z.1.1 z.1.2 t z.2 (fun s => (hz s).2)))
  refine ⟨T,hT,fun p q _ t x hx => ?_⟩
  have h' := hwin () t ((p,q),x) (fun s hs => ⟨trivial,hx _ hs⟩)
  rw [interior_prod_eq] at h'
  exact h'.2

variable (hW : 0 ≤ W) (hT : 0 ≤ T) (h : R.Window N T)

/-- All single legs are cut with one symmetric collar. The diagonal is the
autonomous flow for the whole collar and ramp. -/
def segments : Segments φ N T (W+T+T) where
  leg p q := (R.ramp p q).segment hW hT (h p q) (.const _ (-T)) (.const _ (W+T))
    (fun _ => by dsimp; linarith) (fun _ => le_rfl)
  length_eq p q := by change W+T- -T = W+T+T; ring
  continuous := R.continuous.comp (f := fun z : (A × A) × (ℝ × X) =>
    (z.1,(-T,-T+z.2.1),z.2.2)) (by fun_prop)
  diagonal p t x := by
    change (R.ramp p p).evolve () (-T) (-T+t) x = _
    rw [R.diagonal,add_sub_cancel_left]

variable (hN : IsClosed N)

theorem shortest (p q : A) :
    (((R.ramp p q).capped hW hT (h p q) ()).mapAt hT hN 0) =
      (R.segments hW hT h).map hT hN p q := by
  apply Segment.mapAt_congr
  · change RampProcess.capRight W T 0 - RampProcess.capLeft T 0 = W+T- -T
    simp [RampProcess.capRight,RampProcess.capLeft]
  · intro x t _
    change (R.ramp p q).evolve () (RampProcess.capLeft T 0) (RampProcess.capLeft T 0+t) x =
      (R.ramp p q).evolve () (-T) (-T+t) x
    simp [RampProcess.capLeft]

include hW hT h hN

/-- A nonzero reference class gives actual entire orbit comparisons for
every pair. Each endpoint level is the minimax of a nonzero relative cycle
in the original degree. -/
theorem transported_levels [PathConnectedSpace A] (hc : IsCompact N) (a : A → C(X,ℝ))
    (hd : ∀ p, Descends (φ p) N (a p))
    (r : A) {k : ℕ} (z : Chains (PointedIndex (φ r) N T) (k+1))
    (hz : bd _ k z ∈ carried (live (φ r) N T)ᶜ k)
    (hnz : z ∉ relBoundaries (live (φ r) N T) (k+1)) :
    ∃ v : A → ℝ,
      (∀ p, ∃ w : Chains (PointedIndex (φ p) N T) (k+1),
        bd _ k w ∈ carried (live (φ p) N T)ᶜ k ∧ w ∉ relBoundaries (live (φ p) N T) (k+1) ∧
        v p = RelativeMinmax.value (live (φ p) N T) (action (φ p) N T (a p)) w) ∧
      ∀ p q, ∃ x, (∀ t, (R.ramp p q).evolve () 0 t x ∈ N) ∧
        (∀ t ≤ 0, a p ((R.ramp p q).evolve () 0 t x) ≤ v p) ∧
        ∀ t ≥ W, v q ≤ a q ((R.ramp p q).evolve () 0 t x) := by
  let C := R.segments hW hT h
  have hL : T ≤ W+T+T := by linarith
  let w (p : A) := inducedChain (C.map hT hN r p) (k+1) z
  have hcycle p := C.preserves_cycles hT hN r p hz
  have hn p : w p ∉ relBoundaries (live (φ p) N T) (k+1) :=
    fun hb => hnz (C.reflects_boundaries hT hN hL r p hz hb)
  refine ⟨fun p => RelativeMinmax.value _ (action (φ p) N T (a p)) (w p),
    fun p => ⟨w p,hcycle p,hn p,rfl⟩, ?_⟩
  intro p q
  apply (R.ramp p q).entire_crossing () hc hN hW hT (h p q) (a p) (a q) (hd p) (hd q)
    (w p) (w q) (hcycle p) (hn q)
  rw [R.shortest hW hT h hN]
  exact C.compose_class hT hN hL r p q hz

end RampFamily
end Submission.Lib.IsolatedRampIndex.FiniteIsolation
