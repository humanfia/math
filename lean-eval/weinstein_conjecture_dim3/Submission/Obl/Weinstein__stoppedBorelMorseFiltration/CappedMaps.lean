-- Adapted from this LOT tree, o064/x0160 at 1fe4f52, CappedMaps.lean.
import Submission.Lib.FiniteMorseApproximation.Family
import Submission.Obl.Weinstein__stoppedBorelMorseFiltration.FilteredMinmax

/-! Action control of the homotopies that lengthen the caps and slide an
intermediate parameter. The middle flow may vary throughout the slide. -/

noncomputable section

namespace Submission.Obl.Weinstein__stoppedBorelMorseFiltration

open Set Topology ActionFiltration
open Submission.Lib.FiniteMorseApproximation (Parameter)
open Submission.Lib.IsolatedRampIndex
open Submission.Lib.IsolatedRampIndex.FiniteIsolation
open Submission.Lib.IsolatedRampIndex.ExitQuotient
open Submission.Lib.ModTwoSingularChains Submission.Lib.RelativeModTwoChains
open Submission.Lib.ModTwoRectangleHomology.ReducedChains (induced_id)
open scoped NNReal

/-- Data needed on either the physical block or its finite Borel construction. -/
structure CappedSystem (X : Type*) [TopologicalSpace X] where
  flow : Parameter → Flow ℝ X
  ramps : RampFamily flow 1
  block : Set X
  compact : IsCompact block
  closed : IsClosed block
  T : ℝ
  time_nonneg : 0 ≤ T
  window : ramps.Window block T
  action : Parameter → C(X,ℝ)
  descends : ∀ p, Descends (flow p) block (action p)

namespace CappedSystem

variable {X : Type*} [TopologicalSpace X] (S : CappedSystem X)

abbrev Space (p : Parameter) := PointedIndex (S.flow p) S.block S.T

def filtration (p : Parameter) : ActionFiltration (S.Space p) where
  exit := {point _}
  action := FiniteIsolation.action (S.flow p) S.block S.T (S.action p)

def LegBound (p q : Parameter) (c : ℝ) : Prop :=
  ∀ t u : ℝ, t ≤ -S.T → 1+S.T ≤ u → ∀ x : X,
    (∀ v ∈ Icc t u, (S.ramps.ramp p q).evolve () t v x ∈ S.block) →
    S.action q ((S.ramps.ramp p q).evolve () t u x) ≤ S.action p x + c

abbrev segments := S.ramps.segments zero_le_one S.time_nonneg S.window
abbrev map (p q : Parameter) := S.segments.map S.time_nonneg S.closed p q
abbrev caps (p q : Parameter) := (S.ramps.ramp p q).capped zero_le_one S.time_nonneg (S.window p q) ()
abbrev capMap (p q : Parameter) (n : ℝ≥0) := (S.caps p q).mapAt S.time_nonneg S.closed n

private theorem gain_of_path {I : Type*} [TopologicalSpace I] [LocallyCompactSpace I]
    {p q : Parameter} (U : Segment I (S.flow p) (S.flow q) S.block S.T) (i : I) (c : ℝ)
    (h : ∀ x : carrier (S.flow p) S.block S.T, (i,x) ∈ U.survives S.block →
      S.action q (U.path i (U.length i) x.val) ≤ S.action p x.val+c) :
    Gain (A := S.filtration p) (B := S.filtration q) (U.mapAt S.time_nonneg S.closed i) c := by
  refine ⟨fun _ he => ?_, fun v hv hy => ?_⟩
  · obtain rfl : _ = point _ := he
    rfl
  · have hy' : U.timeMap S.time_nonneg S.closed (i,v) ≠ point _ := hy
    obtain ⟨x,hx,rfl,hend,_⟩ := U.track _ _ hy'
    change FiniteIsolation.action (S.flow q) S.block S.T (S.action q)
        (U.timeMap S.time_nonneg S.closed (i,includePoint _ x)) ≤
      FiniteIsolation.action (S.flow p) S.block S.T (S.action p) (includePoint _ x) + c
    rw [hend,action_include _ _ (fun e => hy' (hend.trans (include_of_exit e))),
      action_include _ _ (fun e => hv (include_of_exit e))]
    exact h x hx

theorem cap_gain {p q : Parameter} {c : ℝ} (h : S.LegBound p q c) (n : ℝ≥0) :
    Gain (A := S.filtration p) (B := S.filtration q) (S.capMap p q n) c := by
  apply S.gain_of_path
  intro x hx
  let a := RampProcess.capLeft S.T n
  let b := RampProcess.capRight 1 S.T n
  have ha : a ≤ -S.T := by dsimp [a,RampProcess.capLeft]; linarith [n.property]
  have hb : 1+S.T ≤ b := by dsimp [b,RampProcess.capRight]; linarith [n.property]
  change S.action q ((S.ramps.ramp p q).evolve () a (a+(b-a)) x.val) ≤ _
  rw [add_sub_cancel]
  apply h a b ha hb x
  intro s hs
  have ht := hx (s-a) ⟨sub_nonneg.mpr hs.1,sub_le_sub_right hs.2 a⟩
  change (S.ramps.ramp p q).evolve () a (a+(s-a)) x.val ∈ S.block at ht
  simpa only [add_sub_cancel] using ht

theorem gain {p q : Parameter} {c : ℝ} (h : S.LegBound p q c) :
    Gain (A := S.filtration p) (B := S.filtration q) (S.map p q) c := by
  rw [← show S.capMap p q 0 = S.map p q from
    S.ramps.shortest zero_le_one S.time_nonneg S.window S.closed p q]
  exact S.cap_gain h 0

/-- A relative class comparison for the shortest ramp persists when the
autonomous end times are increased at both ends. -/
theorem cap_class {p q : Parameter} {c u v : ℝ} (h : S.LegBound p q c) (hu : u+c ≤ v)
    {k : ℕ} {z : Chains (S.Space p) (k+1)} (hz : z ∈ (S.filtration p).cycles u (k+1))
    {w : Chains (S.Space q) (k+1)}
    (hw : inducedChain (S.map p q) (k+1) z - w ∈ (S.filtration q).bounds v (k+1)) (n : ℝ≥0) :
    inducedChain (S.capMap p q n) (k+1) z - w ∈ (S.filtration q).bounds v (k+1) := by
  let H := (S.ramps.ramp p q).capHomotopy zero_le_one S.time_nonneg (S.window p q) () S.closed n
  have hg (t : unitInterval) :
      Gain (A := S.filtration p) (B := S.filtration q) (H.curry t) c :=
    S.cap_gain h ⟨(t:ℝ)*n,mul_nonneg t.property.1 n.property⟩
  have hd := Prism.relative_homotopy H (fun t x hx => (S.filtration q).sublevel_mono hu
    ((hg t).level u hx)) (fun t _ hx => (hg t).exit hx) hz
  rw [← show S.capMap p q 0 = S.map p q from
    S.ramps.shortest zero_le_one S.time_nonneg S.window S.closed p q] at hw
  change inducedChain (S.capMap p q n) (k+1) z - inducedChain (S.capMap p q 0) (k+1) z ∈ _ at hd
  simpa only [sub_add_sub_cancel] using ((S.filtration q).bounds v (k+1)).add_mem hd hw

/-- The diagonal homotopy uses only forward autonomous time, so its filling
requires the very same ceiling as its input. -/
theorem diagonal_class (p : Parameter) {k : ℕ} {u : ℝ} {z : Chains (S.Space p) (k+1)}
    (hz : z ∈ (S.filtration p).cycles u (k+1)) :
    inducedChain (S.map p p) (k+1) z - z ∈ (S.filtration p).bounds u (k+1) := by
  let d := 1+S.T+S.T
  have hd : 0 ≤ d := by dsimp [d]; linarith [S.time_nonneg]
  let len : C(unitInterval,ℝ) := ⟨fun t => (t:ℝ)*d,by fun_prop⟩
  let U := Segment.autonomous (S.flow p) len (fun t => mul_nonneg t.property.1 hd)
    (S.segments.isolates_midpoint p)
  have h₀ : U.mapAt S.time_nonneg S.closed 0 = ContinuousMap.id _ :=
    U.mapAt_zero_length _ _ _ (by change (0:ℝ)*d=0; ring)
  have h₁ : U.mapAt S.time_nonneg S.closed 1 = S.map p p := by
    apply Segment.mapAt_congr
    · change (1:ℝ)*d = (S.segments.leg p p).length ()
      rw [one_mul,S.segments.length_eq]
    · intro x t _
      exact (S.segments.diagonal p t x).symm
  have hg (t : unitInterval) :
      Gain (A := S.filtration p) (B := S.filtration p) (U.mapAt S.time_nonneg S.closed t) 0 :=
    S.gain_of_path U t 0 (fun x hx => by
      rw [add_zero]
      exact S.descends p x (len t) (U.nonneg t) hx)
  have hh := Prism.relative_homotopy (U.homotopy S.time_nonneg S.closed)
    (fun t x hx => (S.filtration p).sublevel_mono (le_of_eq (add_zero u)) ((hg t).level u hx))
    (fun t x hx => (hg t).exit hx) hz
  simpa only [h₀,h₁,Submission.Lib.ModTwoRectangleHomology.ReducedChains.induced_id] using hh

/-- Compare two factorizations of a continuation. Along the slide the two
legs cost at most c each on a surviving state. -/
theorem slide {p q r : Parameter} (m : C(unitInterval,Parameter)) (hm₀ : m 0 = p) (hm₁ : m 1 = q)
    {c : ℝ} (hc : 0 ≤ c)
    (h₁ : ∀ t, S.LegBound p (m t) c) (h₂ : ∀ t, S.LegBound (m t) r c)
    {k : ℕ} {u : ℝ} {z : Chains (S.Space p) (k+1)} (hz : z ∈ (S.filtration p).cycles u (k+1)) :
    inducedChain (S.map q r) (k+1) (inducedChain (S.map p q) (k+1) z) -
      inducedChain (S.map p r) (k+1) z ∈ (S.filtration r).bounds (u+(c+c)) (k+1) := by
  have hlen : S.T ≤ 1+S.T+S.T := by linarith [S.time_nonneg]
  let U := S.segments.join S.time_nonneg hlen p r m
  have he (t : unitInterval) : U.mapAt S.time_nonneg S.closed t =
      (S.map (m t) r).comp (S.map p (m t)) :=
    S.segments.join_map S.time_nonneg hlen p r m S.closed t
  have hg (t : unitInterval) : Gain (A := S.filtration p) (B := S.filtration r)
      (U.mapAt S.time_nonneg S.closed t) (c+c) :=
    he t ▸ (S.gain (h₂ t)).comp (S.gain (h₁ t))
  have hh := Prism.relative_homotopy (U.homotopy S.time_nonneg S.closed)
    (fun t _ hx => (hg t).level u hx) (fun t _ hx => (hg t).exit hx) hz
  rw [he,he,hm₀,hm₁,inducedChain_comp,inducedChain_comp] at hh
  have hp : S.LegBound p r c := hm₀ ▸ h₂ 0
  have hdiag := (S.gain hp).bounds (S.diagonal_class p hz)
  have hle : u+c ≤ u+(c+c) := by linarith
  simpa only [LinearMap.comp_apply,map_sub,sub_add_sub_cancel] using
    ((S.filtration r).bounds (u+(c+c)) (k+1)).add_mem hh ((S.filtration r).bounds_mono hle _ hdiag)

end CappedSystem

end Submission.Obl.Weinstein__stoppedBorelMorseFiltration
