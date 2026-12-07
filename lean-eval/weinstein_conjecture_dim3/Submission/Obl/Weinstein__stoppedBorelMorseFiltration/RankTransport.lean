-- Adapted from this LOT tree, o064/x0160 at 1fe4f52, RankTransport.lean.
-- Adapted from this LOT tree, o060/x0148 at 5fd0472, RankTransport.lean.
import Submission.Obl.Weinstein__stoppedBorelMorseFiltration.RelativeRank

/-! Transport of the rank bound for relative singular chains. -/

noncomputable section

namespace Submission.Obl.Weinstein__stoppedBorelMorseFiltration.MorseFiltration

open Set Topology CellHomology
open Submission.Lib.ModTwoSingularChains Submission.Lib.RelativeModTwoChains
open Submission.Lib.ModTwoCompactSupports
open Submission.Lib.ModTwoRectangleHomology.BoxShell
open Submission.Lib.ModTwoRectangleHomology.ReducedChains (induced_id)

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

abbrev RankMod (A : Set X) (n : ℕ) := RankPair univ A (n+1)

theorem map_pair_bounds (f : C(X,Y)) {U A : Set X} {V B : Set Y}
    (hU : MapsTo f U V) (hA : MapsTo f A B) {k : ℕ} {z : Chains X k}
    (hz : z ∈ pairBounds U A k) : inducedChain f k z ∈ pairBounds V B k := by
  obtain ⟨_,⟨b,hb,rfl⟩,c,hc,rfl⟩ := Submodule.mem_sup.mp hz
  change inducedChain f k (bd X k b + c) ∈ _
  rw [map_add,inducedChain_boundary]
  exact Submodule.add_mem_sup ⟨_,map_carried f hU hb,rfl⟩ (map_carried f hA hc)

theorem map_pair_cycles (f : C(X,Y)) {U A : Set X} {V B : Set Y}
    (hU : MapsTo f U V) (hA : MapsTo f A B) {k : ℕ} {z : Chains X (k+1)}
    (hz : z ∈ pairCycles U A (k+1)) : inducedChain f (k+1) z ∈ pairCycles V B (k+1) := by
  refine ⟨map_carried f hU hz.1,?_⟩
  change bd Y k (inducedChain f (k+1) z) ∈ carried B k
  rw [← inducedChain_boundary]
  exact map_carried f hA hz.2

theorem rank_retract (p : C(X,Y)) (i : C(Y,X)) {U A : Set X} {V B : Set Y}
    (hp : MapsTo p U V) (hp' : MapsTo p A B) (hi : MapsTo i V U) (hi' : MapsTo i B A)
    (H : (ContinuousMap.id X).Homotopy (i.comp p))
    (hU : ∀ t x, x ∈ U → H (t,x) ∈ U) (hA : ∀ t x, x ∈ A → H (t,x) ∈ A) {n : ℕ}
    (h : RankPair V B (n+1)) : RankPair U A (n+1) := by
  apply atMostOne_image (inducedChain i (n+1)) (fun _ hz => map_pair_bounds i hi hi' hz) _ h
  intro z hz
  refine ⟨inducedChain p (n+1) z,map_pair_cycles p hp hp' hz,?_⟩
  have hb := Submission.Lib.IsolatedRampIndex.Prism.relative_homotopy H.symm
    (fun t x hx => hU _ x hx) (fun t x hx => hA _ x hx) hz
  simpa only [Submission.Lib.ModTwoRectangleHomology.ReducedChains.induced_id,inducedChain_comp,
    LinearMap.comp_apply] using hb

theorem rank_homeomorph {A : Set X} {B : Set Y} (e : X ≃ₜ Y) (he : e ⁻¹' B = A) {n : ℕ}
    (h : RankMod B n) : RankMod A n := by
  let p : C(X,Y) := ⟨e,e.continuous⟩
  let i : C(Y,X) := ⟨e.symm,e.symm.continuous⟩
  have hh : i.comp p = ContinuousMap.id _ := ContinuousMap.ext e.symm_apply_apply
  have hi : MapsTo i B A := by
    intro x hx
    rw [← he]; change e (e.symm x) ∈ B
    rwa [e.apply_symm_apply]
  have hp : MapsTo p A B := by
    intro x hx; rwa [← he] at hx
  apply rank_retract p i (fun _ _ => trivial) hp
    (fun _ _ => trivial) hi ((ContinuousMap.Homotopy.refl _).cast rfl hh.symm)
    (fun _ _ _ => trivial) (fun _ _ hx => hx) h

theorem rank_excision (f : C(Y,X)) (hf : IsOpenEmbedding f) {U A : Set X}
    (hu : IsOpen U) (ha : U ⊆ A) (cover : ∀ x, x ∈ range f ∨ x ∈ U) (n : ℕ) :
    RankMod A n ↔ RankMod (f ⁻¹' A) n := by
  have hfU : MapsTo f univ univ := fun _ _ => trivial
  have hfA : MapsTo f (f ⁻¹' A) A := fun _ h => h
  constructor
  · intro h
    apply atMostOne_preimage (inducedChain f (n+1)) (fun _ hz => map_pair_cycles f hfU hfA hz) _ h
    intro z hz hb
    obtain ⟨b,_,hd⟩ := (bounds_iff _).mp hb
    obtain ⟨v,hv⟩ := excision_reflect f hf hu ha cover z hz.2 b hd
    exact (bounds_iff _).mpr ⟨v,fun _ _ _ => trivial,hv⟩
  · intro h
    apply atMostOne_image (inducedChain f (n+1)) (fun _ hz => map_pair_bounds f hfU hfA hz) _ h
    intro z hz
    obtain ⟨u,hu',b,hb⟩ := excision_lift f hf hu ha cover z hz.2
    exact ⟨u,⟨fun _ _ _ => trivial,hu'⟩,(bounds_iff _).mpr ⟨b,fun _ _ _ => trivial,hb⟩⟩

/-- The ambient and intrinsic descriptions classify the same chains. -/
theorem rank_subtype {U A : Set X} (n : ℕ) :
    RankPair U A (n+1) ↔ RankMod ((Subtype.val : U → X) ⁻¹' A) n := by
  let i := subtypeMap U
  have hi : MapsTo i univ U := fun x _ => x.property
  have hA : MapsTo i (i ⁻¹' A) A := fun _ h => h
  have lift (z : Chains X (n+1)) (hz : z ∈ pairCycles U A (n+1)) :
      ∃ w ∈ pairCycles univ (i ⁻¹' A) (n+1), inducedChain i (n+1) w = z := by
    have hc : z ∈ carried U (n+1) := hz.1
    rw [← range_induced_subtype] at hc
    obtain ⟨w,rfl⟩ := hc
    refine ⟨w,⟨fun _ _ _ => trivial,(induced_carried_iff i Subtype.val_injective _ _).mp ?_⟩,rfl⟩
    change inducedChain i n (bd U n w) ∈ carried A n
    rw [inducedChain_boundary]
    exact hz.2
  constructor
  · intro h
    apply atMostOne_preimage (inducedChain i (n+1)) (fun _ hz => map_pair_cycles i hi hA hz) _ h
    intro z _ hb
    obtain ⟨b,hc,he⟩ := (bounds_iff _).mp hb
    change b ∈ carried U (n+2) at hc
    rw [← range_induced_subtype] at hc
    obtain ⟨b',rfl⟩ := hc
    refine (bounds_iff _).mpr ⟨b',fun _ _ _ => trivial,(induced_carried_iff i Subtype.val_injective _ _).mp ?_⟩
    change inducedChain i (n+1) (z-bd U (n+1) b') ∈ carried A (n+1)
    rw [map_sub,inducedChain_boundary]
    exact he
  · intro h
    apply atMostOne_image (inducedChain i (n+1)) (fun _ hz => map_pair_bounds i hi hA hz) _ h
    intro z hz
    obtain ⟨w,hw,he⟩ := lift z hz
    exact ⟨w,hw,he ▸ (by rw [sub_self]; exact Submodule.zero_mem _)⟩

/-- Enlarging the exit preserves the upper rank bound if the intervening
pair has zero homology in the degree directly below. -/
theorem rank_enlarge {A P U : Set X} (ha : A ⊆ P) (hp : P ⊆ U) {k : ℕ}
    (hl : ExactPair P A k) (hc : RankPair U A (k+1)) : RankPair U P (k+1) := by
  apply atMostOne_image LinearMap.id _ _ hc
  · intro z hz
    have hh : pairBounds U A (k+1) ≤ pairBounds U P (k+1) :=
      sup_le_sup_left (carried_mono ha _) _
    exact hh hz
  · intro z hz
    obtain ⟨c,hc',hd⟩ := lift_cycle hp hl hz
    refine ⟨c,hc',le_sup_right (α := Submodule F (Chains X (k+1))) ?_⟩
    change z-c ∈ carried P (k+1)
    simpa only [neg_sub] using (carried P (k+1)).neg_mem hd

end Submission.Obl.Weinstein__stoppedBorelMorseFiltration.MorseFiltration
