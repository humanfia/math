-- Adapted from this LOT tree, o064/x0160 at 1fe4f52, OpenExcision.lean.
-- Adapted from this LOT tree, o060/x0148 at 5fd0472, OpenExcision.lean.
import Submission.Obl.Weinstein__stoppedBorelMorseFiltration.CellPairs

/-! # Relative excision for an exit containing an open collar -/

noncomputable section

namespace Submission.Obl.Weinstein__stoppedBorelMorseFiltration.CellHomology

open Submission.Lib.ModTwoSingularChains Submission.Lib.RelativeModTwoChains
open Submission.Lib.ModTwoCompactSupports Submission.Lib.ModTwoCech
open Set Topology Filter

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private theorem split_subdivision {U V : Set X} (hu : IsOpen U) (hv : IsOpen V)
    (hc : ∀ x, x ∈ U ∨ x ∈ V) (n : ℕ) (z : Chains X n) :
    ∃ k, subdivision X k n z ∈ carried U n ⊔ carried V n := by
  let Q : Cover X := {
    size := 2
    patch := ![U,V]
    isOpen_patch := fun j => by fin_cases j <;> assumption
    cover := fun x => (hc x).elim (fun h => ⟨0,h⟩) (fun h => ⟨1,h⟩) }
  obtain ⟨k,hk⟩ := (eventually_chain_small Q n z).exists
  refine ⟨k,on_smallChains (P := carried U n ⊔ carried V n) ?_ hk⟩
  rintro σ ⟨j,hj⟩
  fin_cases j
  · exact (le_sup_left : carried U n ≤ _) (Finsupp.single_mem_supported F 1 hj)
  · exact (le_sup_right : carried V n ≤ _) (Finsupp.single_mem_supported F 1 hj)

private theorem subdivide_carried {A : Set X} {n : ℕ} {z : Chains X n} (h : z ∈ carried A n) (k : ℕ) :
    subdivision X k n z ∈ carried A n := by
  rw [← range_induced_subtype] at h ⊢
  obtain ⟨b,rfl⟩ := h
  exact ⟨_,inducedChain_subdivision ..⟩

private theorem subdivide_relative {A : Set X} {n : ℕ} {z : Chains X (n+1)}
    (hz : bd X n z ∈ carried A n) (k : ℕ) :
    z - subdivision X k (n+1) z - bd X (n+1) (subdivisionHomotopy X k (n+1) z) ∈ carried A (n+1) := by
  rw [← subdivisionHomotopy_boundary,add_sub_cancel_left,← range_induced_subtype]
  rw [← range_induced_subtype] at hz
  obtain ⟨b,hb⟩ := hz
  exact ⟨_,hb ▸ inducedChain_subdivisionHomotopy _ _ _ b⟩

private theorem excision_small (f : C(Y,X)) (hf : IsOpenEmbedding f) {U A : Set X}
    (hu : IsOpen U) (ha : U ⊆ A) (hcover : ∀ x, x ∈ range f ∨ x ∈ U)
    (j : ℕ) (z : Chains X j) : ∃ (k : ℕ) (u : Chains Y j) (v : Chains X j),
    v ∈ carried A j ∧ inducedChain f j u + v = subdivision X k j z := by
  obtain ⟨k,hk⟩ := split_subdivision hf.isOpen_range hu hcover j z
  obtain ⟨p,hp,v,hv,he⟩ := Submodule.mem_sup.mp hk
  obtain ⟨u,rfl⟩ := exists_induced_of_carried f hf.isEmbedding hp
  exact ⟨k,u,v,carried_mono ha _ hv,he⟩

/-- Every ambient cycle lifts, up to an explicit relative filling, to the open chart. -/
theorem excision_lift (f : C(Y,X)) (hf : IsOpenEmbedding f) {U A : Set X}
    (hu : IsOpen U) (ha : U ⊆ A) (hcover : ∀ x, x ∈ range f ∨ x ∈ U) {n : ℕ}
    (z : Chains X (n+1)) (hz : bd X n z ∈ carried A n) :
    ∃ u : Chains Y (n+1), bd Y n u ∈ carried (f ⁻¹' A) n ∧
      ∃ b, z-inducedChain f (n+1) u-bd X (n+1) b ∈ carried A (n+1) := by
  obtain ⟨k,u,v,hv,he⟩ := excision_small f hf hu ha hcover _ z
  have hd := subdivide_carried hz k
  rw [← subdivision_boundary,← he,map_add,← inducedChain_boundary] at hd
  have hu' := (carried A _).sub_mem hd (bd_carried hv)
  rw [add_sub_cancel_right] at hu'
  refine ⟨u,(induced_carried_iff f hf.injective _ _).mp hu',subdivisionHomotopy X k (n+1) z,?_⟩
  have hh := (carried A _).add_mem (subdivide_relative hz k) hv
  rw [← he] at hh
  convert hh using 1
  abel

/-- A chart cycle which bounds in the ambient pair already bounds in the chart. -/
theorem excision_reflect (f : C(Y,X)) (hf : IsOpenEmbedding f) {U A : Set X}
    (hu : IsOpen U) (ha : U ⊆ A) (hcover : ∀ x, x ∈ range f ∨ x ∈ U) {n : ℕ}
    (z : Chains Y (n+1)) (hz : bd Y n z ∈ carried (f ⁻¹' A) n)
    (b : Chains X (n+2)) (hb : inducedChain f (n+1) z-bd X (n+1) b ∈ carried A (n+1)) :
    ∃ v, z-bd Y (n+1) v ∈ carried (f ⁻¹' A) (n+1) := by
  obtain ⟨k,u,v,hv,he⟩ := excision_small f hf hu ha hcover _ b
  have hd := subdivide_carried hb k
  rw [map_sub,← inducedChain_subdivision,← subdivision_boundary,← he,map_add] at hd
  have hd' := (carried A _).add_mem hd (bd_carried hv)
  rw [sub_add_eq_sub_sub, sub_add_cancel,← inducedChain_boundary,← map_sub] at hd'
  have h := (carried (f ⁻¹' A) _).add_mem (subdivide_relative hz k)
    ((induced_carried_iff f hf.injective _ _).mp hd')
  refine ⟨subdivisionHomotopy Y k (n+1) z + u,?_⟩
  rw [map_add]
  convert h using 1
  abel

/-- If an ambient chart and an open subset of the exit cover X, all relative
groups of the chart agree on vanishing with those of the ambient pair.
The exit need not be open or closed. -/
theorem exactMod_excision (f : C(Y,X)) (hf : IsOpenEmbedding f) {U A : Set X}
    (hu : IsOpen U) (ha : U ⊆ A) (hcover : ∀ x, x ∈ range f ∨ x ∈ U) (n : ℕ) :
    ExactMod A n ↔ ExactMod (f ⁻¹' A) n := by
  constructor
  · intro hx z hz
    obtain ⟨b,hb⟩ := hx (inducedChain f (n+1) z) (by
      rw [← inducedChain_boundary]
      exact (induced_carried_iff f hf.injective _ _).mpr hz)
    exact excision_reflect f hf hu ha hcover z hz b hb
  · intro hy z hz
    obtain ⟨u,hd,b,hb⟩ := excision_lift f hf hu ha hcover z hz
    obtain ⟨c,hc⟩ := hy u hd
    have hm := (induced_carried_iff f hf.injective _ _).mpr hc
    rw [map_sub,inducedChain_boundary] at hm
    refine ⟨b+inducedChain f _ c,?_⟩
    rw [map_add]
    convert (carried A _).add_mem hb hm using 1
    abel

end Submission.Obl.Weinstein__stoppedBorelMorseFiltration.CellHomology
