-- Adapted from this LOT tree, o022/x0272 at 891cb6e, Submission/Lib/TriangulatedSurfaceSpheres/GrowingTree.lean.
-- Adapted from: here:o022
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.PlaneFacts
import Mathlib

open Submission.Lib.LiftedPolyhedra Submission.Lib.LiftedPolyhedra.MarkedWeights

open Set Function

open Submission.Lib
namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres

/-- A finite tree recorded in the order in which each new edge attaches a
new vertex. Edge labels are independent of the vertex labels. -/
inductive GrowingTree {V E : Type} [DecidableEq V] [DecidableEq E] (ends : E → Finset V) :
    Finset V → Finset E → Prop where
  | start (v : V) : GrowingTree ends {v} ∅
  | attach {A F} (g : GrowingTree ends A F) {e : E} {v w : V} (old : v ∈ A)
      (fresh : w ∉ A) (edge : ends e = {v,w}) : GrowingTree ends (insert w A) (insert e F)

namespace GrowingTree

variable {V E : Type} [DecidableEq V] [DecidableEq E] {ends : E → Finset V} {A : Finset V} {F : Finset E}

theorem ends_within (g : GrowingTree ends A F) {e : E} (he : e ∈ F) : ends e ⊆ A := by
  induction g with
  | start => simp at he
  | @attach A F g k v w old fresh edge ih =>
    rcases Finset.mem_insert.mp he with rfl | hk
    · rw [edge]
      exact Finset.insert_subset (Finset.mem_insert_of_mem old) (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self ..))
    · exact (ih hk).trans (Finset.subset_insert ..)

theorem card (g : GrowingTree ends A F) : F.card + 1 = A.card := by
  induction g with
  | start => simp
  | @attach A F g e v w old fresh edge ih =>
    have newEdge : e ∉ F := fun he => fresh (g.ends_within he (edge.symm ▸ (by simp)))
    simp [Finset.card_insert_of_notMem newEdge,Finset.card_insert_of_notMem fresh,ih]

theorem nonempty (g : GrowingTree ends A F) : A.Nonempty := by
  cases g with
  | start => simp
  | attach => exact Finset.insert_nonempty ..

/-- Assigning arbitrary differences on the edges of a tree has a solution
in vertex labels, since each attachment determines one new vertex label. -/
theorem realize_edges (g : GrowingTree ends A F) (u : E → ZMod 2) :
    ∃ b : V → ZMod 2, ∀ e ∈ F, ∑ v ∈ ends e, b v = u e := by
  classical
  induction g with
  | start => exact ⟨0,by simp⟩
  | @attach A F g e v w old fresh edge ih =>
    obtain ⟨b,law⟩ := ih
    let b' (j : V) := if j = w then u e - b v else b j
    have vw : v ≠ w := fun h => fresh (h ▸ old)
    refine ⟨b',fun k hk => ?_⟩
    rcases Finset.mem_insert.mp hk with rfl | hk
    · rw [edge,Finset.sum_pair vw]
      simp [b',vw]
    · rw [← law k hk]
      exact Finset.sum_congr rfl (fun j hj => by
        have ne : j ≠ w := fun h => fresh (h ▸ g.ends_within hk hj)
        simp [b',ne])

variable [Fintype V] [Nonempty V]

/-- A connected finite family of labeled two-ended edges has a spanning
tree with an explicit leaf-by-leaf assembly. Connectivity is tested by
binary vertex labels that are constant along each available edge. -/
theorem exists_spanning (ends : E → Finset V) (G : Finset E) (two : ∀ e ∈ G, (ends e).card = 2)
    (conn : ∀ b : V → ZMod 2, (∀ e ∈ G, ∀ v ∈ ends e, ∀ w ∈ ends e, b v = b w) → b.IsConst) :
    ∃ F ⊆ G, GrowingTree ends Finset.univ F := by
  classical
  have cross {A : Finset V} (ne : A.Nonempty) (small : A ≠ Finset.univ) :
      ∃ e ∈ G, ∃ v ∈ A, ∃ w ∉ A, ends e = {v,w} := by
    let b (v : V) : ZMod 2 := if v ∈ A then 1 else 0
    by_contra! no
    have const := conn b (fun e he v hv w hw => by
      by_cases vi : v ∈ A <;> by_cases wi : w ∈ A
      · simp [b,vi,wi]
      · exfalso
        have vw : v ≠ w := fun h => wi (h ▸ vi)
        have eq := Finset.eq_of_subset_of_card_le (Finset.insert_subset hv (Finset.singleton_subset_iff.mpr hw))
          (by rw [two e he,Finset.card_pair vw])
        exact no e he v vi w wi eq.symm
      · exfalso
        have wv : w ≠ v := fun h => vi (h ▸ wi)
        have eq := Finset.eq_of_subset_of_card_le (Finset.insert_subset hw (Finset.singleton_subset_iff.mpr hv))
          (by rw [two e he,Finset.card_pair wv])
        exact no e he w wi v vi eq.symm
      · simp [b,vi,wi])
    obtain ⟨v,hv⟩ := ne
    obtain ⟨w,hw⟩ : ∃ w, w ∉ A := by
      by_contra! all
      exact small (Finset.eq_univ_iff_forall.mpr all)
    simpa [b,hv,hw] using const v w
  have grow (n : ℕ) : ∀ (A : Finset V) (F : Finset E), Aᶜ.card = n →
      GrowingTree ends A F → F ⊆ G → ∃ S ⊆ G, GrowingTree ends Finset.univ S := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro A F count g sub
      by_cases full : A = Finset.univ
      · exact ⟨F,sub,full ▸ g⟩
      obtain ⟨e,he,v,hv,w,hw,pair⟩ := cross g.nonempty full
      let B := insert w A
      have less : Bᶜ.card < n := by
        rw [← count,Finset.card_compl,Finset.card_compl,show B.card = A.card + 1 from Finset.card_insert_of_notMem hw]
        have small := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr full)
        simpa using (show Fintype.card V - (A.card+1) < Fintype.card V - A.card by
          simp only [Finset.card_univ] at small; omega)
      exact ih _ less B (insert e F) rfl (g.attach hv hw pair) (Finset.insert_subset he sub)
  let v : V := Classical.arbitrary _
  exact grow _ {v} ∅ rfl (.start v) (Finset.empty_subset _)

end GrowingTree
end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres
