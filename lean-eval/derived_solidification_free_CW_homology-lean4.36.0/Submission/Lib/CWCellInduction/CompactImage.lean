-- Adapted from: here:o003
-- Adapted from this LOT tree, o003, session x0032, commit 8e14f3d.
-- Source: Submission/Obl/dsol_m_cw_comparison/CompactImage.lean.
import Mathlib

noncomputable section

open Topology TopologicalSpace Set

namespace Submission.Lib.CWCellInduction

/-- A Hausdorff continuous image of a compact second countable space is second countable. -/
theorem secondCountable_of_compact_surjective
    {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [CompactSpace A] [SecondCountableTopology A] [T2Space B]
    {f : A → B} (hf : Continuous f) (hs : Function.Surjective f) :
    SecondCountableTopology B := by
  classical
  let I := {u : Set A // u ∈ countableBasis A}
  have : Countable I := (countable_countableBasis A).to_subtype
  let U (t : Finset I) : Set A := ⋃ i ∈ t, (i.1 : Set A)
  let V (t : Finset I) : Set B := (f '' (U t)ᶜ)ᶜ
  have hU (t : Finset I) : IsOpen (U t) :=
    isOpen_biUnion fun i _ => (isBasis_countableBasis A).isOpen i.2
  have hV (t : Finset I) : IsOpen (V t) :=
    (hf.isClosedMap _ (hU t).isClosed_compl).isOpen_compl
  have hbase : IsTopologicalBasis (range V) := by
    apply isTopologicalBasis_of_isOpen_of_nhds
    · rintro _ ⟨t, rfl⟩
      exact hV t
    intro b W hb hW
    let J := {i : I // (i.1 : Set A) ⊆ f ⁻¹' W}
    have hcover : f ⁻¹' {b} ⊆ ⋃ i : J, (i.1.1 : Set A) := by
      intro a ha
      have hab : f a = b := ha
      obtain ⟨u, hu, hau, huW⟩ :=
        (isBasis_countableBasis A).exists_subset_of_mem_open
          (show a ∈ f ⁻¹' W by change f a ∈ W; rwa [hab]) (hW.preimage hf)
      exact mem_iUnion.mpr ⟨⟨⟨u, hu⟩, huW⟩, hau⟩
    obtain ⟨t, ht⟩ := (isClosed_singleton.preimage hf).isCompact.elim_finite_subcover
      (fun i : J => (i.1.1 : Set A))
      (fun i => (isBasis_countableBasis A).isOpen i.1.2) hcover
    let s : Finset I := t.image Subtype.val
    have hsU : U s ⊆ f ⁻¹' W := by
      intro a ha
      obtain ⟨i, hi, hai⟩ := by simpa only [U, mem_iUnion, exists_prop] using ha
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      exact j.2 hai
    have htU : f ⁻¹' {b} ⊆ U s := by
      intro a ha
      obtain ⟨i, hi, hai⟩ := by simpa only [mem_iUnion, exists_prop] using ht ha
      exact mem_iUnion.mpr ⟨i.1, mem_iUnion.mpr
        ⟨Finset.mem_image.mpr ⟨i, hi, rfl⟩, hai⟩⟩
    refine ⟨V s, mem_range_self s, ?_, ?_⟩
    · rintro ⟨a, ha, hab⟩
      exact ha (htU (show a ∈ f ⁻¹' {b} from hab))
    · intro y hy
      obtain ⟨a, rfl⟩ := hs y
      apply hsU
      by_contra ha
      exact hy ⟨a, ha, rfl⟩
  exact hbase.secondCountableTopology (countable_range V)

end Submission.Lib.CWCellInduction
