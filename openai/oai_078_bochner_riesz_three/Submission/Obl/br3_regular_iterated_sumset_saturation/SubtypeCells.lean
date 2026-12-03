import Submission.Obl.br3_regular_iterated_sumset_saturation.Branching

namespace Submission.Obl.br3_regular_iterated_sumset_saturation

open Finset
open Submission.Lib.BR3SpatialTrees

/-- Counting a predicate on the subtype of a finite set counts its filtered set. -/
theorem subtype_filter_card {α : Type*} (B : Finset α) (p : α → Prop) [DecidablePred p] :
    ((univ : Finset B).filter (fun x : B => p (x : α))).card = (B.filter p).card := by
  classical
  apply card_bij (fun (x : B) _ => (x : α))
  · intro x hx
    exact mem_filter.mpr ⟨x.property, (mem_filter.mp hx).2⟩
  · intro a _ b _ h
    exact Subtype.ext h
  · intro x hx
    refine ⟨⟨x, (mem_filter.mp hx).1⟩, ?_, rfl⟩
    simpa using (mem_filter.mp hx).2

/-- Lifting to a finite-set subtype preserves every occupied child label. -/
theorem blockChildren_subtype (B : Finset ℤ) (m l j : ℕ) (z : ℤ) :
    (((univ : Finset B).filter (fun x : B => blockIndex m l j x = z)).image
      (fun x : B => blockIndex m l (j + 1) x)) = blockChildren B m l j z := by
  classical
  ext c
  simp [blockChildren, and_assoc, and_left_comm]

/-- Exact regularity is unchanged by using points of `B` as the sample alphabet. -/
theorem blockRegular_subtype (B : Finset ℤ) (m l : ℕ)
    (hreg : ∀ k : ℕ, k ≤ l → UniformOn B (blockIndex m l k))
    (k : ℕ) (hk : k ≤ l) :
    UniformOn (univ : Finset B) (fun x : B => blockIndex m l k x) := by
  intro x _ y _
  simp only [cell]
  rw [subtype_filter_card B (fun z : ℤ => blockIndex m l k z = blockIndex m l k x),
    subtype_filter_card B (fun z : ℤ => blockIndex m l k z = blockIndex m l k y)]
  exact hreg k hk x x.property y y.property

end Submission.Obl.br3_regular_iterated_sumset_saturation
