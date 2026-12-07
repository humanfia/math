-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Surgery/PairedIndex.lean.
-- Adapted from o150/x0392 at 715ed45, Surgery/PairedIndex.lean.
-- Adapted from LOT o011, branch x0254, 8fc1d1d, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Markov/Meridian/PairedIndex.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.PairedRegions

/-! Indexing the actual source components by an unordered orbit and a sheet. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian

open Function

noncomputable section

universe u

structure PairedIndex (V : Type u) (mate : V → V) where
  Orbit : Type u
  name : Orbit × Bool ≃ V
  flip : ∀ i, mate (name i) = name (partner Orbit i)

variable {V : Type u} {mate : V → V}

theorem PairedIndex.finite_orbit (A : PairedIndex V mate) [Finite V] : Finite A.Orbit :=
  Finite.of_injective (fun i : A.Orbit => A.name (i,true)) (fun _ _ h => congrArg Prod.fst (A.name.injective h))

/-- A fixed-point-free involution has one representative in each orbit,
and flipping the Boolean sheet recovers the original partner map. -/
theorem has_paired_index [Finite V] (inv : Involutive mate) (free : ∀ i, mate i ≠ i) :
    Nonempty (PairedIndex V mate) := by
  classical
  let := Fintype.ofFinite V
  let rank := Fintype.equivFin V
  let O := {v : V // rank v < rank (mate v)}
  let f (i : O × Bool) := if i.2 then i.1.val else mate i.1.val
  have opposite (a b : O) : a.val ≠ mate b.val := by
    intro e
    have eq : mate a.val = b.val := (congrArg mate e).trans (inv _)
    exact (not_lt_of_ge b.property.le) (e ▸ eq ▸ a.property)
  have inj : Injective f := by
    rintro ⟨a,s⟩ ⟨b,t⟩ eq
    cases s <;> cases t
    · exact Prod.ext (Subtype.ext (inv.injective eq)) rfl
    · exact (opposite b a eq.symm).elim
    · exact (opposite a b eq).elim
    · exact Prod.ext (Subtype.ext eq) rfl
  have surj : Surjective f := by
    intro v
    by_cases h : rank v < rank (mate v)
    · exact ⟨(⟨v,h⟩,true),rfl⟩
    · have ne : rank (mate v) ≠ rank v := fun e => free v (rank.injective e)
      have less : rank (mate v) < rank (mate (mate v)) := by rw [inv]; exact lt_of_le_of_ne (le_of_not_gt h) ne
      exact ⟨(⟨mate v,less⟩,false),inv v⟩
  refine ⟨⟨O,Equiv.ofBijective f ⟨inj,surj⟩,?_⟩⟩
  rintro ⟨a,s⟩
  cases s
  · exact inv _
  · rfl

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian
