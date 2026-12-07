import Mathlib.GroupTheory.PGroup
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# Finite-group front end for the Shafarevich--Koch bound

This file isolates the elementary reductions at the start of the selected
node.  The relative Galois group of a number-field Galois extension is
finite; a finite `3`-group has odd order, and therefore the extension is
unramified at every infinite place.  The subsingleton group case contributes
no positive-degree cohomology.
-/

namespace Submission.ShafarevichKoch

noncomputable section

/-- Positive-degree cohomology vanishes for a subsingleton group, so the
required numerical bound is immediate in that case. -/
theorem cohomology_bound_of_subsingleton
    (G : Type) [Group G] [Subsingleton G] :
    Module.finrank (ZMod 3)
        (groupCohomology.H2 (Rep.trivial (ZMod 3) G (ZMod 3))) ≤
      Module.finrank (ZMod 3)
          (groupCohomology.H1 (Rep.trivial (ZMod 3) G (ZMod 3))) + 2 := by
  have hH2 := isZero_groupCohomology_succ_of_subsingleton
    (Rep.trivial (ZMod 3) G (ZMod 3)) 1
  let _ : Subsingleton
      (groupCohomology.H2 (Rep.trivial (ZMod 3) G (ZMod 3))) :=
    ModuleCat.subsingleton_of_isZero hH2
  rw [Module.finrank_zero_of_subsingleton]
  exact Nat.zero_le _

/-- A finite `3`-group has odd cardinality. -/
theorem card_odd_of_isPGroup_three
    (G : Type) [Group G] [Finite G]
    (hG : IsPGroup 3 G) : Odd (Nat.card G) := by
  obtain ⟨n, hn⟩ := hG.exists_card_eq
  rw [hn]
  exact Odd.pow (by decide)

/-- The relative degree of a Galois `3`-extension is odd. -/
theorem finrank_odd_of_isPGroup_three
    (F L : Type) [Field F] [Field L] [NumberField F] [NumberField L]
    [Algebra F L] [IsGalois F L]
    (hG : IsPGroup 3 (L ≃ₐ[F] L)) : Odd (Module.finrank F L) := by
  rw [← IsGalois.card_aut_eq_finrank]
  exact card_odd_of_isPGroup_three (L ≃ₐ[F] L) hG

/-- Odd order rules out ramification at real infinite places. -/
theorem infinitePlaces_unramified_of_isPGroup_three
    (F L : Type) [Field F] [Field L] [NumberField F] [NumberField L]
    [Algebra F L] [IsGalois F L]
    (hG : IsPGroup 3 (L ≃ₐ[F] L)) :
    IsUnramifiedAtInfinitePlaces F L := by
  apply IsUnramifiedAtInfinitePlaces_of_odd_card_aut
  exact card_odd_of_isPGroup_three (L ≃ₐ[F] L) hG

end

end Submission.ShafarevichKoch
