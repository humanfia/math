import Submission.Obl.hs304_cw_universal_cover_exists.UniversalCover
import Submission.Obl.hs304_cw_universal_cover_exists.CWQuotient
import Submission.Obl.hs304_cw_universal_cover_exists.CWLocalBridge
import Submission.Obl.hs304_cw_universal_cover_exists.FiniteLocalContractibility

/-! # Packaging the covering of a CW space as an object of `TopCat` -/

namespace Submission.Obl.hs304_cw_universal_cover_exists

/-- The only remaining geometric input for the CW covering theorem is the
semilocal nullhomotopy of based loops. -/
theorem cw_cover_of_semilocal (C : TopCat.{0}) (hpc : PathConnectedSpace C)
    (hhaus : T2Space C) (hcw : Nonempty (Topology.CWComplex (Set.univ : Set C)))
    (hlocal : ∀ x : C, ∃ U : Set C, IsOpen U ∧ x ∈ U ∧
      ∀ γ : Path x x, (∀ t, γ t ∈ U) → γ.Homotopic (Path.refl x)) :
    ∃ W : TopCat.{0}, SimplyConnectedSpace W ∧
      ∃ p : ContinuousMap W C, IsCoveringMap p ∧ Function.Surjective p := by
  let : PathConnectedSpace C := hpc
  let : T2Space C := hhaus
  let : Topology.CWComplex (Set.univ : Set C) := Classical.choice hcw
  let : LocallyPathConnectedSpace C := cw_locallyPathConnected_via_quotient C
  obtain ⟨W, tW, hW, p, hp, hs⟩ := exists_simplyConnected_cover C hlocal
  let : TopologicalSpace W := tW
  exact ⟨TopCat.of W, hW, p, hp, hs⟩

/-- The full covering theorem follows from the two local geometric CW facts. -/
theorem cw_cover_of_finite_local_and_neighborhood_retract
    (hfinite : ∀ (X : Type) [TopologicalSpace X] [T2Space X] (E : Set X)
      [Topology.CWComplex E], Topology.CWComplex.Finite E → LocallyContractibleSpace E)
    (hneigh : ∀ (C : TopCat.{0}) [T2Space C]
      [Topology.CWComplex (Set.univ : Set C)]
      (E : Topology.CWComplex.Subcomplex (Set.univ : Set C)),
      Topology.CWComplex.Finite (E : Set C) →
      ∃ (N : Set C) (hEN : (E : Set C) ⊆ N), IsOpen N ∧
        ∃ r : ContinuousMap N (E : Set C),
          r.comp (ContinuousMap.inclusion hEN) = ContinuousMap.id (E : Set C) ∧
          (ContinuousMap.subtypeVal N).Homotopic
            ((ContinuousMap.subtypeVal (E : Set C)).comp r)) :
    ∀ C : TopCat.{0}, PathConnectedSpace C → T2Space C →
      Nonempty (Topology.CWComplex (Set.univ : Set C)) →
      ∃ W : TopCat.{0}, SimplyConnectedSpace W ∧
        ∃ p : ContinuousMap W C, IsCoveringMap p ∧ Function.Surjective p := by
  intro C hpc hhaus hcw
  let : T2Space C := hhaus
  let : Topology.CWComplex (Set.univ : Set C) := Classical.choice hcw
  exact cw_cover_of_semilocal C hpc hhaus hcw
    (cw_semilocal_of_finite_local_and_neighborhood_retract hfinite hneigh C)

/-- With finite CW local contractibility proved, only the neighborhood retraction
onto finite subcomplexes remains as geometric input. -/
theorem cw_cover_of_neighborhood_retract
    (hneigh : ∀ (C : TopCat.{0}) [T2Space C]
      [Topology.CWComplex (Set.univ : Set C)]
      (E : Topology.CWComplex.Subcomplex (Set.univ : Set C)),
      Topology.CWComplex.Finite (E : Set C) →
      ∃ (N : Set C) (hEN : (E : Set C) ⊆ N), IsOpen N ∧
        ∃ r : ContinuousMap N (E : Set C),
          r.comp (ContinuousMap.inclusion hEN) = ContinuousMap.id (E : Set C) ∧
          (ContinuousMap.subtypeVal N).Homotopic
            ((ContinuousMap.subtypeVal (E : Set C)).comp r)) :
    ∀ C : TopCat.{0}, PathConnectedSpace C → T2Space C →
      Nonempty (Topology.CWComplex (Set.univ : Set C)) →
      ∃ W : TopCat.{0}, SimplyConnectedSpace W ∧
        ∃ p : ContinuousMap W C, IsCoveringMap p ∧ Function.Surjective p := by
  apply cw_cover_of_finite_local_and_neighborhood_retract ?_ hneigh
  intro X instTop instHaus E instCW hE
  let : Topology.CWComplex.Finite E := hE
  exact finite_cw_locallyContractible E

end Submission.Obl.hs304_cw_universal_cover_exists
