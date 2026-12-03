import Mathlib

/-! # A CW space as a quotient of its characteristic closed disks -/

open Set Topology Metric

namespace Submission.Obl.hs304_cw_universal_cover_exists

universe u

variable (X : Type u) [TopologicalSpace X] [Topology.CWComplex (univ : Set X)]

open Topology.CWComplex

/-- The coproduct of all characteristic closed disks. -/
abbrev CharacteristicDisks :=
  Σ c : Σ n, cell (univ : Set X) n, closedBall (0 : Fin c.1 → ℝ) 1

/-- Evaluation by the characteristic map of the selected cell. -/
def characteristicMap (z : CharacteristicDisks X) : X := map z.1.1 z.1.2 z.2

theorem continuous_characteristicMap : Continuous (characteristicMap X) := by
  apply continuous_sigma
  intro c
  exact (continuousOn c.1 c.2).domRestrict

theorem surjective_characteristicMap : Function.Surjective (characteristicMap X) := by
  intro x
  have hx : x ∈ ⋃ (n : ℕ) (c : cell (univ : Set X) n), closedCell (C := (univ : Set X)) n c := by
    rw [Topology.CWComplex.union]
    exact mem_univ x
  obtain ⟨n, c, z, hz, rfl⟩ := mem_iUnion.mp hx |>.imp fun c hc => mem_iUnion.mp hc
  exact ⟨⟨⟨n, c⟩, ⟨z, hz⟩⟩, rfl⟩

theorem isQuotientMap_characteristicMap [T2Space X] :
    IsQuotientMap (characteristicMap X) := by
  apply isQuotientMap_iff_isClosed.mpr
  refine ⟨surjective_characteristicMap X, ?_⟩
  intro A
  constructor
  · exact fun h => h.preimage (continuous_characteristicMap X)
  · intro hA
    apply (Topology.CWComplex.closed (univ : Set X) A (subset_univ _)).mpr
    intro n c
    let f : closedBall (0 : Fin n → ℝ) 1 → X := fun z => map n c z
    have hf : Continuous f := (continuousOn n c).domRestrict
    have hpre : IsClosed (f ⁻¹' A) :=
      hA.preimage (continuous_sigmaMk (i := (⟨n, c⟩ : Σ n, cell (univ : Set X) n)))
    have him : f '' (f ⁻¹' A) = A ∩ closedCell (C := (univ : Set X)) n c := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨hz, z, z.2, rfl⟩
      · rintro ⟨hx, z, hz, rfl⟩
        exact ⟨⟨z, hz⟩, hx, rfl⟩
    rw [← him]
    exact (hpre.isCompact.image hf).isClosed

/-- A Hausdorff CW space is locally path connected. -/
theorem cw_locallyPathConnected_via_quotient [T2Space X] : LocallyPathConnectedSpace X := by
  let (n : ℕ) : LocallyPathConnectedSpace (closedBall (0 : Fin n → ℝ) 1) :=
    (convex_closedBall (0 : Fin n → ℝ) 1).locallyPathConnectedSpace
  exact (isQuotientMap_characteristicMap X).locallyPathConnectedSpace

end Submission.Obl.hs304_cw_universal_cover_exists
