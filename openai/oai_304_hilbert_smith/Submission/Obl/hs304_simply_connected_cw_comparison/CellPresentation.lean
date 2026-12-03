import Submission.Obl.hs304_sset_realization_cw.DiskCells

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Metric Set Topology

namespace Submission.Obl.hs304_simply_connected_cw_comparison.CellPresentation

abbrev OpenBall (n : ℕ) := ↥(ball (0 : Fin n → ℝ) 1)
abbrev ClosedBall (n : ℕ) := ↥(closedBall (0 : Fin n → ℝ) 1)

def openCharacteristic {X : Type} [TopologicalSpace X] {n : ℕ}
    (f : C(ClosedBall n, X)) (a : OpenBall n) : X :=
  f ⟨a.val, ball_subset_closedBall a.property⟩

/-- Characteristic-map data for the skeletal construction. -/
structure Data (X : Type) [TopologicalSpace X] where
  cell : ℕ → Type
  characteristic (n : ℕ) (c : cell n) : C(ClosedBall n, X)
  embedding (n : ℕ) (c : cell n) : IsEmbedding (openCharacteristic (characteristic n c))
  disjoint : (univ : Set (Σ n, cell n)).PairwiseDisjoint
    (fun nc ↦ range (openCharacteristic (characteristic nc.1 nc.2)))
  finiteBoundary (n : ℕ) (c : cell n) : ∃ I : Π m, Finset (cell m),
    ∀ a : ↥(sphere (0 : Fin n → ℝ) 1),
      characteristic n c ⟨a.val, sphere_subset_closedBall a.property⟩ ∈
        ⋃ (m < n) (j ∈ I m), range (characteristic m j)
  closed_iff (A : Set X) : IsClosed A ↔
    ∀ (n : ℕ) (c : cell n), IsClosed ((characteristic n c) ⁻¹' A)
  cover : ⋃ (n : ℕ) (c : cell n), range (characteristic n c) = univ

/-- Use the accepted o089 disk-cell constructor. -/
def Data.toDiskCellPresentation {X : Type} [TopologicalSpace X] (P : Data X) :
    Submission.Obl.hs304_sset_realization_cw.DiskCellPresentation X P.cell where
  characteristic := P.characteristic
  embedding := P.embedding
  disjoint := P.disjoint
  boundary n c := by
    obtain ⟨I, hI⟩ := P.finiteBoundary n c
    refine ⟨I, fun a ha ↦ ?_⟩
    exact hI ⟨a.val, ha⟩
  closed A h := (P.closed_iff A).mpr h
  cover := P.cover

/-- The classical CW structure supplied by the accepted generic constructor. -/
@[instance_reducible]
def Data.toCWComplex {X : Type} [TopologicalSpace X] (P : Data X) :
    CWComplex (univ : Set X) :=
  P.toDiskCellPresentation.cwComplex

end Submission.Obl.hs304_simply_connected_cw_comparison.CellPresentation
