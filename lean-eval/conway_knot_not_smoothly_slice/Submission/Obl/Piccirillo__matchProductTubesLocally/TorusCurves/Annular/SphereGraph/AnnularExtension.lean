-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/TorusCurves/Annular/SphereGraph/AnnularExtension.lean.
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.JordanClosed
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph.AnnularCells
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph.AnnularGraph
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph.BoundaryGluing
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph.CutAnnulus
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph.JordanExtension

noncomputable section

local notation "E2" => EuclideanSpace ℝ (Fin 2)

namespace Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph
open Set Metric
open _root_.Schoenflies hiding Plane IsArc IsArcBetween IsLoop IsJordanCurve Piece
open _root_.Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.Schoenflies
namespace CutAnnulus
variable {f g : Plane ≃ₜ Plane} {p q p' q' : Plane} {R R' : ℝ}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.CutAnnulus.extend_boundary_matching, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/AnnularExtension.lean:11-49, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Set Metric Schoenflies | namespace CutAnnulus | variable {f g : Plane ≃ₜ Plane} {p q p' q' : Plane} {R R' : ℝ}
/-- Fill the two annular faces while retaining a prescribed inner-disk map. -/
theorem extend_boundary_matching
    (D : CutAnnulus f p q R) (D' : CutAnnulus g p' q' R')
    (b : (⋃ i, D.boundary i) ≃ₜ (⋃ i, D'.boundary i))
    (hb : ∀ i (x : ⋃ i, D.boundary i),
      (x : Plane) ∈ D.boundary i ↔ (b x : Plane) ∈ D'.boundary i)
    (e₀ : D.cell 0 ≃ₜ D'.cell 0)
    (he₀ : ∀ x (hx : x ∈ D.boundary 0),
      (e₀ ⟨x, Or.inl hx⟩ : Plane) = b ⟨x, mem_iUnion.mpr ⟨0, hx⟩⟩) :
    ∃ E : (⋃ i, D.cell i) ≃ₜ (⋃ i, D'.cell i),
      (∀ x : D.cell 0, (E ⟨x, mem_iUnion.mpr ⟨0, x.property⟩⟩ : Plane) = e₀ x) ∧
      (∀ i x (hx : x ∈ D.boundary i),
        (E ⟨x, mem_iUnion.mpr ⟨i, Or.inl hx⟩⟩ : Plane) =
          b ⟨x, mem_iUnion.mpr ⟨i, hx⟩⟩) := by
  classical
  let bi (i : Fin 3) : D.boundary i ≃ₜ D'.boundary i :=
    restrict_subset_homeomorph b
      (fun _ hx => mem_iUnion.mpr ⟨i, hx⟩)
      (fun _ hx => mem_iUnion.mpr ⟨i, hx⟩) (hb i)
  have hex (i : Fin 3) :=
    exists_jordan_closed_extension (D.jordan_boundary i) (D'.jordan_boundary i) (bi i)
  choose e he using hex
  let Ecell : (i : Fin 3) → D.cell i ≃ₜ D'.cell i :=
    Fin.cases e₀ (Fin.cases (e 1) (Fin.cases (e 2) (fun i => Fin.elim0 i)))
  have hEcell : ∀ i x (hx : x ∈ D.boundary i),
      (Ecell i ⟨x, Or.inl hx⟩ : Plane) = b ⟨x, mem_iUnion.mpr ⟨i, hx⟩⟩ := by
    intro i x hx
    fin_cases i
    · exact he₀ x hx
    · exact he 1 ⟨x, hx⟩
    · exact he 2 ⟨x, hx⟩
  obtain ⟨E, hE⟩ := glue_cells_on_boundary D.cell D'.cell D.boundary D'.boundary
    D.cell_compact (fun _ _ hx => Or.inl hx) D.cell_inter_boundary D'.cell_inter_boundary
    b hb Ecell hEcell
  refine ⟨E, ?_, ?_⟩
  · intro x
    exact hE 0 x
  · intro i x hx
    exact (hE i ⟨x, Or.inl hx⟩).trans (hEcell i x hx)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.CutAnnulus.extend_graph_matching, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/AnnularExtension.lean:51-73, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Set Metric Schoenflies | namespace CutAnnulus | variable {f g : Plane ≃ₜ Plane} {p q p' q' : Plane} {R R' : ℝ}
/-- A matching of the six arcs extends over all three cells, with an already
specified map on the inner cell. -/
theorem extend_graph_matching
    (D : CutAnnulus f p q R) (D' : CutAnnulus g p' q' R')
    (b : (⋃ i, D.edge i) ≃ₜ (⋃ i, D'.edge i))
    (hb : ∀ i (x : ⋃ i, D.edge i),
      (x : Plane) ∈ D.edge i ↔ (b x : Plane) ∈ D'.edge i)
    (e₀ : D.cell 0 ≃ₜ D'.cell 0)
    (he₀ : ∀ x (hx : x ∈ D.boundary 0),
      (e₀ ⟨x, Or.inl hx⟩ : Plane) =
        b ⟨x, D.boundary_union ▸ mem_iUnion.mpr ⟨0, hx⟩⟩) :
    ∃ E : (⋃ i, D.cell i) ≃ₜ (⋃ i, D'.cell i),
      (∀ x : D.cell 0, (E ⟨x, mem_iUnion.mpr ⟨0, x.property⟩⟩ : Plane) = e₀ x) ∧
      (∀ i x (hx : x ∈ D.boundary i),
        (E ⟨x, mem_iUnion.mpr ⟨i, Or.inl hx⟩⟩ : Plane) =
          b ⟨x, D.boundary_union ▸ mem_iUnion.mpr ⟨i, hx⟩⟩) := by
  let b' := (Homeomorph.setCongr D.boundary_union).trans
    (b.trans (Homeomorph.setCongr D'.boundary_union.symm))
  have hb' : ∀ i (x : ⋃ i, D.boundary i),
      (x : Plane) ∈ D.boundary i ↔ (b' x : Plane) ∈ D'.boundary i := by
    intro i x
    exact D.boundary_mem_iff_of_edges D' b hb i ⟨x, D.boundary_union ▸ x.property⟩
  exact D.extend_boundary_matching D' b' hb' e₀ he₀

end CutAnnulus
end Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph

