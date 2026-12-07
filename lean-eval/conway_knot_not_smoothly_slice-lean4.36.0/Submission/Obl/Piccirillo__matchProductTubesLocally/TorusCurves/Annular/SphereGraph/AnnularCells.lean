-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/TorusCurves/Annular/SphereGraph/AnnularCells.lean.
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.JordanClosed
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph.AnnularCuts
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph.CutAnnulus
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph.JordanDisk
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph.JordanExtension
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph.Theta

noncomputable section

local notation "E2" => EuclideanSpace ℝ (Fin 2)

namespace Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph
open Set Metric
open _root_.Schoenflies hiding Plane IsArc IsArcBetween IsLoop IsJordanCurve Piece
open _root_.Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.Schoenflies
namespace CutAnnulus
variable {f : Plane ≃ₜ Plane} {p q : Plane} {R : ℝ}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.CutAnnulus.boundary, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/AnnularCells.lean:12-16, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Set Metric Schoenflies | namespace CutAnnulus | variable {f : Plane ≃ₜ Plane} {p q : Plane} {R : ℝ}
/-- The inner disk boundary followed by the two cut-annulus face boundaries. -/
def boundary (D : CutAnnulus f p q R) : Fin 3 → Set Plane :=
  ![f '' sphere 0 1,
    D.outer₀ ∪ (D.spoke₀.carrier ∪ D.inner₀ ∪ D.spoke₁.carrier),
    (D.spoke₀.carrier ∪ D.outer₁ ∪ D.spoke₁.carrier) ∪ D.inner₁]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.CutAnnulus.cell, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/AnnularCells.lean:18-20, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Set Metric Schoenflies | namespace CutAnnulus | variable {f : Plane ≃ₜ Plane} {p q : Plane} {R : ℝ}
/-- The three closed Jordan cells. -/
def cell (D : CutAnnulus f p q R) (i : Fin 3) : Set Plane :=
  D.boundary i ∪ inside (D.boundary i)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.CutAnnulus.jordan_boundary, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/AnnularCells.lean:22-27, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Set Metric Schoenflies | namespace CutAnnulus | variable {f : Plane ≃ₜ Plane} {p q : Plane} {R : ℝ}
theorem jordan_boundary (D : CutAnnulus f p q R) (i : Fin 3) :
    IsJordanCurve (D.boundary i) := by
  fin_cases i
  · exact isJordanCurve_image isJordanCurve_sphere f
  · exact D.jordan₀
  · exact D.jordan₁

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.CutAnnulus.inside_boundary_zero, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/AnnularCells.lean:29-32, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Set Metric Schoenflies | namespace CutAnnulus | variable {f : Plane ≃ₜ Plane} {p q : Plane} {R : ℝ}
theorem inside_boundary_zero (D : CutAnnulus f p q R) :
    inside (D.boundary 0) = f '' ball 0 1 := by
  change inside (f '' sphere (0 : Plane) 1) = _
  rw [← image_inside, inside_sphere]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.CutAnnulus.cell_zero, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/AnnularCells.lean:34-36, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Set Metric Schoenflies | namespace CutAnnulus | variable {f : Plane ≃ₜ Plane} {p q : Plane} {R : ℝ}
theorem cell_zero (D : CutAnnulus f p q R) : D.cell 0 = f '' closedBall 0 1 := by
  change f '' sphere 0 1 ∪ inside (D.boundary 0) = _
  rw [D.inside_boundary_zero, ← image_union, sphere_union_ball]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.CutAnnulus.cell_compact, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/AnnularCells.lean:38-39, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Set Metric Schoenflies | namespace CutAnnulus | variable {f : Plane ≃ₜ Plane} {p q : Plane} {R : ℝ}
theorem cell_compact (D : CutAnnulus f p q R) (i : Fin 3) : IsCompact (D.cell i) :=
  isCompact_jordan_closed (D.jordan_boundary i)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.CutAnnulus.cell_cover, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/AnnularCells.lean:41-70, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Set Metric Schoenflies | namespace CutAnnulus | variable {f : Plane ≃ₜ Plane} {p q : Plane} {R : ℝ}
theorem cell_cover (D : CutAnnulus f p q R)
    (hfull : f '' closedBall 0 1 ⊆ closedBall 0 R) :
    (⋃ i, D.cell i) = closedBall 0 R := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    fin_cases i
    · change x ∈ D.cell 0 at hi
      rw [D.cell_zero] at hi
      exact hfull hi
    · have hx' : x ∈ closedBall 0 R \ (f '' ball 0 1) := by
        rw [D.cover]
        exact Or.inl hi
      exact hx'.1
    · have hx' : x ∈ closedBall 0 R \ (f '' ball 0 1) := by
        rw [D.cover]
        exact Or.inr hi
      exact hx'.1
  · intro hx
    by_cases hin : x ∈ f '' ball 0 1
    · apply mem_iUnion.mpr
      refine ⟨0, ?_⟩
      rw [D.cell_zero]
      exact image_mono ball_subset_closedBall hin
    · have hx' : x ∈ closedBall 0 R \ (f '' ball 0 1) := ⟨hx, hin⟩
      rw [D.cover] at hx'
      rcases hx' with h | h
      · exact mem_iUnion.mpr ⟨1, h⟩
      · exact mem_iUnion.mpr ⟨2, h⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.CutAnnulus.interiors_disjoint, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/AnnularCells.lean:72-110, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Set Metric Schoenflies | namespace CutAnnulus | variable {f : Plane ≃ₜ Plane} {p q : Plane} {R : ℝ}
theorem interiors_disjoint (D : CutAnnulus f p q R) :
    ∀ i j : Fin 3, i ≠ j → Disjoint (inside (D.boundary i)) (inside (D.boundary j)) := by
  have h01 : Disjoint (inside (D.boundary 0)) (inside (D.boundary 1)) := by
    rw [D.inside_boundary_zero]
    apply disjoint_left.mpr
    intro x hx hy
    have hx' : x ∈ closedBall 0 R \ (f '' ball 0 1) := by
      rw [D.cover]
      exact Or.inl (Or.inr hy)
    exact hx'.2 hx
  have h02 : Disjoint (inside (D.boundary 0)) (inside (D.boundary 2)) := by
    rw [D.inside_boundary_zero]
    apply disjoint_left.mpr
    intro x hx hy
    have hx' : x ∈ closedBall 0 R \ (f '' ball 0 1) := by
      rw [D.cover]
      exact Or.inr (Or.inr hy)
    exact hx'.2 hx
  have h12 : Disjoint (inside (D.boundary 1)) (inside (D.boundary 2)) := by
    apply disjoint_left.mpr
    intro x hx hy
    have hx' : x ∈ D.spoke₀.carrier ∪ D.spoke₁.carrier := by
      rw [← D.intersection]
      exact ⟨Or.inr hx, Or.inr hy⟩
    apply inside_subset_compl hx
    rcases hx' with hs | ht
    · exact Or.inr (Or.inl (Or.inl hs))
    · exact Or.inr (Or.inr ht)
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact h01
  · exact h02
  · exact h01.symm
  · exact False.elim (hij rfl)
  · exact h12
  · exact h02.symm
  · exact h12.symm
  · exact False.elim (hij rfl)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.CutAnnulus.cell_inter_boundary, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/AnnularCells.lean:112-115, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Set Metric Schoenflies | namespace CutAnnulus | variable {f : Plane ≃ₜ Plane} {p q : Plane} {R : ℝ}
theorem cell_inter_boundary (D : CutAnnulus f p q R) (i j : Fin 3) (hij : i ≠ j) :
    D.cell i ∩ D.cell j ⊆ D.boundary i ∩ D.boundary j :=
  jordan_closed_inter_subset_boundary (D.jordan_boundary i) (D.jordan_boundary j)
    (D.interiors_disjoint i j hij)

end CutAnnulus
end Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph

