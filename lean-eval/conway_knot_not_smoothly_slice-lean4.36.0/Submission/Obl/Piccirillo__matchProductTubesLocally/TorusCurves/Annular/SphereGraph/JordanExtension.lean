-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/TorusCurves/Annular/SphereGraph/JordanExtension.lean.
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.JordanClosed
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph.Annulus
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph.JordanDisk
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph.Schoenflies

noncomputable section

local notation "E2" => EuclideanSpace ℝ (Fin 2)

namespace Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph
open Set
open _root_.Schoenflies hiding Plane IsArc IsArcBetween IsLoop IsJordanCurve Piece
open _root_.Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.Schoenflies

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.isCompact_jordan_closed, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/JordanExtension.lean:8-12, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Set Schoenflies
/-- The closed region of a Jordan curve is compact. -/
theorem isCompact_jordan_closed {C : Set Plane} (hC : IsJordanCurve C) :
    IsCompact (C ∪ inside C) := by
  rw [← closure_inside_eq hC]
  exact (jordan_curve_isSeparating hC).isBounded_inside.isCompact_closure

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.exists_jordan_closed_extension, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/JordanExtension.lean:14-32, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Set Schoenflies
/-- Extend a prescribed boundary homeomorphism over the closed Jordan regions. -/
theorem exists_jordan_closed_extension {C D : Set Plane}
    (hC : IsJordanCurve C) (hD : IsJordanCurve D) (b : C ≃ₜ D) :
    ∃ e : ↥(C ∪ inside C) ≃ₜ ↥(D ∪ inside D),
      ∀ x : C, (e ⟨x, Or.inl x.property⟩ : Plane) = b x := by
  obtain ⟨F, hF⟩ := jordan_schoenflies_of_homeomorph hC hD b
  have hFC : F '' C = D := by
    apply Subset.antisymm
    · rintro y ⟨x, hx, rfl⟩
      rw [hF ⟨x, hx⟩]
      exact (b ⟨x, hx⟩).property
    · intro y hy
      obtain ⟨x, hx⟩ := b.surjective ⟨y, hy⟩
      exact ⟨x, x.property, (hF x).trans (congrArg Subtype.val hx)⟩
  have hFclosed : F '' (C ∪ inside C) = D ∪ inside D := by
    rw [image_union, image_inside, hFC]
  refine ⟨(F.image (C ∪ inside C)).trans (Homeomorph.setCongr hFclosed), ?_⟩
  intro x
  exact hF x

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.not_mem_open_of_mem_closure, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/JordanExtension.lean:34-40, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Set Schoenflies
/-- An open region disjoint from a set cannot contain a point of its closure. -/
theorem not_mem_open_of_mem_closure {X : Type*} [TopologicalSpace X]
    {A U : Set X} (hU : IsOpen U) (hAU : Disjoint A U) {x : X} (hx : x ∈ closure A) :
    x ∉ U := by
  intro hxU
  obtain ⟨y, hyU, hyA⟩ := mem_closure_iff.mp hx U hU hxU
  exact disjoint_left.mp hAU hyA hyU

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.jordan_boundary_not_inside, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/JordanExtension.lean:42-50, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Set Schoenflies
/-- Disjoint Jordan interiors have no boundary point inside the other region. -/
theorem jordan_boundary_not_inside {C D : Set Plane} (hC : IsJordanCurve C)
    (hD : IsJordanCurve D) (hdis : Disjoint (inside C) (inside D)) :
    Disjoint C (inside D) := by
  apply disjoint_left.mpr
  intro x hx
  apply not_mem_open_of_mem_closure (jordan_curve_isSeparating hD).isOpen_inside hdis
  rw [closure_inside_eq hC]
  exact Or.inl hx

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.jordan_closed_inter_subset_boundary, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/JordanExtension.lean:52-60, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Set Schoenflies
/-- Closed Jordan regions with disjoint interiors can meet only in both boundaries. -/
theorem jordan_closed_inter_subset_boundary {C D : Set Plane} (hC : IsJordanCurve C)
    (hD : IsJordanCurve D) (hdis : Disjoint (inside C) (inside D)) :
    (C ∪ inside C) ∩ (D ∪ inside D) ⊆ C ∩ D := by
  rintro x ⟨hxC | hxC, hxD | hxD⟩
  · exact ⟨hxC, hxD⟩
  · exact False.elim (disjoint_left.mp (jordan_boundary_not_inside hC hD hdis) hxC hxD)
  · exact False.elim (disjoint_left.mp (jordan_boundary_not_inside hD hC hdis.symm) hxD hxC)
  · exact False.elim (disjoint_left.mp hdis hxC hxD)

end Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph

