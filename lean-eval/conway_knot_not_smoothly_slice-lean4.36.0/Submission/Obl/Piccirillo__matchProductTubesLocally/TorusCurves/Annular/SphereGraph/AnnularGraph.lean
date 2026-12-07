-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/TorusCurves/Annular/SphereGraph/AnnularGraph.lean.
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.JordanClosed
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph.AnnularCells
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph.AnnularCuts
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph.ArcMatching
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph.CutAnnulus

noncomputable section

local notation "E2" => EuclideanSpace ℝ (Fin 2)

namespace Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph
open Set Metric
open _root_.Schoenflies hiding Plane IsArc IsArcBetween IsLoop IsJordanCurve Piece
open _root_.Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.Schoenflies
namespace CutAnnulus
variable {f : Plane ≃ₜ Plane} {p q : Plane} {R : ℝ}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.CutAnnulus.vertex, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/AnnularGraph.lean:12-13, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Set Metric Schoenflies | namespace CutAnnulus | variable {f : Plane ≃ₜ Plane} {p q : Plane} {R : ℝ}
def vertex (D : CutAnnulus f p q R) : Fin 4 → Plane :=
  ![f p, f q, D.spoke₀.endpoint, D.spoke₁.endpoint]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.CutAnnulus.edge, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/AnnularGraph.lean:15-16, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Set Metric Schoenflies | namespace CutAnnulus | variable {f : Plane ≃ₜ Plane} {p q : Plane} {R : ℝ}
def edge (D : CutAnnulus f p q R) : Fin 6 → Set Plane :=
  ![D.inner₀, D.inner₁, D.spoke₀.carrier, D.spoke₁.carrier, D.outer₀, D.outer₁]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.CutAnnulus.edgeStart, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/AnnularGraph.lean:18-18, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Set Metric Schoenflies | namespace CutAnnulus | variable {f : Plane ≃ₜ Plane} {p q : Plane} {R : ℝ}
def edgeStart : Fin 6 → Fin 4 := ![0, 0, 0, 1, 2, 2]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.CutAnnulus.edgeEnd, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/AnnularGraph.lean:19-19, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Set Metric Schoenflies | namespace CutAnnulus | variable {f : Plane ≃ₜ Plane} {p q : Plane} {R : ℝ}
def edgeEnd : Fin 6 → Fin 4 := ![1, 1, 2, 3, 3, 3]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.CutAnnulus.edge_arc, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/AnnularGraph.lean:21-29, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Set Metric Schoenflies | namespace CutAnnulus | variable {f : Plane ≃ₜ Plane} {p q : Plane} {R : ℝ}
theorem edge_arc (D : CutAnnulus f p q R) (i : Fin 6) :
    IsArcBetween (D.edge i) (D.vertex (edgeStart i)) (D.vertex (edgeEnd i)) := by
  fin_cases i
  · exact D.inner_cut.fst
  · exact D.inner_cut.snd
  · exact D.spoke₀.isArc D.p_unit
  · exact D.spoke₁.isArc D.q_unit
  · exact D.outer_cut.fst
  · exact D.outer_cut.snd

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.CutAnnulus.inner_outer_disjoint, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/AnnularGraph.lean:31-35, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Set Metric Schoenflies | namespace CutAnnulus | variable {f : Plane ≃ₜ Plane} {p q : Plane} {R : ℝ}
theorem inner_outer_disjoint (D : CutAnnulus f p q R) :
    Disjoint (f '' sphere 0 1) (sphere 0 R) := by
  apply disjoint_left.mpr
  intro x hx hy
  exact (mem_ball_zero_iff.mp (D.inner_subset_ball hx)).ne (mem_sphere_zero_iff_norm.mp hy)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.CutAnnulus.vertex_injective, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/AnnularGraph.lean:37-50, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Set Metric Schoenflies | namespace CutAnnulus | variable {f : Plane ≃ₜ Plane} {p q : Plane} {R : ℝ}
theorem vertex_injective (D : CutAnnulus f p q R) : Function.Injective D.vertex := by
  have hp : f p ∈ f '' sphere 0 1 := mem_image_of_mem _ (mem_sphere_zero_iff_norm.mpr D.p_unit)
  have hq : f q ∈ f '' sphere 0 1 := mem_image_of_mem _ (mem_sphere_zero_iff_norm.mpr D.q_unit)
  have hn : ∀ x ∈ f '' sphere 0 1, ∀ y ∈ sphere (0 : Plane) R, x ≠ y := by
    intro x hx y hy hxy
    exact disjoint_left.mp D.inner_outer_disjoint hx (hxy.symm ▸ hy)
  have h01 : f p ≠ f q := fun h => D.points_ne (f.injective h)
  have h02 := hn _ hp _ D.spoke₀.endpoint_mem_sphere
  have h03 := hn _ hp _ D.spoke₁.endpoint_mem_sphere
  have h12 := hn _ hq _ D.spoke₀.endpoint_mem_sphere
  have h13 := hn _ hq _ D.spoke₁.endpoint_mem_sphere
  have h23 := D.spoke₀.endpoints_ne D.spoke₁ D.p_unit D.q_unit D.points_ne
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [vertex]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.CutAnnulus.edge_meet, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/AnnularGraph.lean:52-96, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Set Metric Schoenflies | namespace CutAnnulus | variable {f : Plane ≃ₜ Plane} {p q : Plane} {R : ℝ}
/-- Distinct edges of the six-edge cut-annulus graph meet only at their ends. -/
theorem edge_meet (D : CutAnnulus f p q R) :
    ∀ i j : Fin 6, i ≠ j → ∀ x ∈ D.edge i, x ∈ D.edge j →
      x ∈ ({D.vertex (edgeStart i), D.vertex (edgeEnd i)} : Set Plane) ∧
      x ∈ ({D.vertex (edgeStart j), D.vertex (edgeEnd j)} : Set Plane) := by
  have hordered : ∀ i j : Fin 6, i < j → ∀ x ∈ D.edge i, x ∈ D.edge j →
      x ∈ ({D.vertex (edgeStart i), D.vertex (edgeEnd i)} : Set Plane) ∧
      x ∈ ({D.vertex (edgeStart j), D.vertex (edgeEnd j)} : Set Plane) := by
    intro i j hij x hx hy
    fin_cases i <;> fin_cases j <;> norm_num at hij
    all_goals simp [edge, vertex, edgeStart, edgeEnd] at hx hy ⊢
    · have h := D.inner_cut.inter_eq.subset ⟨hx, hy⟩
      simpa only [mem_insert_iff, mem_singleton_iff, and_self] using h
    · have h := D.spoke₀.meet_inner D.p_unit hy (D.inner_cut.fst_subset hx)
      simp [h]
    · have h := D.spoke₁.meet_inner D.q_unit hy (D.inner_cut.fst_subset hx)
      simp [h]
    · exact False.elim (disjoint_left.mp D.inner_outer_disjoint
        (D.inner_cut.fst_subset hx) (D.outer_cut.fst_subset hy))
    · exact False.elim (disjoint_left.mp D.inner_outer_disjoint
        (D.inner_cut.fst_subset hx) (D.outer_cut.snd_subset hy))
    · have h := D.spoke₀.meet_inner D.p_unit hy (D.inner_cut.snd_subset hx)
      simp [h]
    · have h := D.spoke₁.meet_inner D.q_unit hy (D.inner_cut.snd_subset hx)
      simp [h]
    · exact False.elim (disjoint_left.mp D.inner_outer_disjoint
        (D.inner_cut.snd_subset hx) (D.outer_cut.fst_subset hy))
    · exact False.elim (disjoint_left.mp D.inner_outer_disjoint
        (D.inner_cut.snd_subset hx) (D.outer_cut.snd_subset hy))
    · exact False.elim (disjoint_left.mp
        (D.spoke₀.disjoint D.spoke₁ D.p_unit D.q_unit D.points_ne) hx hy)
    · have h := D.spoke₀.meet_outer hx (D.outer_cut.fst_subset hy)
      simp [h]
    · have h := D.spoke₀.meet_outer hx (D.outer_cut.snd_subset hy)
      simp [h]
    · have h := D.spoke₁.meet_outer hx (D.outer_cut.fst_subset hy)
      simp [h]
    · have h := D.spoke₁.meet_outer hx (D.outer_cut.snd_subset hy)
      simp [h]
    · have h := D.outer_cut.inter_eq.subset ⟨hx, hy⟩
      simpa only [mem_insert_iff, mem_singleton_iff, and_self] using h
  intro i j hij x hx hy
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hordered i j hlt x hx hy
  · exact (hordered j i hgt x hy hx).symm

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.CutAnnulus.Parametrization, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/AnnularGraph.lean:98-104, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Set Metric Schoenflies | namespace CutAnnulus | variable {f : Plane ≃ₜ Plane} {p q : Plane} {R : ℝ}
/-- Ordered parametrizations of all six arcs. -/
structure Parametrization (D : CutAnnulus f p q R) where
  map : Fin 6 → C(unitInterval, Plane)
  injective : ∀ i, Function.Injective (map i)
  range_eq : ∀ i, range (map i) = D.edge i
  at_zero : ∀ i, map i 0 = D.vertex (edgeStart i)
  at_one : ∀ i, map i 1 = D.vertex (edgeEnd i)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.CutAnnulus.exists_parametrization, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/AnnularGraph.lean:106-110, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Set Metric Schoenflies | namespace CutAnnulus | variable {f : Plane ≃ₜ Plane} {p q : Plane} {R : ℝ}
theorem exists_parametrization (D : CutAnnulus f p q R) : Nonempty D.Parametrization := by
  classical
  have hh (i : Fin 6) := exists_arc_param (D.edge_arc i)
  choose a hi hr h0 h1 using hh
  exact ⟨⟨a, hi, hr, h0, h1⟩⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.CutAnnulus.Parametrization.cross, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/AnnularGraph.lean:112-124, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Set Metric Schoenflies | namespace CutAnnulus | variable {f : Plane ≃ₜ Plane} {p q : Plane} {R : ℝ}
theorem Parametrization.cross (D : CutAnnulus f p q R) (a : D.Parametrization)
    (i j : Fin 6) (hij : i ≠ j) (r s : unitInterval) (h : a.map i r = a.map j s) :
    (r = 0 ∨ r = 1) ∧ (s = 0 ∨ s = 1) := by
  have hri : a.map i r ∈ D.edge i := a.range_eq i ▸ mem_range_self r
  have hsj : a.map j s ∈ D.edge j := a.range_eq j ▸ mem_range_self s
  obtain ⟨hr, hs⟩ := D.edge_meet i j hij _ hri (h.symm ▸ hsj)
  constructor
  · rcases hr with h0 | h1
    · exact Or.inl (a.injective i (h0.trans (a.at_zero i).symm))
    · exact Or.inr (a.injective i (h1.trans (a.at_one i).symm))
  · rcases hs with h0 | h1
    · exact Or.inl (a.injective j (h.symm.trans (h0.trans (a.at_zero j).symm)))
    · exact Or.inr (a.injective j (h.symm.trans (h1.trans (a.at_one j).symm)))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.CutAnnulus.parametrization_same_fibers, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/AnnularGraph.lean:126-135, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Set Metric Schoenflies | namespace CutAnnulus | variable {f : Plane ≃ₜ Plane} {p q : Plane} {R : ℝ}
theorem parametrization_same_fibers {g : Plane ≃ₜ Plane} {p' q' : Plane} {R' : ℝ}
    (D : CutAnnulus f p q R) (D' : CutAnnulus g p' q' R')
    (a : D.Parametrization) (b : D'.Parametrization) :
    ∀ i j r s, a.map i r = a.map j s ↔ b.map i r = b.map j s := by
  apply arc_family_same_fibers a.map b.map a.injective b.injective
    (a.cross D) (b.cross D')
  intro i j r s hr hs
  rcases hr with rfl | rfl <;> rcases hs with rfl | rfl <;>
    simp only [a.at_zero, a.at_one, b.at_zero, b.at_one,
      D.vertex_injective.eq_iff, D'.vertex_injective.eq_iff]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.CutAnnulus.exists_graph_matching, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/AnnularGraph.lean:137-171, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Set Metric Schoenflies | namespace CutAnnulus | variable {f : Plane ≃ₜ Plane} {p q : Plane} {R : ℝ}
/-- Match the entire boundary graph by the prescribed parameters on its arcs. -/
theorem exists_graph_matching {g : Plane ≃ₜ Plane} {p' q' : Plane} {R' : ℝ}
    (D : CutAnnulus f p q R) (D' : CutAnnulus g p' q' R')
    (a : D.Parametrization) (b : D'.Parametrization) :
    ∃ e : (⋃ i, D.edge i) ≃ₜ (⋃ i, D'.edge i),
      (∀ i r, (e ⟨a.map i r, mem_iUnion.mpr ⟨i, a.range_eq i ▸ mem_range_self r⟩⟩ : Plane) =
        b.map i r) ∧
      (∀ i (x : ⋃ i, D.edge i), (x : Plane) ∈ D.edge i ↔ (e x : Plane) ∈ D'.edge i) := by
  obtain ⟨E, hE⟩ := homeomorph_of_arc_family a.map b.map (D.parametrization_same_fibers D' a b)
  have ha : (⋃ i, range (a.map i)) = ⋃ i, D.edge i := iUnion_congr a.range_eq
  have hb : (⋃ i, range (b.map i)) = ⋃ i, D'.edge i := iUnion_congr b.range_eq
  let e := (Homeomorph.setCongr ha.symm).trans (E.trans (Homeomorph.setCongr hb))
  have he (i : Fin 6) (r : unitInterval) :
      (e ⟨a.map i r, mem_iUnion.mpr ⟨i, a.range_eq i ▸ mem_range_self r⟩⟩ : Plane) = b.map i r :=
    hE i r
  refine ⟨e, he, ?_⟩
  intro i x
  constructor
  · intro hx
    rw [← a.range_eq i] at hx
    obtain ⟨r, hr⟩ := hx
    have hxe : x = ⟨a.map i r, mem_iUnion.mpr ⟨i, a.range_eq i ▸ mem_range_self r⟩⟩ :=
      Subtype.ext hr.symm
    rw [hxe, he]
    exact b.range_eq i ▸ mem_range_self r
  · intro hx
    rw [← b.range_eq i] at hx
    obtain ⟨r, hr⟩ := hx
    have heq : e ⟨a.map i r, mem_iUnion.mpr ⟨i, a.range_eq i ▸ mem_range_self r⟩⟩ = e x :=
      Subtype.ext ((he i r).trans hr)
    have hxe := congrArg Subtype.val (e.injective heq)
    rw [← hxe]
    change a.map i r ∈ D.edge i
    rw [← a.range_eq i]
    exact mem_range_self r

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.CutAnnulus.boundary_union, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/AnnularGraph.lean:173-204, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Set Metric Schoenflies | namespace CutAnnulus | variable {f : Plane ≃ₜ Plane} {p q : Plane} {R : ℝ}
/-- The six edges are exactly the union of the three cell boundaries. -/
theorem boundary_union (D : CutAnnulus f p q R) :
    (⋃ i, D.boundary i) = ⋃ i, D.edge i := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    fin_cases i
    · change x ∈ f '' sphere 0 1 at hi
      rw [← D.inner_cut.union_eq] at hi
      rcases hi with h | h
      · exact mem_iUnion.mpr ⟨0, h⟩
      · exact mem_iUnion.mpr ⟨1, h⟩
    · rcases hi with h | ((h | h) | h)
      · exact mem_iUnion.mpr ⟨4, h⟩
      · exact mem_iUnion.mpr ⟨2, h⟩
      · exact mem_iUnion.mpr ⟨0, h⟩
      · exact mem_iUnion.mpr ⟨3, h⟩
    · rcases hi with ((h | h) | h) | h
      · exact mem_iUnion.mpr ⟨2, h⟩
      · exact mem_iUnion.mpr ⟨5, h⟩
      · exact mem_iUnion.mpr ⟨3, h⟩
      · exact mem_iUnion.mpr ⟨1, h⟩
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    fin_cases i
    · exact mem_iUnion.mpr ⟨0, D.inner_cut.fst_subset hi⟩
    · exact mem_iUnion.mpr ⟨0, D.inner_cut.snd_subset hi⟩
    · exact mem_iUnion.mpr ⟨1, Or.inr (Or.inl (Or.inl hi))⟩
    · exact mem_iUnion.mpr ⟨1, Or.inr (Or.inr hi)⟩
    · exact mem_iUnion.mpr ⟨1, Or.inl hi⟩
    · exact mem_iUnion.mpr ⟨2, Or.inl (Or.inl (Or.inr hi))⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.CutAnnulus.boundary_mem_iff_of_edges, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/AnnularGraph.lean:206-217, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Set Metric Schoenflies | namespace CutAnnulus | variable {f : Plane ≃ₜ Plane} {p q : Plane} {R : ℝ}
theorem boundary_mem_iff_of_edges {g : Plane ≃ₜ Plane} {p' q' : Plane} {R' : ℝ}
    (D : CutAnnulus f p q R) (D' : CutAnnulus g p' q' R')
    (e : (⋃ i, D.edge i) ≃ₜ (⋃ i, D'.edge i))
    (he : ∀ i (x : ⋃ i, D.edge i), (x : Plane) ∈ D.edge i ↔ (e x : Plane) ∈ D'.edge i)
    (i : Fin 3) (x : ⋃ i, D.edge i) :
    (x : Plane) ∈ D.boundary i ↔ (e x : Plane) ∈ D'.boundary i := by
  fin_cases i
  · change (x : Plane) ∈ f '' sphere 0 1 ↔ (e x : Plane) ∈ g '' sphere 0 1
    rw [← D.inner_cut.union_eq, ← D'.inner_cut.union_eq]
    exact or_congr (he 0 x) (he 1 x)
  · exact or_congr (he 4 x) (or_congr (or_congr (he 2 x) (he 0 x)) (he 3 x))
  · exact or_congr (or_congr (or_congr (he 2 x) (he 5 x)) (he 3 x)) (he 1 x)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.CutAnnulus.exists_parametrization_with_inner, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/AnnularGraph.lean:219-278, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Set Metric Schoenflies | namespace CutAnnulus | variable {f : Plane ≃ₜ Plane} {p q : Plane} {R : ℝ}
/-- Choose arc parameters retaining a prescribed homeomorphism on the inner circle. -/
theorem exists_parametrization_with_inner {g : Plane ≃ₜ Plane} {p' q' : Plane} {R' : ℝ}
    (D : CutAnnulus f p q R) (D' : CutAnnulus g p' q' R') (a : D.Parametrization)
    (h : Plane ≃ₜ Plane)
    (hv₀ : h (D.vertex 0) = D'.vertex 0) (hv₁ : h (D.vertex 1) = D'.vertex 1)
    (hi₀ : D'.edge 0 = h '' D.edge 0) (hi₁ : D'.edge 1 = h '' D.edge 1) :
    ∃ b : D'.Parametrization,
      b.map 0 = (h : C(Plane, Plane)).comp (a.map 0) ∧
      b.map 1 = (h : C(Plane, Plane)).comp (a.map 1) := by
  obtain ⟨b⟩ := D'.exists_parametrization
  let c : Fin 6 → C(unitInterval, Plane) :=
    ![(h : C(Plane, Plane)).comp (a.map 0), (h : C(Plane, Plane)).comp (a.map 1),
      b.map 2, b.map 3, b.map 4, b.map 5]
  have hc : ∀ i, Function.Injective (c i) := by
    intro i
    fin_cases i
    · exact h.injective.comp (a.injective 0)
    · exact h.injective.comp (a.injective 1)
    · exact b.injective 2
    · exact b.injective 3
    · exact b.injective 4
    · exact b.injective 5
  have hr : ∀ i, range (c i) = D'.edge i := by
    intro i
    fin_cases i
    · change range (h ∘ a.map 0) = D'.edge 0
      rw [range_comp, a.range_eq, ← hi₀]
    · change range (h ∘ a.map 1) = D'.edge 1
      rw [range_comp, a.range_eq, ← hi₁]
    · exact b.range_eq 2
    · exact b.range_eq 3
    · exact b.range_eq 4
    · exact b.range_eq 5
  have hc₀ : ∀ i, c i 0 = D'.vertex (edgeStart i) := by
    intro i
    fin_cases i
    · change h (a.map 0 0) = D'.vertex 0
      rw [a.at_zero]
      exact hv₀
    · change h (a.map 1 0) = D'.vertex 0
      rw [a.at_zero]
      exact hv₀
    · exact b.at_zero 2
    · exact b.at_zero 3
    · exact b.at_zero 4
    · exact b.at_zero 5
  have hc₁ : ∀ i, c i 1 = D'.vertex (edgeEnd i) := by
    intro i
    fin_cases i
    · change h (a.map 0 1) = D'.vertex 1
      rw [a.at_one]
      exact hv₁
    · change h (a.map 1 1) = D'.vertex 1
      rw [a.at_one]
      exact hv₁
    · exact b.at_one 2
    · exact b.at_one 3
    · exact b.at_one 4
    · exact b.at_one 5
  exact ⟨⟨c, hc, hr, hc₀, hc₁⟩, rfl, rfl⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.CutAnnulus.exists_graph_matching_with_inner, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/AnnularGraph.lean:280-314, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Set Metric Schoenflies | namespace CutAnnulus | variable {f : Plane ≃ₜ Plane} {p q : Plane} {R : ℝ}
/-- The graph matching can agree with a given plane homeomorphism on its inner circle. -/
theorem exists_graph_matching_with_inner {g : Plane ≃ₜ Plane} {p' q' : Plane} {R' : ℝ}
    (D : CutAnnulus f p q R) (D' : CutAnnulus g p' q' R') (h : Plane ≃ₜ Plane)
    (hv₀ : h (D.vertex 0) = D'.vertex 0) (hv₁ : h (D.vertex 1) = D'.vertex 1)
    (hi₀ : D'.edge 0 = h '' D.edge 0) (hi₁ : D'.edge 1 = h '' D.edge 1) :
    ∃ e : (⋃ i, D.edge i) ≃ₜ (⋃ i, D'.edge i),
      (∀ i (x : ⋃ i, D.edge i), (x : Plane) ∈ D.edge i ↔ (e x : Plane) ∈ D'.edge i) ∧
      (∀ x (hx : x ∈ D.boundary 0),
        (e ⟨x, D.boundary_union ▸ mem_iUnion.mpr ⟨0, hx⟩⟩ : Plane) = h x) := by
  obtain ⟨a⟩ := D.exists_parametrization
  obtain ⟨b, hb₀, hb₁⟩ := D.exists_parametrization_with_inner D' a h hv₀ hv₁ hi₀ hi₁
  obtain ⟨e, he, he_edges⟩ := D.exists_graph_matching D' a b
  refine ⟨e, he_edges, ?_⟩
  intro x hx
  change x ∈ f '' sphere 0 1 at hx
  rw [← D.inner_cut.union_eq] at hx
  rcases hx with hx | hx
  · have hx' : x ∈ range (a.map 0) := (a.range_eq 0).symm ▸ hx
    obtain ⟨r, hr⟩ := hx'
    have hh := he 0 r
    rw [hb₀] at hh
    have hz : (⟨x, D.boundary_union ▸ mem_iUnion.mpr ⟨0, D.inner_cut.fst_subset hx⟩⟩ :
        ⋃ i, D.edge i) = ⟨a.map 0 r, mem_iUnion.mpr ⟨0, a.range_eq 0 ▸ mem_range_self r⟩⟩ :=
      Subtype.ext hr.symm
    rw [hz]
    exact hh.trans (congrArg h hr)
  · have hx' : x ∈ range (a.map 1) := (a.range_eq 1).symm ▸ hx
    obtain ⟨r, hr⟩ := hx'
    have hh := he 1 r
    rw [hb₁] at hh
    have hz : (⟨x, D.boundary_union ▸ mem_iUnion.mpr ⟨0, D.inner_cut.snd_subset hx⟩⟩ :
        ⋃ i, D.edge i) = ⟨a.map 1 r, mem_iUnion.mpr ⟨1, a.range_eq 1 ▸ mem_range_self r⟩⟩ :=
      Subtype.ext hr.symm
    rw [hz]
    exact hh.trans (congrArg h hr)

end CutAnnulus
end Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph

