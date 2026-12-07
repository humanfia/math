-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/TorusCurves/Annular/SphereGraph/ArcMatching.lean.
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.JordanClosed
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph.FiniteGluing

noncomputable section

local notation "E2" => EuclideanSpace ℝ (Fin 2)

namespace Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph
open Set
open _root_.Schoenflies hiding Plane IsArc IsArcBetween IsLoop IsJordanCurve Piece
open _root_.Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.Schoenflies

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.exists_arc_param, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/ArcMatching.lean:8-15, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Set Schoenflies
/-- An arc has a compact-interval parametrization with prescribed ordered ends. -/
theorem exists_arc_param {A : Set Plane} {p q : Plane} (h : IsArcBetween A p q) :
    ∃ a : C(unitInterval, Plane), Function.Injective a ∧ range a = A ∧ a 0 = p ∧ a 1 = q := by
  obtain ⟨f, hc, hi, him, h0, h1⟩ := h
  let a : C(unitInterval, Plane) := ⟨fun t => f t, hc.domRestrict⟩
  refine ⟨a, fun r s hrs => Subtype.ext (hi r.property s.property hrs), ?_, h0, h1⟩
  change range (fun t : unitInterval => f t) = A
  rw [← image_eq_range, him]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.arc_family_same_fibers, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/ArcMatching.lean:17-36, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Set Schoenflies
/-- Endpoint data determine all fibers of a finite embedded arc family. -/
theorem arc_family_same_fibers {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (a : ι → C(unitInterval, X)) (b : ι → C(unitInterval, Y))
    (ha : ∀ i, Function.Injective (a i)) (hb : ∀ i, Function.Injective (b i))
    (hca : ∀ i j, i ≠ j → ∀ r s, a i r = a j s → (r = 0 ∨ r = 1) ∧ (s = 0 ∨ s = 1))
    (hcb : ∀ i j, i ≠ j → ∀ r s, b i r = b j s → (r = 0 ∨ r = 1) ∧ (s = 0 ∨ s = 1))
    (hend : ∀ i j r s, (r = 0 ∨ r = 1) → (s = 0 ∨ s = 1) →
      (a i r = a j s ↔ b i r = b j s)) :
    ∀ i j r s, a i r = a j s ↔ b i r = b j s := by
  intro i j r s
  by_cases hij : i = j
  · subst j
    exact (ha i).eq_iff.trans (hb i).eq_iff.symm
  constructor
  · intro h
    obtain ⟨hr, hs⟩ := hca i j hij r s h
    exact (hend i j r s hr hs).mp h
  · intro h
    obtain ⟨hr, hs⟩ := hcb i j hij r s h
    exact (hend i j r s hr hs).mpr h

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.homeomorph_of_arc_family, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/ArcMatching.lean:38-64, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Set Schoenflies
/-- Finite arc families with the same fibers admit an exact homeomorphism
matching every edge parameter. -/
theorem homeomorph_of_arc_family {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] [Finite ι]
    (a : ι → C(unitInterval, X)) (b : ι → C(unitInterval, Y))
    (hrel : ∀ i j r s, a i r = a j s ↔ b i r = b j s) :
    ∃ e : (⋃ i, range (a i)) ≃ₜ (⋃ i, range (b i)),
      ∀ i r, (e ⟨a i r, mem_iUnion.mpr ⟨i, mem_range_self r⟩⟩ : Y) = b i r := by
  let q : C((i : ι) × unitInterval, ⋃ i, range (a i)) :=
    ⟨fun p => ⟨a p.1 p.2, mem_iUnion.mpr ⟨p.1, mem_range_self p.2⟩⟩,
      continuous_sigma fun i => (a i).continuous.subtype_mk _⟩
  let q' : C((i : ι) × unitInterval, ⋃ i, range (b i)) :=
    ⟨fun p => ⟨b p.1 p.2, mem_iUnion.mpr ⟨p.1, mem_range_self p.2⟩⟩,
      continuous_sigma fun i => (b i).continuous.subtype_mk _⟩
  have hq : Function.Surjective q := by
    rintro ⟨x, hx⟩
    obtain ⟨i, r, rfl⟩ := mem_iUnion.mp hx
    exact ⟨⟨i, r⟩, rfl⟩
  have hq' : Function.Surjective q' := by
    rintro ⟨x, hx⟩
    obtain ⟨i, r, rfl⟩ := mem_iUnion.mp hx
    exact ⟨⟨i, r⟩, rfl⟩
  obtain ⟨e, he⟩ := homeomorph_of_same_fibers q q' hq hq' (by
    rintro ⟨i, r⟩ ⟨j, s⟩
    rw [Subtype.ext_iff, Subtype.ext_iff]
    exact hrel i j r s)
  exact ⟨e, fun i r => congrArg Subtype.val (he ⟨i, r⟩)⟩

end Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph

