
import LeanPool.Schoenflies.Curve
import Mathlib
import Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.CrosscutCells
import Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.ModelCurve
import Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.TwoArcs
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O071.CrosscutHomeomorph
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O071.CrosscutRegions

noncomputable section


section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_surface_graph_isotopy_extension
open Set
open _root_.Schoenflies hiding Plane IsArc IsArcBetween IsLoop IsJordanCurve Piece
open _root_.Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.Schoenflies

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_graph_isotopy_extension.exists_arc_parameter, obligation o071, Submission/Obl/hs_surface_graph_isotopy_extension/CrosscutStatic.lean:10-17, lib 73afa41051ce.
/-- Use the unit interval subtype to parametrize a named planar arc. -/
theorem exists_arc_parameter {A : Set Plane} {p q : Plane} (hA : IsArcBetween A p q) :
    ∃ a : C(unitInterval, Plane), Function.Injective a ∧ range a = A ∧ a 0 = p ∧ a 1 = q := by
  obtain ⟨f, hfc, hfi, hfa, hf0, hf1⟩ := hA
  let a : C(unitInterval, Plane) := ⟨fun t => f t, continuousOn_iff_continuous_domRestrict.mp hfc⟩
  refine ⟨a, fun r s h => Subtype.ext (hfi r.2 s.2 h), ?_, hf0, hf1⟩
  rw [← hfa, image_eq_range]
  rfl

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_graph_isotopy_extension.jordan_crosscut_transitive, obligation o071, Submission/Obl/hs_surface_graph_isotopy_extension/CrosscutStatic.lean:19-78, lib 73afa41051ce.
/-- Two arbitrary proper parametrized crosscuts with common ordered endpoints
are equivalent by a homeomorphism fixing the full Jordan boundary. -/
theorem jordan_crosscut_transitive {C : Set Plane} (hC : IsJordanCurve C)
    (p q : C(unitInterval, jordanRegion C))
    (hp : Function.Injective p) (hq : Function.Injective q)
    (h0 : q 0 = p 0) (h1 : q 1 = p 1)
    (hp0 : (p 0 : Plane) ∈ C) (hp1 : (p 1 : Plane) ∈ C)
    (hpin : ∀ r, r ≠ 0 → r ≠ 1 → (p r : Plane) ∈ inside C)
    (hqin : ∀ r, r ≠ 0 → r ≠ 1 → (q r : Plane) ∈ inside C) :
    ∃ e : jordanRegion C ≃ₜ jordanRegion C,
      (∀ z : jordanRegion C, (z : Plane) ∈ C → e z = z) ∧ ∀ r, e (p r) = q r := by
  let P : C(unitInterval, Plane) := ⟨fun r => (p r).1,
    continuous_subtype_val.comp p.continuous⟩
  let Q : C(unitInterval, Plane) := ⟨fun r => (q r).1,
    continuous_subtype_val.comp q.continuous⟩
  have hPi : Function.Injective P := fun r s h => hp (Subtype.ext h)
  have hQi : Function.Injective Q := fun r s h => hq (Subtype.ext h)
  have hpq : P 0 ≠ P 1 := fun h => zero_ne_one (hPi h)
  obtain ⟨A, B, hA, hB, hAB, hmeet⟩ := hC.two_arcs hp0 hp1 hpq
  obtain ⟨u, hui, huR, hu0, hu1⟩ := exists_arc_parameter hA
  obtain ⟨v, hvi, hvR, hv0, hv1⟩ := exists_arc_parameter hB
  have huv : range u ∪ range v = C := by rw [huR, hvR, hAB]
  have hcross (r s : unitInterval) (h : u r = v s) : r = 0 ∨ r = 1 := by
    have huA : u r ∈ A := huR ▸ mem_range_self r
    have huB : u r ∈ B := h.symm ▸ (hvR ▸ mem_range_self s)
    have he : u r = P 0 ∨ u r = P 1 := by
      have huAB : u r ∈ A ∩ B := ⟨huA, huB⟩
      rw [hmeet] at huAB
      change u r = (p 0 : Plane) ∨ u r = (p 1 : Plane)
      simpa only [mem_insert_iff, mem_singleton_iff] using huAB
    exact he.imp (fun h => hui (h.trans hu0.symm)) (fun h => hui (h.trans hu1.symm))
  have hPin : range P \ {u 0, u 1} ⊆ inside (range u ∪ range v) := by
    rintro z ⟨⟨r, rfl⟩, hr⟩
    rw [huv]
    apply hpin r
    · intro h
      subst r
      exact hr (by simp [hu0, P])
    · intro h
      subst r
      exact hr (by simp [hu1, P])
  have hQ0 : Q 0 = P 0 := congrArg Subtype.val h0
  have hQ1 : Q 1 = P 1 := congrArg Subtype.val h1
  have hQin : range Q \ {u 0, u 1} ⊆ inside (range u ∪ range v) := by
    rintro z ⟨⟨r, rfl⟩, hr⟩
    rw [huv]
    apply hqin r
    · intro h
      subst r
      exact hr (by simp [hu0, hQ0, P])
    · intro h
      subst r
      exact hr (by simp [hu1, hQ1, P])
  have H := crosscut_disk_homeomorph u v P Q hui hvi hPi hQi
    (hu0.trans hv0.symm) (hu1.trans hv1.symm) hu0 hu1
    (hu0.trans hQ0.symm) (hu1.trans hQ1.symm) hcross hPin hQin
  rw [huv] at H
  obtain ⟨e, heB, heP⟩ := H
  refine ⟨e, heB, fun r => Subtype.ext ?_⟩
  exact heP r (p r).2

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_surface_graph_isotopy_extension
end

end
