
import LeanPool.Schoenflies.Curve
import Mathlib
import Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.CrosscutCells
import Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.ModelCurve
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O071.ArcPair
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O071.ArcPairPlane
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O071.CrosscutRegions
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O071.UnionHomeomorph

noncomputable section


section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_surface_graph_isotopy_extension
open Set
open _root_.Schoenflies hiding Plane IsArc IsArcBetween IsLoop IsJordanCurve Piece
open _root_.Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.Schoenflies

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_graph_isotopy_extension.isCutPair_arcPair, obligation o071, Submission/Obl/hs_surface_graph_isotopy_extension/CrosscutHomeomorph.lean:20-37, lib 73afa41051ce.
theorem isCutPair_arcPair (a b : C(unitInterval, Plane))
    (ha : Function.Injective a) (hb : Function.Injective b)
    (h0 : a 0 = b 0) (h1 : a 1 = b 1)
    (hcross : ∀ r s, a r = b s → r = 0 ∨ r = 1) :
    IsCutPair (range a ∪ range b) (a 0) (a 1) (range a) (range b) where
  fst := isArcBetween_range a ha
  snd := by simpa only [← h0, ← h1] using isArcBetween_range b hb
  union_eq := rfl
  inter_eq := by
    ext z
    constructor
    · rintro ⟨⟨r, hr⟩, ⟨s, hs⟩⟩
      rcases hcross r s (hr.trans hs.symm) with rfl | rfl
      · exact Or.inl hr.symm
      · exact Or.inr hr.symm
    · rintro (rfl | rfl)
      · exact ⟨mem_range_self 0, ⟨0, h0.symm⟩⟩
      · exact ⟨mem_range_self 1, ⟨1, h1.symm⟩⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_graph_isotopy_extension.crosscut_boundary_cross, obligation o071, Submission/Obl/hs_surface_graph_isotopy_extension/CrosscutHomeomorph.lean:39-47, lib 73afa41051ce.
/-- A proper crosscut only meets a boundary arc at its endpoints. -/
theorem crosscut_boundary_cross {C : Set Plane} (a p : C(unitInterval, Plane))
    (ha : Function.Injective a) (hA : range a ⊆ C)
    (hP : range p \ {a 0, a 1} ⊆ inside C)
    (r s : unitInterval) (h : a r = p s) : r = 0 ∨ r = 1 := by
  by_cases he : a r = a 0 ∨ a r = a 1
  · exact he.imp (fun h => ha h) (fun h => ha h)
  · have hin : a r ∈ inside C := hP ⟨⟨s, h.symm⟩, by simpa using he⟩
    exact (hin.1 (hA (mem_range_self r))).elim

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_graph_isotopy_extension.image_arcPair, obligation o071, Submission/Obl/hs_surface_graph_isotopy_extension/CrosscutHomeomorph.lean:49-54, lib 73afa41051ce.
private theorem image_arcPair (F : Plane ≃ₜ Plane)
    (a b a' b' : C(unitInterval, Plane))
    (ha : ∀ r, F (a r) = a' r) (hb : ∀ r, F (b r) = b' r) :
    F '' (range a ∪ range b) = range a' ∪ range b' := by
  rw [image_union, ← range_comp, ← range_comp]
  rw [show F ∘ a = a' from funext ha, show F ∘ b = b' from funext hb]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_graph_isotopy_extension.crosscut_disk_homeomorph, obligation o071, Submission/Obl/hs_surface_graph_isotopy_extension/CrosscutHomeomorph.lean:56-131, lib 73afa41051ce.
/-- Arbitrary crosscuts of the same Jordan disk are equivalent relative to
the full boundary; no disjointness between the two crosscuts is required. -/
theorem crosscut_disk_homeomorph (u v p q : C(unitInterval, Plane))
    (hu : Function.Injective u) (hv : Function.Injective v)
    (hp : Function.Injective p) (hq : Function.Injective q)
    (huv0 : u 0 = v 0) (huv1 : u 1 = v 1)
    (hup0 : u 0 = p 0) (hup1 : u 1 = p 1)
    (huq0 : u 0 = q 0) (huq1 : u 1 = q 1)
    (huv : ∀ r s, u r = v s → r = 0 ∨ r = 1)
    (hPin : range p \ {u 0, u 1} ⊆ inside (range u ∪ range v))
    (hQin : range q \ {u 0, u 1} ⊆ inside (range u ∪ range v)) :
    ∃ e : ↥(jordanRegion (range u ∪ range v)) ≃ₜ
        ↥(jordanRegion (range u ∪ range v)),
      (∀ z : jordanRegion (range u ∪ range v), (z : Plane) ∈ range u ∪ range v → e z = z) ∧
      ∀ (r : unitInterval) (hr : p r ∈ jordanRegion (range u ∪ range v)),
        (e ⟨p r, hr⟩ : Plane) = q r := by
  let C := range u ∪ range v
  let A := jordanRegion (range u ∪ range p)
  let B := jordanRegion (range v ∪ range p)
  let A' := jordanRegion (range u ∪ range q)
  let B' := jordanRegion (range v ∪ range q)
  have hC : IsJordanCurve C := isJordanCurve_arcPair u v hu hv huv0 huv1 huv
  have hcut := isCutPair_arcPair u v hu hv huv0 huv1 huv
  have hP : IsArcBetween (range p) (u 0) (u 1) := by
    simpa only [hup0, hup1] using isArcBetween_range p hp
  have hQ : IsArcBetween (range q) (u 0) (u 1) := by
    simpa only [huq0, huq1] using isArcBetween_range q hq
  obtain ⟨hAP, hBP, hunion, hinter⟩ := crosscut_closed_regions hC hcut hP hPin
  obtain ⟨-, -, hunion', hinter'⟩ := crosscut_closed_regions hC hcut hQ hQin
  have hup := crosscut_boundary_cross u p hu subset_union_left hPin
  have huq := crosscut_boundary_cross u q hu subset_union_left hQin
  have hvp := crosscut_boundary_cross v p hv subset_union_right
    (show range p \ {v 0, v 1} ⊆ inside C by simpa only [← huv0, ← huv1] using hPin)
  have hvq := crosscut_boundary_cross v q hv subset_union_right
    (show range q \ {v 0, v 1} ⊆ inside C by simpa only [← huv0, ← huv1] using hQin)
  obtain ⟨f, hfu, hfp⟩ := exists_planeHomeomorph_arcPair u p u q hu hp hu hq
    hup0 hup1 huq0 huq1 hup huq
  obtain ⟨g, hgv, hgp⟩ := exists_planeHomeomorph_arcPair v p v q hv hp hv hq
    (huv0.symm.trans hup0) (huv1.symm.trans hup1)
    (huv0.symm.trans huq0) (huv1.symm.trans huq1) hvp hvq
  have hf : f '' A = A' := by
    change f '' jordanRegion (range u ∪ range p) = jordanRegion (range u ∪ range q)
    rw [image_jordanRegion, image_arcPair f u p u q hfu hfp]
  have hg : g '' B = B' := by
    change g '' jordanRegion (range v ∪ range p) = jordanRegion (range v ∪ range q)
    rw [image_jordanRegion, image_arcPair g v p v q hgv hgp]
  have hcomp : ∀ x ∈ A ∩ B, f x = g x := by
    intro x hx
    rw [show A ∩ B = range p from hinter] at hx
    obtain ⟨r, rfl⟩ := hx
    rw [hfp, hgp]
  have hmeet : f '' (A ∩ B) = f '' A ∩ g '' B := by
    rw [show A ∩ B = range p from hinter, hf, hg,
      show A' ∩ B' = range q from hinter', ← range_comp]
    exact congrArg range (funext hfp)
  obtain ⟨e, heA, heB⟩ := exists_homeomorph_union A B
    (isCompact_jordanRegion hAP) (isCompact_jordanRegion hBP) f g hcomp hmeet
  have htarget : f '' A ∪ g '' B = jordanRegion C := by rw [hf, hg]; exact hunion'
  let E : ↥(jordanRegion C) ≃ₜ ↥(jordanRegion C) :=
    (Homeomorph.setCongr hunion.symm).trans (e.trans (Homeomorph.setCongr htarget))
  have hEA (x : jordanRegion C) (hx : (x : Plane) ∈ A) : (E x : Plane) = f x :=
    heA x hx
  have hEB (x : jordanRegion C) (hx : (x : Plane) ∈ B) : (E x : Plane) = g x :=
    heB x hx
  refine ⟨E, ?_, ?_⟩
  · intro z hz
    apply Subtype.ext
    rcases hz with ⟨r, hr⟩ | ⟨r, hr⟩
    · calc
        (E z : Plane) = f z := hEA z (Or.inl (Or.inl ⟨r, hr⟩))
        _ = z := by rw [← hr, hfu]
    · calc
        (E z : Plane) = g z := hEB z (Or.inl (Or.inl ⟨r, hr⟩))
        _ = z := by rw [← hr, hgv]
  · intro r hr
    exact (hEA ⟨p r, hr⟩ (Or.inl (Or.inr (mem_range_self r)))).trans (hfp r)

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_surface_graph_isotopy_extension
end

end
