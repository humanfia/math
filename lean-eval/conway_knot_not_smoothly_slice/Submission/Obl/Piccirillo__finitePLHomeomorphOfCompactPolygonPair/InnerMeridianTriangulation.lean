import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianInnerBall
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianDiskParameters
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MarkedPolyhedralDisk

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

open Set Function Metric Filter AffineMap LeanEval.KnotTheory
open scoped Topology

/-- Every simple polygon bounding an embedded disk in an open region bounds
a finite geometric simplicial disk there with the same marked rim. -/
def OpenPolygonDiskTriangulation : Prop :=
  ∀ (P : PLKnot), P.IsSimple → ∀ {W : Set R3}, IsOpen W →
    ∀ d : C(↥(closedBall (0 : ℂ) 1),R3), Injective d → range d ⊆ W →
      d '' {z | ‖z.val‖ = 1} = P.image → TriangulatedDiskIn P W

/-- Each inner polygon of the marked affine annulus has a triangulated
spanning disk arbitrarily close to the original topological cap. Its
support misses every annular level beyond any chosen larger radius. -/
theorem triangulate_inner_meridian (triangulate : OpenPolygonDiskTriangulation)
    (t : Fin 4 → R3) (ind : AffineIndependent ℝ t) (D : Set R3)
    (mid : D = convexHull ℝ ({midpoint ℝ (t 0) (t 1),t 2,t 3} : Set R3))
    (h : R3 ≃ₜ R3) (nearby : ∀ x ∈ D ∩ frontier (solid t), ∃ F : Finset (R3 →ᵃ[ℝ] R3),
      ∀ᶠ y in 𝓝 x, ∃ L ∈ F, h y = L y) :
    ∃ (c : R3) (r : ℝ) (F : Finset (R3 →ᵃ[ℝ] R3)),
      c ∈ D ∩ interior (solid t) ∧ r ∈ Ioo (0 : ℝ) 1 ∧
      Topology.IsClosedEmbedding (fun u : Icc r (1 : ℝ) × ↥(D ∩ frontier (solid t)) =>
        h (lineMap c u.2.val u.1.val)) ∧
      (∀ s ∈ Icc r 1, ∀ x ∈ D ∩ frontier (solid t),
        ∃ L ∈ F, h (lineMap c x s) = L (lineMap c x s)) ∧
      ∀ s ∈ Ico r 1, ∃ P : PLKnot, P.IsSimple ∧
        P.image = (fun x => h (lineMap c x s)) '' (D ∩ frontier (solid t)) ∧
        ∀ b ∈ Ioo s 1, ∃ k : R3 ≃ₜ R3, (∀ x, k x = h (lineMap c x b)) ∧
          k '' interior (solid t) ⊆ h '' interior (solid t) ∧
          (∀ u, b ≤ u → ∀ x ∈ D ∩ frontier (solid t), h (lineMap c x u) ∉ k '' interior (solid t)) ∧
          ∀ W : Set R3, IsOpen W → (fun x => h (lineMap c x s)) '' D ⊆ W →
            TriangulatedDiskIn P (k '' interior (solid t) ∩ W) := by
  obtain ⟨c,r,F,hc,hr,embedded,band⟩ := embedded_meridian_annulus t ind D mid h nearby
  refine ⟨c,r,F,hc,hr,embedded,fun s hs x hx => ((band s hs).2 x hx).2.1,?_⟩
  intro s hs
  obtain ⟨P,simple,edge⟩ := (band s ⟨hs.1,hs.2.le⟩).1
  refine ⟨P,simple,edge,?_⟩
  intro b hb
  have pos := hr.1.trans_le hs.1
  obtain ⟨k,formula,inside,smallDisk,miss⟩ := open_solid_between_radial_levels
    (convex_convexHull ℝ (range t)) hc.2 pos hb.1 hb.2 h
  refine ⟨k,formula,inside,fun u hu x hx => miss u hu x hx.2,?_⟩
  intro W ow allowed
  obtain ⟨d,di,rd,rim⟩ := meridian_disk_parameters t ind D mid
  let A (x : R3) := h (lineMap c x s)
  have ca : Continuous A := h.continuous.comp (homothety c s).continuous_of_finiteDimensional
  have ia : Injective A := h.injective.comp (homothety_injective c pos.ne')
  let cap : C(↥(closedBall (0 : ℂ) 1),R3) := ⟨A ∘ d,ca.comp d.continuous⟩
  apply triangulate P simple ((k.isOpenMap _ isOpen_interior).inter ow) cap (ia.comp di)
  · apply range_subset_iff.mpr
    intro z
    have dz : d z ∈ D := rd ▸ mem_range_self z
    exact ⟨smallDisk (d z) ((mid ▸ meridian_subset_solid t) dz),allowed (mem_image_of_mem _ dz)⟩
  · change (A ∘ d) '' _ = _
    rw [image_comp,rim]
    exact edge.symm

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
