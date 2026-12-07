-- Adapted from this LOT tree, o156/c951742, Submission/Obl/Piccirillo__straightenTriangleRelativeToRim/TriangleTrace.lean.
import Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.TriangleCoordinates
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.TriangleDisk.Trace

open Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall (Germ continuous_depth coordinates_for_triangle depth germ_of_formulas unitTriangle unitTriangle_hull)

open Set Filter Topology LeanEval.KnotTheory
open Submission.Obl.Piccirillo__collarTriangulatedRegion (Plane Coordinates Formulas AffineCharts)

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.TriangleDisk

theorem unitTriangle_of_positive_depth {w : Plane} (hw : 0 < depth w) : w ∈ unitTriangle := by
  obtain ⟨hx,hy,hz⟩ := (show 0 < w.1 ∧ 0 < w.2 ∧ 0 < 1-w.1-w.2 by simpa [depth,lt_min_iff] using hw)
  exact ⟨hx.le,hy.le,by linarith⟩

/-- Straightening on the exact frozen triangle from just a finite affine family
on the filled two-dimensional triangle and the original ambient rim hypothesis. -/
theorem straighten_triangle_of_trace (s : Finset R3) (h : R3 ≃ₜ R3) (U : Set R3)
    (hc : s.card = 3) (hi : AffineIndependent ℝ ((↑) : s → R3)) (ho : IsOpen U)
    (inside : convexHull ℝ (s : Set R3) \ (⋃ v ∈ s, convexHull ℝ (s.erase v : Set R3)) ⊆ U)
    (rim : ∀ x ∈ (⋃ v ∈ s, convexHull ℝ (s.erase v : Set R3)), Germ h x)
    (trace : ∃ F : Finset (R3 →ᵃ[ℝ] R3), ∀ x ∈ convexHull ℝ (s : Set R3), ∃ L ∈ F, h x = L x) :
    ∃ (g : R3 ≃ₜ R3) (K : Set R3), IsCompact K ∧ K ⊆ U ∧ EqOn g h Kᶜ ∧
      (∀ x ∈ convexHull ℝ (s : Set R3), g x = h x) ∧
      ∀ x ∈ convexHull ℝ (s : Set R3), Germ g x := by
  classical
  obtain ⟨a,hull,edge⟩ := coordinates_for_triangle s hc hi
  let e := (AffineEquiv.toContinuousAffineEquiv a).toHomeomorph
  let f := e.trans h
  have aff : AffineCharts e := ⟨Formulas.affine a.toAffineMap,Formulas.affine a.symm.toAffineMap⟩
  have cmp : IsCompact unitTriangle := unitTriangle_hull ▸ (finite_range _).isCompact_convexHull ℝ
  let m := a.toAffineMap.comp ((AffineMap.id ℝ Plane).prod (AffineMap.const ℝ Plane (0:ℝ)))
  have good : ∀ w ∈ unitTriangle, ¬ Germ f (w,0) →
      (w,0) ∈ e ⁻¹' U ∧ Germ (fun v : Plane => f (v,0)) w := by
    intro w hw bad
    have miss : a (w,0) ∉ (⋃ v ∈ s, convexHull ℝ (s.erase v : Set R3)) :=
      fun hr => bad ((rim _ hr).comp (germ_of_formulas aff.forward _) e.continuous.continuousAt)
    have dp : 0 < depth w := not_not.mp (fun hn => miss ((edge w hw).mpr hn))
    refine ⟨inside ⟨hull ▸ mem_image_of_mem _ hw,miss⟩,?_⟩
    obtain ⟨F,hF⟩ := trace
    refine ⟨F.image (fun L => L.comp m),?_⟩
    have near : {z : Plane | (0:ℝ) < depth z} ∈ 𝓝 w :=
      (isOpen_lt (continuous_const (y := (0:ℝ))) continuous_depth).mem_nhds dp
    filter_upwards [near] with z hz
    obtain ⟨L,hL,he⟩ := hF _ (hull ▸ mem_image_of_mem _ (unitTriangle_of_positive_depth hz))
    exact ⟨L.comp m,Finset.mem_image_of_mem _ hL,he⟩
  obtain ⟨g,K,hK,hKU,off,hplane,pl⟩ := straighten_pl_trace f unitTriangle (e ⁻¹' U) cmp
    (ho.preimage e.continuous) good
  refine ⟨e.symm.trans g,e '' K,hK.image e.continuous,Set.image_subset_iff.mpr hKU,?_,?_,?_⟩
  · intro x hx
    have hk : e.symm x ∉ K := fun hy => hx ⟨_,hy,e.apply_symm_apply _⟩
    exact (off hk).trans (congrArg h (e.apply_symm_apply x))
  · intro x hx
    obtain ⟨w,_,rfl⟩ := hull.symm ▸ hx
    change g (e.symm (e (w,0))) = h (e (w,0))
    rw [e.symm_apply_apply]
    exact hplane w
  · intro x hx
    obtain ⟨w,hw,rfl⟩ := hull.symm ▸ hx
    exact (show Germ g (e.symm (e (w,0))) from e.symm_apply_apply _ ▸ pl w hw).comp
      (germ_of_formulas aff.backward _) e.symm.continuous.continuousAt

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.TriangleDisk
