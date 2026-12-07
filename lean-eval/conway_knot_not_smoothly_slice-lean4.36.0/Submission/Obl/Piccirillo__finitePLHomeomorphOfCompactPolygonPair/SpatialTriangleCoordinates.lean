import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SpatialMeridian
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.TrianglePolygon
import Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL.Geometry

open Set Function Geometry LeanEval.KnotTheory
open LeanEval.Topology.ClassificationOfSurfaces.Moise (Plane IsTriangle)
open Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.DiskModel
noncomputable section

abbrev triangleRim (a b c : R3) : Set R3 := (side a b ∪ side a c) ∪ side c b

theorem triangleRim_image {a b c : R3} (t : AffineBasis (Fin 3) ℝ Plane)
    (m : Plane →ᵃ[ℝ] R3) (ev : ∀ i : Fin 3, m (t i) = (![a,b,c] : Fin 3 → R3) i) :
    m '' frontier (convexHull ℝ (range t)) = triangleRim a b c := by
  rw [← trianglePolygon_region t,(trianglePolygon t).frontier_closedRegion]
  change m '' (⋃ i : Fin 3, segment ℝ (t i) (t (i+1))) = _
  rw [image_iUnion]
  simp_rw [image_segment,ev]
  have bc : segment ℝ b c = side c b := segment_symm ..
  have ca : segment ℝ c a = side a c := segment_symm ..
  ext z
  rw [mem_iUnion]
  constructor
  · rintro ⟨i,iz⟩
    fin_cases i
    · exact Or.inl (Or.inl iz)
    · exact Or.inr (bc ▸ iz)
    · exact Or.inl (Or.inr (ca ▸ iz))
  · rintro ((ab|ac)|cb)
    · exact ⟨0,ab⟩
    · exact ⟨2,ca.symm ▸ ac⟩
    · exact ⟨1,bc.symm ▸ cb⟩


/-- Euclidean plane coordinates on a spatial triangle carry its intrinsic
frontier onto exactly the three physical sides. -/
theorem triangle_coordinates {a b c : R3} (hi : Independent a b c) :
    ∃ (t : AffineBasis (Fin 3) ℝ Plane) (m : Plane →ᵃ[ℝ] R3), Injective m ∧
      m '' convexHull ℝ (range t) = disk a b c ∧
      m '' frontier (convexHull ℝ (range t)) = triangleRim a b c := by
  classical
  obtain ⟨t⟩ := AffineBasis.exists_affineBasis_of_finiteDimensional
    (ι := Fin 3) (k := ℝ) (P := Plane) (by simp)
  let v : Fin 3 → R3 := ![a,b,c]
  let m := Meridian.interpolateVertices t v
  have ev (i : Fin 3) : m (t i) = v i := Meridian.interpolate_vertex ..
  have im : Injective m := by
    intro x y eq
    apply t.ext_elem
    intro j
    obtain ⟨A,e₀,e₁,e₂⟩ := hi (t.coord j (t 0)) (t.coord j (t 1)) (t.coord j (t 2))
    have agrees : A.comp m = t.coord j := by
      apply AffineMap.ext_on t.tot
      rintro _ ⟨i,rfl⟩
      rw [AffineMap.comp_apply,ev]
      fin_cases i
      exacts [e₀,e₁,e₂]
    exact (DFunLike.congr_fun agrees x).symm.trans ((congrArg A eq).trans (DFunLike.congr_fun agrees y))
  have vi : m '' range t = {a,b,c} := by
    rw [← range_comp,show m ∘ t = v from funext ev]
    ext z
    simp [v,Matrix.range_cons,or_comm,or_left_comm]
  refine ⟨t,m,im,(m.image_convexHull _).trans (congrArg (convexHull ℝ) vi),?_⟩
  exact triangleRim_image t m ev

/-- The frontier of the ambient solid meets its meridian in exactly the
three polygonal sides, including the edge between the two fixed vertices. -/
theorem midsection_boundary (t : Fin 4 → R3) (ind : AffineIndependent ℝ t)
    {a b c : R3} (mc : midpoint ℝ (t 0) (t 1) = c) (ta : t 2 = a) (tb : t 3 = b) :
    disk a b c ∩ frontier (Submission.Lib.PolyhedralPairs.solid t) = triangleRim a b c := by
  obtain ⟨k,m,_,points,img,front⟩ := Meridian.marked_midsection_coordinates t ind
  let D := convexHull ℝ (range k)
  have eq : m '' D = disk a b c := by
    rw [mc,ta,tb] at img
    exact img.trans (disk_rotate b c a |>.trans (disk_rotate a b c))
  have bound : m '' frontier D = triangleRim c a b := by
    apply triangleRim_image k m
    simpa only [mc,ta,tb] using points
  have region : m '' frontier D = disk a b c ∩ frontier (Submission.Lib.PolyhedralPairs.solid t) := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      have inD := ((finite_range k).isCompact_convexHull ℝ).isClosed.frontier_subset hz
      exact ⟨eq ▸ mem_image_of_mem m inD,(front z inD).2.mpr hz⟩
    · rintro ⟨hx,fs⟩
      obtain ⟨z,hz,rfl⟩ := eq.symm ▸ hx
      exact ⟨z,(front z hz).2.mp fs,rfl⟩
  rw [← region,bound]
  change (side c a ∪ side c b) ∪ side b a = (side a b ∪ side a c) ∪ side c b
  rw [show side c a = side a c from segment_symm ..,show side b a = side a b from segment_symm ..]
  ac_rfl

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.DiskModel
