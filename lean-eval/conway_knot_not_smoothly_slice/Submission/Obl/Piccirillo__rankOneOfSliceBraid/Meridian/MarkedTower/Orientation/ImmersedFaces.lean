-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Orientation/ImmersedFaces.lean.
-- Adapted from o150/x0392 at 715ed45, Orientation/ImmersedFaces.lean.
-- Adapted from LOT o011, branch x0328, 712cc4e, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/DiskDescent/ImmersedFaces.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Orientation.FoldWings
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.OrderedSegments

/-! Physical subfaces and separated fold wings of a piecewise affine immersion. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints

open Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.OrientedSheets

open Set Function Geometry LeanEval.KnotTheory Matrix
open scoped Matrix

noncomputable section
variable {K : SimplicialComplex ℝ R3} {F : R3 → R3}

/-- The physical coordinate map is locally one-to-one on the source, and is
affine on each simplex. -/
structure ImmersedFaces (K : SimplicialComplex ℝ R3) (F : R3 → R3) : Prop where
  locally : IsLocallyInjective (K.space.domRestrict F)
  affine : ∀ s ∈ K.faces, ∃ A : R3 →ᵃ[ℝ] R3, EqOn F A (sourceHull s)

namespace ImmersedFaces

theorem of_tower {Y : Type*} [TopologicalSpace Y] {f : R3 → Y} {q : Y → R3}
    (cf : ContinuousOn f K.space) (localF : IsLocallyInjective (K.space.domRestrict f)) (localQ : IsLocallyInjective q)
    (aff : ∀ s ∈ K.faces, ∃ A : R3 →ᵃ[ℝ] R3, EqOn (q ∘ f) A (sourceHull s)) : ImmersedFaces K (q ∘ f) := by
  refine ⟨?_,aff⟩
  intro x
  have cont := continuousOn_iff_continuous_domRestrict.mp cf
  obtain ⟨U,ou,hx,iu⟩ := localF x
  obtain ⟨W,ow,hw,iw⟩ := localQ (f x)
  exact ⟨U ∩ K.space.domRestrict f ⁻¹' W,ou.inter (ow.preimage cont),⟨hx,hw⟩,
    fun _ ha _ hb eq => iu ha.1 hb.1 (iw ha.2 hb.2 eq)⟩

variable (H : ImmersedFaces K F)
include H

theorem subface_image {s u : Finset R3} (hs : s ∈ K.faces) (us : u ⊆ s) :
    F '' sourceHull u = vertexHull F u := by
  obtain ⟨A,hA⟩ := H.affine s hs
  have hu := hA.mono (convexHull_mono (𝕜 := ℝ) (show (u : Set R3) ⊆ s from us))
  change F '' convexHull ℝ (u : Set R3) = convexHull ℝ (F '' (u : Set R3))
  rw [hu.image_eq,A.image_convexHull,(hu.mono (subset_convexHull ℝ _)).image_eq]

theorem subface_iff {s u : Finset R3} (hs : s ∈ K.faces) (us : u ⊆ s) {x : R3} (hx : x ∈ sourceHull s) :
    F x ∈ vertexHull F u ↔ x ∈ sourceHull u := by
  obtain ⟨A,hA⟩ := H.affine s hs
  rw [← H.subface_image hs us]
  refine ⟨?_,fun h => mem_image_of_mem _ h⟩
  rintro ⟨y,hy,eq⟩
  have same := injective_on_incident (K.convexHull_subset_space hs) (K.convexHull_subset_space hs)
    (convex_convexHull ..) (convex_convexHull ..) H.locally A A hA hA ⟨hx,hx⟩
    (convexHull_mono (𝕜 := ℝ) us hy) hx eq
  exact same ▸ hy

/-- Incident physical triangles have exactly their common physical subface as overlap. -/
theorem intersection {s t : Finset R3} (hs : s ∈ K.faces) (ht : t ∈ K.faces)
    (meet : (sourceHull s ∩ sourceHull t).Nonempty) :
    vertexHull F s ∩ vertexHull F t = vertexHull F (s ∩ t) := by
  rw [← H.subface_image hs (Finset.Subset.refl s),← H.subface_image ht (Finset.Subset.refl t),
    ← H.subface_image hs Finset.inter_subset_left]
  obtain ⟨a,ha⟩ := meet
  obtain ⟨A,hA⟩ := H.affine s hs
  obtain ⟨B,hB⟩ := H.affine t ht
  have shape : sourceHull s ∩ sourceHull t = sourceHull (s ∩ t) := by
    simpa only [sourceHull,Finset.coe_inter] using K.convexHull_inter_convexHull hs ht
  rw [← shape]
  refine Subset.antisymm ?_ (image_inter_subset ..)
  rintro _ ⟨⟨x,hx,rfl⟩,⟨y,hy,eq⟩⟩
  have same := injective_on_incident (K.convexHull_subset_space ht) (K.convexHull_subset_space hs)
    (convex_convexHull ..) (convex_convexHull ..) H.locally B A hB hA ⟨ha.2,ha.1⟩ hy hx eq
  exact ⟨x,⟨hx,same ▸ hy⟩,rfl⟩

/-- The two actual physical apex rays of adjacent source faces satisfy the
separation property for a sheet-preserving prism frame. -/
theorem fold_wings {a b c d : R3} (hs : ({a,b,c} : Finset R3) ∈ K.faces)
    (ht : ({a,b,d} : Finset R3) ∈ K.faces) (different : c ≠ d)
    (normal : (physicalCoordinates (F b) - physicalCoordinates (F a)) ⨯₃
      (physicalCoordinates (F c) - physicalCoordinates (F a)) ≠ 0) :
    ¬ ∃ s t : ℝ, 0 < t ∧ physicalCoordinates (F d) - physicalCoordinates (F a) =
      s • (physicalCoordinates (F b) - physicalCoordinates (F a)) +
        t • (physicalCoordinates (F c) - physicalCoordinates (F a)) := by
  classical
  have sub : ({a,b,c} ∩ {a,b,d} : Finset R3) ⊆ {a,b} := by
    intro x hx
    simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton] at hx ⊢
    grind
  have meet : (sourceHull {a,b,c} ∩ sourceHull {a,b,d}).Nonempty :=
    ⟨a,subset_convexHull ℝ _ (Finset.mem_insert_self ..),subset_convexHull ℝ _ (Finset.mem_insert_self ..)⟩
  have inc := (H.intersection hs ht meet).le.trans <| convexHull_mono (𝕜 := ℝ) (image_mono (show
    (({a,b,c} ∩ {a,b,d} : Finset R3) : Set R3) ⊆ ({a,b} : Finset R3) from sub))
  apply separated_wings _ _ _ _ normal
  simpa only [vertexHull,Finset.coe_insert,Finset.coe_singleton,image_insert_eq,image_singleton,convexHull_pair] using inc

end ImmersedFaces
end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints
