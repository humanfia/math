-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/LiftedAffineImages.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.LevelTower

/-! The image in every stage of the actual compression tower is a finite
union of lifted convex polygons. Collapsed triangles still give honest
sections over their projected segment or point. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open Set Function Geometry Topology LeanEval.KnotTheory

variable {ρ : R3 → ℝ} {O : Set R3}

namespace AffineLevelDisk
variable (A : AffineLevelDisk ρ O)

private theorem face_section (L : LiftedDisk A.baseMap) (s : A.mesh.faces) :
    ∃ (D : Finset R3) (σ : C(↥(convexHull ℝ (D : Set R3)),L.ambient)), D.card ≤ 3 ∧
      (∀ z, L.projection (σ z) = z.val) ∧
      range σ = L.disk '' (Subtype.val ⁻¹' convexHull ℝ (s.val : Set R3)) := by
  classical
  let := L.hausdorff
  let T := convexHull ℝ (s.val : Set R3)
  let D := s.val.image A.map
  obtain ⟨l,aff⟩ := A.affine s.val s.property
  have imageEq : A.map '' T = convexHull ℝ (D : Set R3) := by
    rw [Set.image_congr aff,l.image_convexHull,Finset.coe_image]
    exact congrArg (convexHull ℝ) (Set.image_congr (fun x hx => (aff (subset_convexHull ℝ _ hx)).symm))
  have compact : IsCompact T := s.val.finite_toSet.isCompact_convexHull ℝ
  let := isCompact_iff_compactSpace.mp compact
  let p : C(T,↥(convexHull ℝ (D : Set R3))) := ⟨fun x => ⟨A.map x.val,imageEq ▸ mem_image_of_mem A.map x.property⟩,
    (A.map.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have onto : Surjective p := by
    intro z
    have member : z.val ∈ A.map '' T := imageEq.symm ▸ z.property
    obtain ⟨x,hx,eq⟩ := member
    exact ⟨⟨x,hx⟩,Subtype.ext eq⟩
  let i : C(T,A.mesh.space) := ContinuousMap.inclusion (A.mesh.convexHull_subset_space s.property)
  let F := rigidCoverOfAffine A.mesh A.map A.affine
  have unique {x y : T} (e : p x = p y) : L.disk (i x) = L.disk (i y) :=
    F.overlap_rigid L.projection L.localProjection.isLocallyInjective L.disk L.projects s s
      ⟨i x,x.property,i x,x.property,rfl⟩ (i x) x.property (i y) y.property (congrArg Subtype.val e)
  let σ (z : convexHull ℝ (D : Set R3)) := L.disk (i ((onto z).choose))
  have reads (x : T) : σ (p x) = L.disk (i x) := unique (onto (p x)).choose_spec
  have quotient := p.continuous.isClosedMap.isQuotientMap p.continuous onto
  have continuous : Continuous σ :=
    quotient.continuous_iff.mpr ((L.disk.continuous.comp i.continuous).congr (fun x => (reads x).symm))
  have card : s.val.card ≤ 3 := planar_face_card s.property fun x hx =>
    (show x ∈ flatSquare 2 from A.space ▸ A.mesh.subset_space s.property hx).2
  refine ⟨D,⟨σ,continuous⟩,Finset.card_image_le.trans card,?_,?_⟩
  · intro z
    exact (L.projects _).trans (congrArg Subtype.val (onto z).choose_spec)
  · ext y
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨i ((onto z).choose),(onto z).choose.property,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨p ⟨x.val,hx⟩,reads ⟨x.val,hx⟩⟩

/-- Each member of the finite family embeds upstairs and projects to its
own convex hull by the identity. Their union is the entire lifted disk. -/
theorem lifted_face_sections (L : LiftedDisk A.baseMap) :
    ∃ (D : A.mesh.faces → Finset R3)
      (σ : ∀ s, C(↥(convexHull ℝ (D s : Set R3)),L.ambient)),
      (∀ s, (D s).card ≤ 3) ∧ (∀ s z, L.projection (σ s z) = z.val) ∧
      (∀ s, IsEmbedding (σ s)) ∧ range L.disk = ⋃ s, range (σ s) := by
  let := L.hausdorff
  choose D σ card read imageEq using A.face_section L
  refine ⟨D,σ,card,read,fun s => ?_,?_⟩
  · let := isCompact_iff_compactSpace.mp ((D s).finite_toSet.isCompact_convexHull ℝ)
    exact ((σ s).continuous.isClosedEmbedding (fun u v eq =>
      Subtype.ext ((read s u).symm.trans ((congrArg L.projection eq).trans (read s v))))).isEmbedding
  · ext y
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨s,hs,hx⟩ := A.mesh.mem_space_iff.mp x.property
      exact mem_iUnion.mpr ⟨⟨s,hs⟩, (imageEq ⟨s,hs⟩).symm ▸ mem_image_of_mem L.disk hx⟩
    · intro hy
      obtain ⟨s,h⟩ := mem_iUnion.mp hy
      exact image_subset_range L.disk _ (imageEq s ▸ h)

end AffineLevelDisk
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
