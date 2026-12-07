-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/RimMesh.lean.
-- Adapted from o150/x0392 at 715ed45, RimMesh.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.SeparatedStars
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints

open Set Function Topology Geometry LeanEval.KnotTheory

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints

/-- Refine an immersed mesh with singleton fibers on a compact rim. Every vertex needed
to fix a neighborhood of the rim is then absent from every face involved in a collision. -/
theorem protected_rim_mesh {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (K : SimplicialComplex ℝ R3) (fin : K.faces.Finite) (f : R3 → Y) (cf : ContinuousOn f K.space)
    (loc : IsLocallyInjective (K.space.domRestrict f)) {R : Set R3} (cr : IsCompact R)
    (clean : ∀ x ∈ R, ∀ y ∈ K.space, f x = f y → x = y) :
    ∃ (J : SimplicialComplex ℝ R3) (B U : Set R3), J.faces.Finite ∧ J.space = K.space ∧
      (∀ u ∈ J.faces, ∃ s ∈ K.faces, convexHull ℝ (u : Set R3) ⊆ convexHull ℝ (s : Set R3)) ∧
      IsOpen U ∧ R ⊆ U ∧
      (∀ u ∈ J.faces, (U ∩ convexHull ℝ (u : Set R3)).Nonempty → (u : Set R3) ⊆ B) ∧
      ∀ u ∈ J.faces, ∀ x ∈ convexHull ℝ (u : Set R3), ∀ y ∈ K.space,
        x ≠ y → f x = f y → Disjoint (u : Set R3) B := by
  classical
  have : CompactSpace K.space := isCompact_iff_compactSpace.mp
    (fin.isCompact_biUnion (fun s _ => s.finite_toSet.isCompact_convexHull ℝ))
  let S := Subtype.val '' locus (K.space.domRestrict f)
  have cs : IsCompact S := (compact_locus _ (continuousOn_iff_continuous_domRestrict.mp cf) loc).image
    continuous_subtype_val
  have dis : Disjoint R S := by
    apply Set.disjoint_left.mpr
    rintro _ hr ⟨x,⟨y,ne,eq⟩,rfl⟩
    exact ne (Subtype.ext (clean _ hr _ y.2 eq))
  obtain ⟨J,fj,space,refine,sep⟩ := refine_separated_stars K fin cr cs dis
  let H (u : Finset R3) := convexHull ℝ (u : Set R3)
  let marked := {u ∈ J.faces | (R ∩ H u).Nonempty}
  let B := ⋃ u ∈ marked, H u
  let U := (⋃ u ∈ J.faces \ marked, H u)ᶜ
  have ou : IsOpen U := (fj.sdiff.isClosed_biUnion (fun u _ => (u.finite_toSet.isCompact_convexHull ℝ).isClosed)).isOpen_compl
  refine ⟨J,B,U,fj,space,refine,ou,?_,?_,?_⟩
  · intro x hx bad
    obtain ⟨u,hum,hu⟩ := mem_iUnion₂.mp bad
    exact hum.2 ⟨hum.1,x,hx,hu⟩
  · rintro u hu ⟨x,hx,hxu⟩
    have has : u ∈ marked := by
      by_contra hn
      exact hx (mem_iUnion₂.mpr ⟨u,⟨hu,hn⟩,hxu⟩)
    exact (subset_convexHull ℝ _).trans (fun _ h => mem_iUnion₂.mpr ⟨u,has,h⟩)
  · intro u hu x hx y hy ne eq
    have xd : x ∈ K.space := space ▸ J.convexHull_subset_space hu hx
    have sx : x ∈ S := ⟨⟨x,xd⟩,⟨⟨y,hy⟩,fun h => ne (congrArg Subtype.val h),eq⟩,rfl⟩
    apply Set.disjoint_left.mpr
    intro z hz hB
    obtain ⟨v,hv,hzv⟩ := mem_iUnion₂.mp hB
    exact Set.disjoint_left.mp (sep v hv.1 u hu hv.2 ⟨x,sx,hx⟩) hzv (subset_convexHull ℝ _ hz)

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints
