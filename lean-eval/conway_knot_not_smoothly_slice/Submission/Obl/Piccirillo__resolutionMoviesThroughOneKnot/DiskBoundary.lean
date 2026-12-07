-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/DiskBoundary.lean.
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.Incidence
import Submission.Obl.Piccirillo__cutRibbonImmersionIntoDisksAndBands.Rims
import Submission.Obl.Piccirillo__collarTriangulatedRegion.OpenDisk

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot

open Function Set Filter Topology LeanEval.KnotTheory
open Submission.Lib.RibbonSurface Submission.Lib.RibbonBoundary Submission.Lib.BandedUnlink
open Submission.Obl.Piccirillo__cutRibbonImmersionIntoDisksAndBands (frontier_rim)
open Submission.Obl.Piccirillo__matchSplitRims (SimpleLoop unitCircle_simpleLoop unitCircle_range)

noncomputable section

private theorem plane_open_range {U : Set Plane} (ho : IsOpen U) {f : U → Plane}
    (hc : Continuous f) (hi : Injective f) : IsOpen (range f) := by
  let E := EuclideanSpace ℝ (Fin 2)
  let e := (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := Plane) (F := E)
    (by simp [E, Plane, Module.finrank_prod])).toHomeomorph
  let g (x : e.symm ⁻¹' U) : U := ⟨e.symm x, x.property⟩
  have cg : Continuous g := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _
  have ig : Injective g := fun x y h => Subtype.ext (e.symm.injective (congrArg Subtype.val h))
  have sg : Surjective g := fun x => ⟨⟨e x, by simp [x.property]⟩,
    Subtype.ext (e.symm_apply_apply x)⟩
  have h := Piccirillo__collarTriangulatedRegion.open_range_disk (ho.preimage e.symm.continuous)
    (e ∘ f ∘ g) (e.continuous.comp (hc.comp cg)) (e.injective.comp (hi.comp ig))
  rw [← comp_assoc, sg.range_comp, range_comp] at h
  simpa using h.preimage e.continuous

/-- Invariance of domain, applied in both directions, identifies the ambient
interiors of two homeomorphic subsets of the parameter plane. -/
theorem interior_iff_of_plane_homeomorph {S T : Set Plane} (e : S ≃ₜ T) (x : S) :
    (e x : Plane) ∈ interior T ↔ x.val ∈ interior S := by
  have fw {A C : Set Plane} (h : A ≃ₜ C) (p : A) (hp : p.val ∈ interior A) :
      (h p : Plane) ∈ interior C := by
    let g : interior A → Plane := Subtype.val ∘ h ∘ inclusion interior_subset
    have cg : Continuous g := continuous_subtype_val.comp
      (h.continuous.comp (continuous_inclusion interior_subset))
    have ig : Injective g := Subtype.val_injective.comp
      (h.injective.comp (inclusion_injective interior_subset))
    have sub : range g ⊆ C := by
      rintro _ ⟨z,rfl⟩
      exact (h (inclusion interior_subset z)).property
    exact interior_maximal sub (plane_open_range isOpen_interior cg ig) ⟨⟨p.val,hp⟩,rfl⟩
  exact ⟨fun h => by simpa using fw e.symm (e x) h, fw e x⟩

variable {d : ℕ} (B : Presentation d)

theorem disk_embedding (i : Fin B.disks) : Topology.IsEmbedding (B.disk i) := by
  let _ : CompactSpace ↥disk2 := isCompact_iff_compactSpace.mp Lib.SliceHandle.disk2_compact
  apply ((B.disk i).continuous.isClosedEmbedding _).isEmbedding
  intro x y h
  exact congrArg Prod.snd (B.embeddedDisks (a₁ := (i,x)) (a₂ := (i,y)) (congrArg B.spatial h))

def diskChart (i : Fin B.disks) : ↥disk2 ≃ₜ diskSet B i := (disk_embedding B i).toHomeomorph

private theorem frontier_unit_disk : frontier disk2 = circle1 := by
  simpa [domain,rim] using frontier_rim 0

def diskBoundaryParam (i : Fin B.disks) (t : ℝ) : Plane :=
  B.disk i ⟨unitCircle t, (show unitCircle t ∈ circle1 from unitCircle_range ▸ mem_range_self t).le⟩

theorem range_diskBoundaryParam (i : Fin B.disks) :
    range (diskBoundaryParam B i) = frontier (diskSet B i) := by
  have key (x : ↥disk2) : B.disk i x ∈ frontier (diskSet B i) ↔ x.val ∈ circle1 := by
    rw [← frontier_unit_disk, frontier, frontier, (diskSet_closed B i).closure_eq,
      Lib.SliceHandle.disk2_compact.isClosed.closure_eq]
    have iff := interior_iff_of_plane_homeomorph (diskChart B i) x
    exact ⟨fun h => ⟨x.property,fun hx => h.2 (iff.mpr hx)⟩,
      fun h => ⟨mem_range_self x,fun hi => h.2 (iff.mp hi)⟩⟩
  ext p
  constructor
  · rintro ⟨t,rfl⟩
    exact (key _).mpr (unitCircle_range ▸ mem_range_self t)
  · intro hp
    obtain ⟨x,rfl⟩ := (diskSet_closed B i).frontier_subset hp
    obtain ⟨t,he⟩ := (unitCircle_range.symm ▸ (key x).mp hp : x.val ∈ range unitCircle)
    exact ⟨t,congrArg (B.disk i) (Subtype.ext he)⟩

theorem foot_subset_disk_frontier (j : Fin B.bands) (s : Bool) :
    foot B j s ⊆ frontier (diskPart d B.band) := by
  rintro _ ⟨v,hv,rfl⟩
  let u : ℝ := if s then 1 else 0
  have footmem : B.band j (u,v) ∈ foot B j s := ⟨v,hv,rfl⟩
  refine ⟨subset_closure (foot_in_diskPart B j s footmem),?_⟩
  let f (a : ℝ) := B.band j (a,v)
  have cf : Continuous f := (B.bandSmooth j).continuous.comp (continuous_id.prodMk continuous_const)
  have outside : MapsTo f (Ioo 0 1) (diskPart d B.band)ᶜ := by
    intro a ha h
    exact h.2 (mem_iUnion_of_mem j ⟨(a,v),⟨ha,hv⟩,rfl⟩)
  have hu : u ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    cases s <;> simp [u]
  exact (show f u ∈ (interior (diskPart d B.band))ᶜ by
    rw [← closure_compl]; exact outside.closure cf hu)

/-- The lower resolution retains the rim outside the open strips and uses
both attaching edges at each band. -/
theorem frontier_diskPart :
    frontier (diskPart d B.band) =
      (diskPart d B.band ∩ rim d) ∪ ⋃ j, ⋃ s, foot B j s := by
  have cl : IsClosed (diskPart d B.band) := diskSet_cover B ▸ isClosed_iUnion_of_finite (diskSet_closed B)
  ext x
  constructor
  · intro hx
    have part := cl.frontier_subset hx
    by_cases hb : x ∈ ⋃ j, bandSet B j
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hb
      obtain ⟨i,hi⟩ := mem_iUnion.mp (diskSet_cover B ▸ part : x ∈ ⋃ i, diskSet B i)
      obtain ⟨s,hs,_⟩ := joint_at_foot B hj hi
      exact Or.inr (mem_iUnion_of_mem j (mem_iUnion_of_mem s hs))
    · refine Or.inl ⟨part,?_⟩
      rw [← frontier_rim]
      refine ⟨subset_closure part.1,fun hi => hx.2 ?_⟩
      apply mem_interior_iff_mem_nhds.mpr
      filter_upwards [mem_interior_iff_mem_nhds.mp hi,
        (isClosed_iUnion_of_finite (bandSet_closed B)).isOpen_compl.mem_nhds hb] with y hy hn
      refine ⟨hy,fun h => hn ?_⟩
      obtain ⟨j,a,ha,rfl⟩ := mem_iUnion.mp h
      exact mem_iUnion_of_mem j ⟨a,⟨Ioo_subset_Icc_self ha.1, ha.2⟩,rfl⟩
  · rintro (⟨hp,hr⟩ | hf)
    · refine ⟨subset_closure hp,fun hi => ?_⟩
      exact ((frontier_rim d).symm ▸ hr : x ∈ frontier (domain d)).2 (interior_mono sdiff_subset hi)
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hf
      obtain ⟨s,hs⟩ := mem_iUnion.mp hj
      exact foot_subset_disk_frontier B j s hs

/-- A disk and the full disk part have the same germ along that disk. -/
theorem diskPart_germ {i : Fin B.disks} {p : Plane} (hp : p ∈ diskSet B i) :
    diskPart d B.band =ᶠ[𝓝 p] diskSet B i := by
  have other (j : Fin B.disks) : ∀ᶠ x in 𝓝 p, x ∈ diskSet B j → j = i := by
    by_cases eq : j = i
    · exact Eventually.of_forall fun _ _ => eq
    · filter_upwards [(diskSet_closed B j).isOpen_compl.mem_nhds
        (fun hj => eq (disk_eq_of_meet B hj hp))] with x hx using fun hj => (hx hj).elim
  rw [← diskSet_cover B]
  filter_upwards [eventually_all.mpr other] with x hx
  constructor
  · intro h
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    exact hx j hj ▸ hj
  · exact mem_iUnion_of_mem i

theorem iUnion_diskBoundaryParam : (⋃ i, range (diskBoundaryParam B i)) =
    frontier (diskPart d B.band) := by
  simp_rw [range_diskBoundaryParam]
  ext x
  constructor
  · intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    have g := diskPart_germ B ((diskSet_closed B i).frontier_subset hi)
    refine ⟨subset_closure (g.self_of_nhds.mpr ((diskSet_closed B i).frontier_subset hi)),fun h => hi.2 ?_⟩
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [g, mem_interior_iff_mem_nhds.mp h] with y hy hy' using hy.mp hy'
  · intro h
    have cl : IsClosed (diskPart d B.band) := diskSet_cover B ▸ isClosed_iUnion_of_finite (diskSet_closed B)
    obtain ⟨i,hi⟩ := mem_iUnion.mp (diskSet_cover B ▸ cl.frontier_subset h : x ∈ ⋃ i, diskSet B i)
    exact mem_iUnion_of_mem i ⟨subset_closure hi, fun h' => h.2
      (interior_mono (show diskSet B i ⊆ diskPart d B.band from diskSet_cover B ▸ subset_iUnion _ i) h')⟩

def lowerLoop (i : Fin B.disks) := B.spatial ∘ diskBoundaryParam B i

theorem lowerLoop_simple (i : Fin B.disks) : SimpleLoop (lowerLoop B i) := by
  let c (t : ℝ) : ↥disk2 := ⟨unitCircle t, (show unitCircle t ∈ circle1 from unitCircle_range ▸ mem_range_self t).le⟩
  have hc : Continuous c := unitCircle_simpleLoop.cont.subtype_mk _
  refine ⟨B.smooth.continuous.comp ((B.disk i).continuous.comp hc), ?_, ?_⟩
  · intro t
    apply congrArg B.spatial
    apply congrArg (B.disk i)
    exact Subtype.ext (unitCircle_simpleLoop.per t)
  · intro x hx y hy eq
    have he := B.embeddedDisks (a₁ := (i,c x)) (a₂ := (i,c y)) eq
    exact unitCircle_simpleLoop.inj hx hy (congrArg (fun p : Fin B.disks × ↥disk2 => p.2.val) he)

theorem lowerLoop_disjoint : Pairwise fun i j => Disjoint (range (lowerLoop B i)) (range (lowerLoop B j)) := by
  intro i j ne
  apply disjoint_left.mpr
  rintro _ ⟨s,rfl⟩ ⟨t,eq⟩
  let c (t : ℝ) : ↥disk2 := ⟨unitCircle t, (show unitCircle t ∈ circle1 from unitCircle_range ▸ mem_range_self t).le⟩
  exact ne (congrArg Prod.fst (B.embeddedDisks (a₁ := (i,c s)) (a₂ := (j,c t)) eq.symm))

theorem lowerLoop_image :
    (⋃ i, range (lowerLoop B i)) =
      B.spatial '' ((diskPart d B.band ∩ rim d) ∪ ⋃ j, ⋃ s, foot B j s) := by
  simp_rw [lowerLoop, range_comp]
  rw [← image_iUnion, iUnion_diskBoundaryParam, frontier_diskPart]

end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot
