import Submission.Seed.HSPort.hs_newman.Cyclic.CoverPushforward
import Submission.Obl.hs304_test_map_compactifications.Pullback

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_sheet_witt_comparison

open Set Function Topology
open Submission.Seed.HSPort.hs_newman.Cyclic

noncomputable section

variable {X Y U ι : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace U] {f : C(X, Y)} {y : Y}
    (c : CoverChart f y ι) (i : C(U, Y))
    (hi : IsOpenEmbedding i) (hbase : ∀ u, i u ∈ c.base)

/-- The actual inverse branch over the supplied open chart. -/
def coverLift (t : ι) : C(U, X) :=
  (c.lift t).comp ⟨fun u => ⟨i u, hbase u⟩, i.continuous.subtype_mk _⟩

include hi in
theorem coverLift_openEmbedding (t : ι) : IsOpenEmbedding (coverLift c i hbase t) := by
  apply (c.open_embedding t).comp
  exact IsOpenEmbedding.of_comp (fun u => (⟨i u, hbase u⟩ : c.base))
    c.open_base.isOpenEmbedding_subtypeVal hi

theorem coverLift_maps (t : ι) (u : U) : f (coverLift c i hbase t u) = i u :=
  c.proj_lift t ⟨i u, hbase u⟩

/-- The disjoint union of the restricted inverse branches. -/
def coverSumLift : C((Σ _ : ι, U), X) :=
  ⟨fun p => coverLift c i hbase p.1 p.2,
    continuous_sigma fun t => (coverLift c i hbase t).continuous⟩

include hi in
theorem coverSumLift_openEmbedding : IsOpenEmbedding (coverSumLift c i hbase) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
    (coverSumLift c i hbase).continuous
  · rintro ⟨t, u⟩ ⟨s, v⟩ h
    have hts : t = s := by
      by_contra hts
      exact Set.disjoint_left.mp (c.disjoint hts)
        (show coverLift c i hbase t u ∈ range (c.lift t) from ⟨_, rfl⟩)
        (show coverLift c i hbase t u ∈ range (c.lift s) from ⟨_, h.symm⟩)
    subst s
    have huv : u = v := hi.injective (by
      change coverLift c i hbase t u = coverLift c i hbase t v at h
      exact (coverLift_maps c i hbase t u).symm.trans
        ((congrArg f h).trans (coverLift_maps c i hbase t v)))
    subst v
    rfl
  · apply isOpenMap_sigma.mpr
    intro t
    exact (coverLift_openEmbedding c i hi hbase t).isOpenMap

theorem coverSumLift_range : range (coverSumLift c i hbase) = f ⁻¹' range i := by
  ext x
  constructor
  · rintro ⟨⟨t, u⟩, rfl⟩
    exact ⟨u, (coverLift_maps c i hbase t u).symm⟩
  · rintro ⟨u, hu⟩
    have hfx : x ∈ f ⁻¹' c.base := by
      change f x ∈ c.base
      rw [← hu]
      exact hbase u
    rw [c.cover] at hfx
    obtain ⟨t, b, hb⟩ := mem_iUnion.mp hfx
    have hbu : b.val = i u := by
      rw [← c.proj_lift t b, hb, hu]
    refine ⟨⟨t, u⟩, ?_⟩
    change c.lift t ⟨i u, hbase u⟩ = x
    have hb' : b = (⟨i u, hbase u⟩ : c.base) := Subtype.ext hbu
    rw [← hb', hb]

/-- The complete preimage of the open chart is a genuine sum of copies of it. -/
def coverPreimageHomeomorph : (Σ _ : ι, U) ≃ₜ f ⁻¹' range i :=
  (coverSumLift_openEmbedding c i hi hbase).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (coverSumLift_range c i hbase))

/-- Projection of the complete inverse image to the open chart. -/
def coverProjection : C(f ⁻¹' range i, U) :=
  ⟨fun x => ((coverPreimageHomeomorph c i hi hbase).symm x).2,
    (continuous_sigma fun _ => continuous_id).comp
      (coverPreimageHomeomorph c i hi hbase).symm.continuous⟩

theorem coverProjection_maps (x : f ⁻¹' range i) :
    i (coverProjection c i hi hbase x) = f x.val := by
  have h := (coverPreimageHomeomorph c i hi hbase).apply_symm_apply x
  have hv := congrArg (fun z : f ⁻¹' range i => f z.val) h
  change f (coverSumLift c i hbase
    ((coverPreimageHomeomorph c i hi hbase).symm x)) = f x.val at hv
  rw [← hv]
  exact (coverLift_maps c i hbase _ _).symm

/-- The genuine inverse image square to which proper/open base change applies. -/
theorem coverProjection_pullback :
    CategoryTheory.IsPullback
      (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(f ⁻¹' range i, X)))
      (TopCat.ofHom (coverProjection c i hi hbase)) (TopCat.ofHom f) (TopCat.ofHom i) := by
  apply Submission.Obl.hs304_test_map_compactifications.isPullback_of_isEmbedding
  · ext x
    exact (coverProjection_maps c i hi hbase x).symm
  · exact IsEmbedding.subtypeVal
  · exact hi.injective
  · intro x hx
    exact ⟨⟨x, hx⟩, rfl⟩

theorem coverProjection_proper [Finite ι] : IsProperMap (coverProjection c i hi hbase) := by
  have hp : IsProperMap (fun p : (Σ _ : ι, U) => p.2) := by
    apply isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    refine ⟨continuous_sigma (fun _ => continuous_id), ?_, ?_⟩
    · intro s hs
      have he : (fun p : (Σ _ : ι, U) => p.2) '' s =
          ⋃ t : ι, Sigma.mk t ⁻¹' s := by
        ext u
        simp only [mem_image, mem_iUnion, mem_preimage]
        constructor
        · rintro ⟨⟨t, v⟩, hv, rfl⟩
          exact ⟨t, hv⟩
        · rintro ⟨t, ht⟩
          exact ⟨⟨t, u⟩, ht, rfl⟩
      rw [he]
      exact isClosed_iUnion_of_finite fun t => hs.preimage continuous_sigmaMk
    · intro u
      have he : (fun p : (Σ _ : ι, U) => p.2) ⁻¹' {u} =
          range (fun t : ι => (⟨t, u⟩ : Σ _ : ι, U)) := by
        ext ⟨t, v⟩
        simp only [mem_preimage, mem_singleton_iff, mem_range]
        constructor
        · rintro rfl
          exact ⟨t, rfl⟩
        · rintro ⟨s, hs⟩
          exact (congrArg Sigma.snd hs).symm
      rw [he]
      exact (Set.finite_range _).isCompact
  exact hp.comp (coverPreimageHomeomorph c i hi hbase).symm.isProperMap

/-- Each restricted sheet is a literal copy of the supplied chart. -/
def coverSheetInclusion (t : ι) : C(U, f ⁻¹' range i) :=
  ⟨fun u => coverPreimageHomeomorph c i hi hbase ⟨t, u⟩,
    (coverPreimageHomeomorph c i hi hbase).continuous.comp continuous_sigmaMk⟩

theorem coverSheetInclusion_open (t : ι) :
    IsOpenEmbedding (coverSheetInclusion c i hi hbase t) :=
  (coverPreimageHomeomorph c i hi hbase).isOpenEmbedding.comp .sigmaMk

theorem coverSheetInclusion_closed (t : ι) :
    IsClosedEmbedding (coverSheetInclusion c i hi hbase t) :=
  (coverPreimageHomeomorph c i hi hbase).isClosedEmbedding.comp .sigmaMk

theorem coverProjection_sheet (t : ι) (u : U) :
    coverProjection c i hi hbase (coverSheetInclusion c i hi hbase t u) = u :=
  congrArg Sigma.snd ((coverPreimageHomeomorph c i hi hbase).symm_apply_apply ⟨t, u⟩)

theorem coverSheetInclusion_disjoint :
    Pairwise (Disjoint on fun t => range (coverSheetInclusion c i hi hbase t)) := by
  intro t s hts
  apply Set.disjoint_left.mpr
  rintro x ⟨u, hu⟩ ⟨v, hv⟩
  exact hts (congrArg Sigma.fst
    ((coverPreimageHomeomorph c i hi hbase).injective (hu.trans hv.symm)))

theorem coverSheetInclusion_cover :
    (⋃ t, range (coverSheetInclusion c i hi hbase t)) = univ := by
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨⟨t, u⟩, rfl⟩ := (coverPreimageHomeomorph c i hi hbase).surjective x
  exact mem_iUnion.mpr ⟨t, u, rfl⟩

/-- A genuine cover chart transports along the specified source and target
homeomorphisms. This permits using the one-point cover in the sphere model. -/
def conjugateCoverChart {X' Y' : Type} [TopologicalSpace X'] [TopologicalSpace Y']
    (a : X ≃ₜ X') (b : Y ≃ₜ Y') :
    CoverChart ((b : C(Y, Y')).comp (f.comp (a.symm : C(X', X)))) (b y) ι := by
  let e := b.isEmbedding.homeomorphImage c.base
  refine {
    base := b '' c.base
    open_base := b.isOpenMap _ c.open_base
    mem_base := ⟨y, c.mem_base, rfl⟩
    lift := fun t => (a : C(X, X')).comp ((c.lift t).comp (e.symm : C(b '' c.base, c.base)))
    open_embedding := fun t => a.isOpenEmbedding.comp
      ((c.open_embedding t).comp e.symm.isOpenEmbedding)
    proj_lift := ?_
    disjoint := ?_
    cover := ?_ }
  · intro t z
    change b (f (a.symm (a (c.lift t (e.symm z))))) = z.val
    rw [a.symm_apply_apply, c.proj_lift]
    exact congrArg Subtype.val (e.apply_symm_apply z)
  · intro t s hts
    apply Set.disjoint_left.mpr
    rintro z ⟨u, hu⟩ ⟨v, hv⟩
    change a (c.lift t (e.symm u)) = z at hu
    change a (c.lift s (e.symm v)) = z at hv
    exact Set.disjoint_left.mp (c.disjoint hts)
      (show c.lift t (e.symm u) ∈ range (c.lift t) from ⟨_, rfl⟩)
      (show c.lift t (e.symm u) ∈ range (c.lift s) from
        ⟨_, a.injective (hv.trans hu.symm)⟩)
  · ext z
    constructor
    · rintro ⟨w, hw, hwz⟩
      have hfx : a.symm z ∈ f ⁻¹' c.base := by
        change f (a.symm z) ∈ c.base
        have hz : w = f (a.symm z) := b.injective hwz
        exact hz ▸ hw
      rw [c.cover] at hfx
      obtain ⟨t, u, hu⟩ := mem_iUnion.mp hfx
      refine mem_iUnion.mpr ⟨t, e u, ?_⟩
      change a (c.lift t (e.symm (e u))) = z
      rw [e.symm_apply_apply, hu, a.apply_symm_apply]
    · rintro hz
      obtain ⟨t, u, rfl⟩ := mem_iUnion.mp hz
      refine ⟨(e.symm u).val, (e.symm u).property, ?_⟩
      change b (e.symm u).val = b (f (a.symm (a (c.lift t (e.symm u)))))
      rw [a.symm_apply_apply, c.proj_lift]

end

end Submission.Obl.hs304_local_sheet_witt_comparison
