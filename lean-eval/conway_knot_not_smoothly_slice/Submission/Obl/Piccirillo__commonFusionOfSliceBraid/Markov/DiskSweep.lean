import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.PolygonalImage

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks

open Set Function AffineMap LeanEval.KnotTheory
open Lib.PolygonalMoves Lib.PolyhedralRegions
open Piccirillo__mapTriangleMoveThroughFinitePL
open Piccirillo__rectangularLinkOfGridReading (finitePL_refl finitePL_symm finitePL_trans)

def RelativeSlide (C S T : Set R3) : Prop :=
  ∃ g : R3 ≃ₜ R3, FinitePL g ∧ EqOn g id C ∧ g '' S = T

theorem RelativeSlide.refl (C S : Set R3) : RelativeSlide C S S :=
  ⟨Homeomorph.refl _,finitePL_refl,fun _ _ => rfl,image_id _⟩

theorem RelativeSlide.symm {C S T : Set R3} (h : RelativeSlide C S T) : RelativeSlide C T S := by
  obtain ⟨g,pl,off,rfl⟩ := h
  refine ⟨g.symm,finitePL_symm pl,fun x hx => g.symm_apply_eq.mpr (off hx).symm,?_⟩
  rw [image_image]
  simp

theorem RelativeSlide.trans {C S T U : Set R3} (h : RelativeSlide C S T) (k : RelativeSlide C T U) :
    RelativeSlide C S U := by
  obtain ⟨f,pf,ff,rfl⟩ := h
  obtain ⟨g,pg,fg,rfl⟩ := k
  exact ⟨f.trans g,finitePL_trans pf pg,fun x hx => (congrArg g (ff hx)).trans (fg hx),(image_image (⇑g) (⇑f) S).symm⟩

/-- A slide keeping a neighboring arc fixed extends to the union of the two arcs. -/
theorem RelativeSlide.adjoin {C D S T : Set R3} (h : RelativeSlide (C ∪ D) S T) :
    RelativeSlide C (S ∪ D) (T ∪ D) := by
  obtain ⟨g,pl,fix,rfl⟩ := h
  refine ⟨g,pl,fix.mono subset_union_left,?_⟩
  rw [image_union,(fix.mono subset_union_right).image_eq,image_id]

theorem cut_affine_segment {f : R3 → R3} {a b : R3} {A : R3 →ᵃ[ℝ] R3} (eq : EqOn f A (side a b)) :
    f '' side a b = side (f a) (f b) := by
  rw [eq.image_eq,side,image_segment,←eq (left_mem_segment ..),←eq (right_mem_segment ..)]

theorem ScaledDisplacementOn.segment_image_cuts {f : R3 → R3} {D : Set R3} (h : ScaledDisplacementOn f D)
    (a b : R3) (sub : side a b ⊆ D) : IsCompact (f '' side a b) ∧ HasCutPlanes (f '' side a b) := by
  apply h.segment_induction (fun a b => IsCompact (f '' side a b) ∧ HasCutPlanes (f '' side a b)) _ _ a b sub
  · intro u v _ A eq
    rw [cut_affine_segment eq]
    apply compact_cut_segments
    exact ⟨{(f u,f v)},by simp⟩
  · intro u v p hp left right
    rw [← split_side (openSegment_subset_segment ℝ _ _ hp),image_union]
    exact ⟨left.1.union right.1,left.2.union right.2⟩

theorem cuts_image_of_segments {f : R3 → R3} {D : Set R3} (h : ScaledDisplacementOn f D)
    {E : Set R3} (sub : E ⊆ D) (segs : ∃ T : Finset (R3 × R3), E = ⋃ e ∈ T, side e.1 e.2) :
    IsCompact (f '' E) ∧ HasCutPlanes (f '' E) := by
  obtain ⟨T,rfl⟩ := segs
  rw [← iUnion_subtype (· ∈ T) (fun e => side e.val.1 e.val.2),image_iUnion]
  have each (e : T) := h.segment_image_cuts e.val.1 e.val.2
    ((subset_iUnion₂_of_subset e.val e.2 Subset.rfl).trans sub)
  exact ⟨isCompact_iUnion (fun e => (each e).1),HasCutPlanes.iUnion _ (fun e => (each e).2)⟩

/-- The sweep asks only for a PL map between the two boundary arcs, relative
to an arbitrary compact polyhedral obstacle. The parametrized disk itself
can have arbitrary codimension-one folds. -/
def SweepsMarkedDisk (f : R3 → R3) (a b c : R3) : Prop :=
  ∀ C : Set R3, IsCompact C → HasCutPlanes C →
    (∀ x ∈ disk a b c, f x ∈ C → x = a ∨ x = b) →
    RelativeSlide C (f '' side a b) (f '' side a c ∪ f '' side c b)

theorem SweepsMarkedDisk.swap {f a b c} (h : SweepsMarkedDisk f a b c) : SweepsMarkedDisk f b a c := by
  intro C compact poly clear
  have m := h C compact poly (fun x hx hc => (clear x (disk_swap a b c ▸ hx) hc).symm)
  simpa only [side,segment_symm ℝ b a,segment_symm ℝ b c,segment_symm ℝ a c,union_comm] using m

private theorem apex_not_on_base {a b c : R3} (hi : Independent a b c) : c ∉ side a b := by
  obtain ⟨L,ha,hb,hc⟩ := hi 0 0 1
  intro h
  have hp := ((convex_singleton (0:ℝ)).affine_preimage L).segment_subset
    (show a ∈ L ⁻¹' {0} from ha) (show b ∈ L ⁻¹' {0} from hb) h
  exact zero_ne_one ((show L c = 0 from hp).symm.trans hc)

private theorem affine_disk_independent {f : R3 → R3} {a b c : R3} {A : R3 →ᵃ[ℝ] R3}
    (ind : Independent a b c) (inj : InjOn f (disk a b c)) (aff : EqOn f A (disk a b c)) :
    Independent (f a) (f b) (f c) := by
  obtain ⟨ha,hb,hc⟩ := disk_vertices a b c
  obtain ⟨sab,sac,scb⟩ := disk_sides a b c
  have recover {x u v : R3} (hx : x ∈ disk a b c) (hs : side u v ⊆ disk a b c) :
      f x ∈ side (f u) (f v) → x ∈ side u v := by
    rw [←cut_affine_segment (aff.mono hs)]
    rintro ⟨y,hy,eq⟩
    exact inj (hs hy) hx eq ▸ hy
  rcases independent_or_collinear (c := f c) (inj.ne ha hb ind.ne) with ok | col
  · exact ok
  · exfalso
    rcases col.wbtw_or_wbtw_or_wbtw with h | h | h
    · exact apex_not_on_base ind.rotate.rotate.swap (recover hb sac h.mem_segment)
    · exact apex_not_on_base ind (recover hc sab h.symm.mem_segment)
    · exact apex_not_on_base ind.rotate.swap (recover ha scb h.mem_segment)

theorem sweep_affine_disk {f : R3 → R3} {a b c : R3} {A : R3 →ᵃ[ℝ] R3} (ind : Independent a b c)
    (inj : InjOn f (disk a b c)) (aff : EqOn f A (disk a b c)) : SweepsMarkedDisk f a b c := by
  intro C compact poly clear
  obtain ⟨ha,hb,hc⟩ := disk_vertices a b c
  obtain ⟨sab,sac,scb⟩ := disk_sides a b c
  have im : f '' disk a b c = disk (f a) (f b) (f c) := by
    rw [aff.image_eq]
    simp [disk,A.image_convexHull,aff ha,aff hb,aff hc]
  have avoid : C ∩ disk (f a) (f b) (f c) ⊆ {f a,f b} := by
    rw [←im]
    rintro _ ⟨hf,⟨x,hx,rfl⟩⟩
    exact (clear x hx hf).imp (congrArg f) (congrArg f)
  obtain ⟨g,pl,fix,_,_,eq⟩ := finitePL_triangle_image (affine_disk_independent ind inj aff) compact poly avoid
  rw [cut_affine_segment (aff.mono sab),cut_affine_segment (aff.mono sac),cut_affine_segment (aff.mono scb)]
  exact ⟨g,pl,fix,eq⟩

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks
