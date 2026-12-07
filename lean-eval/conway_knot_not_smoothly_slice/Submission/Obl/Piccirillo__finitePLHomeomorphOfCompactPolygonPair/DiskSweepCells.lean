import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.DiskSweepArcs
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.TriangleCutInduction

open Set Function LeanEval.KnotTheory AffineMap
open Submission.Lib.PolygonSubdivision Submission.Lib.PolygonalMoves
open Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.DiskSweep

/-- The second arc is already in physical space. It need only attach at the
endpoints of the edge and can extend outside the chart. -/
def SweepsDisk (f : R3 → R3) (a b c : R3) : Prop :=
  ∀ C, PolyArc (f b) (f a) C →
    (∀ z ∈ C, z ∈ f '' disk a b c → z = f a ∨ z = f b) →
    Relation.EqvGen TriangleMove ((f '' side a b) ∪ C)
      (((f '' side a c) ∪ (f '' side c b)) ∪ C)

theorem SweepsDisk.swap {f a b c} (sweep : SweepsDisk f a b c) : SweepsDisk f b a c := by
  intro C arc clear
  have move := sweep C arc.symm (fun x hx hd => (clear x hx (disk_swap a b c ▸ hd)).symm)
  rw [show side b a = side a b from segment_symm ..,
    show side b c = side c b from segment_symm ..,show side c a = side a c from segment_symm ..,
    union_comm (f '' side c b)]
  exact move

theorem on_uncut_triangle {f : R3 → R3} {a b c : R3} (hi : Independent a b c)
    (cf : ContinuousOn f (disk a b c)) (inj : InjOn f (disk a b c))
    (F : Finset (R3 →ᵃ[ℝ] R3)) (sel : ∀ x ∈ disk a b c, ∃ A ∈ F, f x = A x)
    (cuts : ∀ L ∈ traceCuts F, OnOneSide L {a,b,c}) : SweepsDisk f a b c := by
  have conv : Convex ℝ (disk a b c) := convex_convexHull ..
  have chord {u v} (hu : u ∈ disk a b c) (hv : v ∈ disk a b c) :
      f '' side u v = side (f u) (f v) := by
    have sub := conv.segment_subset hu hv
    obtain ⟨A,hA⟩ := formula_on_uncut_segment (cf.mono sub) F (fun x hx => sel x (sub hx))
      (fun L hL => (OnOneSide.hull (cuts L hL)).mono sub)
    change f '' segment ℝ u v = segment ℝ (f u) (f v)
    rw [image_congr hA,image_segment,← hA (left_mem_segment ..),← hA (right_mem_segment ..)]
  obtain ⟨ha,hb,hc⟩ := disk_vertices a b c
  have imageConv : Convex ℝ (f '' disk a b c) := by
    apply convex_iff_segment_subset.mpr
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
    change side (f u) (f v) ⊆ f '' disk a b c
    rw [← chord hu hv]
    exact image_mono (conv.segment_subset hu hv)
  have contains := disk_le imageConv (mem_image_of_mem f ha) (mem_image_of_mem f hb) (mem_image_of_mem f hc)
  intro C arc clear
  rw [chord ha hb,chord ha hc,chord hc hb]
  apply Relation.EqvGen.rel
  apply move_of_arc arc (fun z hz h => clear z hz (contains h)) (fun h => hi.ne (inj ha hb h))
  apply (embedded_append [f a] [f c] (f b)).2
  refine ⟨embedded_single (fun h => hi.rotate.rotate.ne (inj ha hc h).symm),
    embedded_single (fun h => hi.rotate.ne (inj hc hb h).symm),?_⟩
  simp only [List.headD_cons,trace_single]
  change ∀ x ∈ side (f a) (f c), x ∈ side (f c) (f b) → x = f c
  rw [← chord ha hc,← chord hc hb]
  rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,eq⟩
  have vu := inj (conv.segment_subset hc hb hv) (conv.segment_subset ha hc hu) eq
  exact congrArg f (hi.corner u hu (vu ▸ hv))

/-- Incidences in the two physical subdisks determined by a cut from the
apex to an interior point of the opposite side. -/
structure CutImages (f : R3 → R3) (a b c p : R3) : Prop where
  left : f '' disk a p c ⊆ f '' disk a b c
  right : f '' disk p b c ⊆ f '' disk a b c
  omitB : f b ∉ f '' disk a p c
  omitA : f a ∉ f '' disk p b c
  omitC : f c ∉ f '' side a p
  sidePB : ∀ z ∈ f '' side p b, z ∈ f '' disk a p c → z = f p
  sideAP : ∀ z ∈ f '' side a p, z ∈ f '' disk p b c → z = f p
  sideAC : ∀ z ∈ f '' side a c, z ∈ f '' disk p b c → z = f c

theorem cut_images {f : R3 → R3} {a b c p : R3} (hi : Independent a b c)
    (hp : p ∈ openSegment ℝ a b) (inj : InjOn f (disk a b c)) : CutImages f a b c p := by
  obtain ⟨aD,bD,cD⟩ := disk_vertices a b c
  have conv : Convex ℝ (disk a b c) := convex_convexHull ..
  have pD := (disk_sides a b c).1 (openSegment_subset_segment ℝ a b hp)
  have left := disk_le conv aD pD cD
  have right := disk_le conv pD bD cD
  obtain ⟨L,neg,pos,zp,zc,negL,posR⟩ := hi.split_separator hp
  have excluded {u : R3} {S : Set R3} (uD : u ∈ disk a b c) (sub : S ⊆ disk a b c) (miss : u ∉ S) : f u ∉ f '' S := by
    rintro ⟨x,hx,eq⟩
    exact miss (inj (sub hx) uD eq ▸ hx)
  have one {S T : Set R3} {o : R3} (sD : S ⊆ disk a b c) (tD : T ⊆ disk a b c)
      (meet : ∀ x ∈ S, x ∈ T → x = o) : ∀ z ∈ f '' S, z ∈ f '' T → z = f o := by
    rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,eq⟩
    exact congrArg f (meet u hu (inj (tD hv) (sD hu) eq ▸ hv))
  refine ⟨image_mono left,image_mono right,excluded bD left (fun h => pos.not_ge (negL _ h)),
    excluded aD right (fun h => neg.not_ge (posR _ h)),excluded cD (conv.segment_subset aD pD) ?_,
    one (conv.segment_subset pD bD) left (fun x h k => endpoint_of_nonpos zp pos h (negL x k)),
    one (conv.segment_subset aD pD) right ?_,one (conv.segment_subset aD cD) right ?_⟩
  · intro h
    obtain ⟨A,aa,pp,cc⟩ := hi.split_left hp 0 0 1
    have h0 := ((convex_singleton (𝕜 := ℝ) (0:ℝ)).affine_preimage A).segment_subset
      (show a ∈ A ⁻¹' {0} from aa) (show p ∈ A ⁻¹' {0} from pp) h
    exact one_ne_zero (cc.symm.trans h0)
  · intro x hx h
    exact endpoint_of_nonneg zp neg (by simpa only [side,segment_symm ℝ a p] using hx) (posR x h)
  · intro x hx h
    exact endpoint_of_nonneg zc neg (by simpa only [side,segment_symm ℝ a c] using hx) (posR x h)

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.DiskSweep
