-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/SegmentMovie.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.EnclosingTetrahedron
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.HeightMotion
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.MovingSegment

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slab

open Set LeanEval.KnotTheory Submission.Lib.PolyhedralPairs Submission.Lib.PolyhedralRegions
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open scoped unitInterval

/-- Distinct segments of a moving graph meet only at endpoints, with the same
endpoints identified at every stage. -/
def EndpointsMatch {ι : Type*} (e : ι → MovingSegment) : Prop :=
  ∀ (t : unitInterval) (i j : ι) (a b : unitInterval),
    (e i).point t a = (e j).point t b →
    (i = j ∧ a = b) ∨ ((a = 0 ∨ a = 1) ∧ (b = 0 ∨ b = 1) ∧
      ∀ z : unitInterval, (e i).point z a = (e j).point z b)

private theorem fraction_at_endpoint (e : MovingSegment) (r s t : unitInterval) (u : ℝ)
    (h : e.fraction r t u = 0 ∨ e.fraction r t u = 1) :
    e.fraction s t u = e.fraction r t u := by
  rcases h with h | h
  · have hu := (e.fraction_strict r t).injective (h.trans (e.fraction_zero r t).symm)
    rw [hu,e.fraction_zero,e.fraction_zero]
  · have hu := (e.fraction_strict r t).injective (h.trans (e.fraction_one r t).symm)
    rw [hu,e.fraction_one,e.fraction_one]

private theorem move_fibers {ι : Type*} (e : ι → MovingSegment) (hm : EndpointsMatch e)
    (r s : unitInterval) (i j : ι) (u v t : unitInterval)
    (h : (e i).move r (u.val,t.val) = (e j).move r (v.val,t.val)) :
    (e i).move s (u.val,t.val) = (e j).move s (v.val,t.val) := by
  let a : unitInterval := ⟨_,(e i).fraction_interval r t u.2⟩
  let b : unitInterval := ⟨_,(e j).fraction_interval r t v.2⟩
  rw [(e i).move_fraction r t,(e j).move_fraction r t] at h
  have he : (e i).point (r*t).val a = (e j).point (r*t).val b :=
    congrArg Prod.fst (Pyramid.pack.injective h)
  rcases hm (r*t) i j a b he with ⟨rfl,hab⟩ | ⟨ha,hb,hh⟩
  · have huv : u.val = v.val := ((e i).fraction_strict r t).injective (congrArg Subtype.val hab)
    rw [huv]
  · have hepa : (e i).fraction r t u = 0 ∨ (e i).fraction r t u = 1 :=
      ha.imp (congrArg Subtype.val) (congrArg Subtype.val)
    have hepb : (e j).fraction r t v = 0 ∨ (e j).fraction r t v = 1 :=
      hb.imp (congrArg Subtype.val) (congrArg Subtype.val)
    rw [(e i).move_fraction s t,(e j).move_fraction s t,
      fraction_at_endpoint _ _ s _ _ hepa,fraction_at_endpoint _ _ s _ _ hepb]
    exact congrArg (fun y => Pyramid.pack (y,t.val)) (hh (s*t))

private theorem affine_left_inverse (A : Parameters →ᵃ[ℝ] R3) (hi : Function.Injective A) :
    ∃ L : R3 →ᵃ[ℝ] Parameters, Function.LeftInverse L A := by
  let J := A.linear.leftInverse
  let L := J.toAffineMap.comp (AffineMap.id ℝ R3 - AffineMap.const ℝ R3 (A 0))
  refine ⟨L,fun p => ?_⟩
  have he : A.linear p = A p - A 0 := by simpa using A.linear_apply_vsub p 0
  change J (A p - A 0) = p
  rw [← he]
  exact LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr (A.linear_injective_iff.mpr hi)) p

/-- Straighten the entire family of trapezoids swept out by a finite graph.
A single ambient piecewise affine homeomorphism preserves all heights and
carries the vertical starting graph to the prescribed sides. -/
theorem realize_segment_movie {ι : Type*} [Finite ι] (e : ι → MovingSegment) (hm : EndpointsMatch e) :
    ∃ G : R3 ≃ₜ R3, AffineCharts G ∧ (∀ x : R3, G x 2 = x 2) ∧
      ∀ i (u t : unitInterval), G ((e i).move 0 (u.val,t.val)) = (e i).move 1 (u.val,t.val) := by
  let V (p : ι × Bool) : Set (ι × Parameters) := Prod.mk p.1 '' convexHull ℝ (corners p.2 : Set Parameters)
  let E (r : unitInterval) (p : ι × Parameters) := (e p.1).move r p.2
  let band : Set ℝ := Icc 0 1
  let S := ⋃ p, V p
  have hs (p : ι × Parameters) : p ∈ S ↔ p.2.1 ∈ band ∧ p.2.2 ∈ band := by
    constructor
    · rintro h
      obtain ⟨⟨i,k⟩,w,hw,rfl⟩ := mem_iUnion.mp h
      have hp := (parameter_triangle k w).mp hw
      exact ⟨hp.1,hp.2.1⟩
    · rintro ⟨hu,ht⟩
      obtain ⟨v,hv⟩ := square_covered p.2 hu ht
      exact mem_iUnion.mpr ⟨(p.1,v),p.2,hv,rfl⟩
  let K := ⋃ i, (fun p : ℝ × Parameters => (e i).move p.1 p.2) '' (band ×ˢ (band ×ˢ band))
  have hK : IsCompact K := isCompact_iUnion (fun i => (isCompact_Icc.prod
    (isCompact_Icc.prod isCompact_Icc)).image (e i).continuous_move)
  obtain ⟨b,hb⟩ := compact_inside_tetrahedron hK
  let l : R3 →ᵃ[ℝ] ℝ := (EuclideanSpace.proj (2 : Fin 3)).toLinearMap.toAffineMap
  have ec (p : ι × Parameters) (_ : p ∈ S) : Continuous (fun r : unitInterval => E r p) := by
    let m (w : ℝ × Parameters) := (e p.1).move w.1 w.2
    let g (r : unitInterval) : ℝ × Parameters := (r.val,p.2)
    have cm : Continuous m := (e p.1).continuous_move
    have cg : Continuous g := continuous_subtype_val.prodMk continuous_const
    change Continuous (m ∘ g)
    exact cm.comp cg
  have ein (r : unitInterval) : E r '' S ⊆ interior (solid b) := by
    rintro _ ⟨x,hx,rfl⟩
    apply hb
    apply mem_iUnion.mpr
    refine ⟨x.1,?_⟩
    exact ⟨(r.val,x.2),⟨r.2,(hs x).mp hx⟩,rfl⟩
  have eqf (r s : unitInterval) : ∀ x ∈ S, ∀ y ∈ S, E r x = E r y → E s x = E s y := by
    rintro ⟨i,u,t⟩ h₁ ⟨j,v,w⟩ h₂ he
    have htw : t = w := congrArg (fun z : R3 => z 2) he
    subst w
    obtain ⟨hu,ht⟩ := (hs _).mp h₁
    obtain ⟨hv,_⟩ := (hs _).mp h₂
    exact move_fibers e hm r s i j ⟨u,hu⟩ ⟨v,hv⟩ ⟨t,ht⟩ he
  have ecut (r : unitInterval) (p : ι × Bool) : HasCutPlanes (E r '' V p) := by
    obtain ⟨i,k⟩ := p
    obtain ⟨A,_,hA⟩ := (e i).affine_patch r k
    have he : E r '' V (i,k) = (e i).move r '' convexHull ℝ (corners k : Set Parameters) :=
      image_image ..
    rw [he,hA.image_eq,A.image_convexHull,← Finset.coe_image]
    exact cuts_convexHull _
  have erel (r s : unitInterval) (p : ι × Bool) :
      ∃ L : R3 →ᵃ[ℝ] R3, ∀ x ∈ V p, E s x = L (E r x) := by
    obtain ⟨i,k⟩ := p
    obtain ⟨A,hA,h₁⟩ := (e i).affine_patch r k
    obtain ⟨B,_,h₂⟩ := (e i).affine_patch s k
    obtain ⟨L,hL⟩ := affine_left_inverse A hA
    refine ⟨B.comp L,?_⟩
    rintro _ ⟨w,hw,rfl⟩
    change (e i).move s w = B (L ((e i).move r w))
    rw [h₁ hw,hL w,h₂ hw]
  have h := extend_level_motion b l V E ec ein eqf (fun _ _ _ _ => rfl) ecut erel 0 1
  obtain ⟨G,_,hG,hl,hF⟩ := h
  exact ⟨G,hF,hl,fun i u t => hG (i,(u.val,t.val)) ((hs _).mpr ⟨u.2,t.2⟩)⟩

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slab
