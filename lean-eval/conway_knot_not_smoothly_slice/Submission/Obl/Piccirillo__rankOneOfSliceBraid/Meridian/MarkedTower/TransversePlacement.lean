-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/TransversePlacement.lean.
-- Adapted from o150/x0392 at 715ed45, TransversePlacement.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.GenericLiftedDisk
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PhysicalFaces
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.RimMesh

open Set Function Geometry LeanEval.KnotTheory

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints

set_option maxHeartbeats 800000 in
/-- Refine and perturb an embedded mesh upstairs, relative to a neighborhood of a clean
compact boundary. Every group of at most four vertices participating in one projected
face collision is affinely independent. Consequently no vertex meets a disjoint triangle
and no two disjoint edges meet. -/
theorem transverse_placement {E Y : Type*} [TopologicalSpace E] [T2Space E]
    [TopologicalSpace Y] [T2Space Y] (π : E → Y) (pLoc : IsLocalHomeomorph π)
    (r : Y → R3) (rLoc : IsLocalHomeomorph r) (K : SimplicialComplex ℝ R3) (fin : K.faces.Finite)
    (f : R3 → E) (cf : ContinuousOn f K.space) (inj : InjOn f K.space)
    (aff : ∀ s ∈ K.faces, ∃ A : R3 →ᵃ[ℝ] R3, EqOn (r ∘ π ∘ f) A (convexHull ℝ (s : Set R3)))
    {R : Set R3} (cr : IsCompact R) (clean : ∀ x ∈ R, ∀ y ∈ K.space, π (f x) = π (f y) → x = y)
    (W : Set (K.space × E)) (ow : IsOpen W) (inside : ∀ x : K.space, (x,f x) ∈ W) :
    ∃ (J : SimplicialComplex ℝ R3) (g : R3 → E) (U : Set R3), J.faces.Finite ∧ J.space = K.space ∧
      ContinuousOn g K.space ∧ InjOn g K.space ∧ (∀ x : K.space, (x,g x) ∈ W) ∧
      IsOpen U ∧ R ⊆ U ∧ EqOn g f (K.space ∩ U) ∧
      (∀ s ∈ J.faces, ∃ A : R3 →ᵃ[ℝ] R3, EqOn (r ∘ π ∘ g) A (convexHull ℝ (s : Set R3))) ∧
      ∀ s ∈ J.faces, ∀ t ∈ J.faces, collides (π ∘ g) s t →
        Disjoint s t ∧ 5 ≤ s.card + t.card ∧ Disjoint (convexHull ℝ (s : Set R3)) U ∧
          ∀ u : Finset R3, u ⊆ s ∪ t → u.card ≤ 4 → AffineIndependent ℝ (fun i : u => r (π (g i))) := by
  classical
  let pf := π ∘ f
  have cf' : Continuous (K.space.domRestrict f) := continuousOn_iff_continuous_domRestrict.mp cf
  have loc : IsLocallyInjective (K.space.domRestrict pf) :=
    pLoc.isLocallyInjective.comp_right cf' (fun a b eq => Subtype.ext (inj a.2 b.2 eq))
  obtain ⟨J,B,U,fj,space,refine,ou,ru,fully,away⟩ := protected_rim_mesh K fin pf
    (pLoc.continuous.comp_continuousOn cf) loc cr clean
  have affine (s) (hs : s ∈ J.faces) :
      ∃ A : R3 →ᵃ[ℝ] R3, EqOn (r ∘ π ∘ f) A (convexHull ℝ (s : Set R3)) := by
    obtain ⟨v,hv,sub⟩ := refine s hs
    obtain ⟨A,ha⟩ := aff v hv
    exact ⟨A,ha.mono sub⟩
  let cast (x : J.space) : K.space := ⟨x,space ▸ x.2⟩
  let W' := (fun p : J.space × E => (cast p.1,p.2)) ⁻¹' W
  have cc : Continuous cast := continuous_subtype_val.subtype_mk _
  have ow' : IsOpen W' := ow.preimage ((cc.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨g,p,cg,ig,within,faces,stable,gen⟩ := generic_marked_projection π pLoc r rLoc J fj f
    (space.symm ▸ cf) (space.symm ▸ inj) affine B W' ow' (fun x => inside (cast x))
  have fv {s : Finset R3} (hs : s ∈ J.faces) {i : R3} (hi : i ∈ s) : r (π (g i)) = p i := by
    obtain ⟨A,ha,hp⟩ := (faces s hs).1
    exact (ha (subset_convexHull ℝ _ hi)).trans (hp hi)
  have cg' := continuousOn_iff_continuous_domRestrict.mp cg
  have localg : IsLocallyInjective (J.space.domRestrict (r ∘ π ∘ g)) :=
    (rLoc.comp pLoc).isLocallyInjective.comp_right cg' (fun a b eq => Subtype.ext (ig a.2 b.2 eq))
  refine ⟨J,g,U,fj,space,space ▸ cg,space ▸ ig,fun x => within ⟨x,space.symm ▸ x.2⟩,ou,ru,?_,?_,?_⟩
  · rintro x ⟨hx,hu⟩
    obtain ⟨s,hs,hx⟩ := J.mem_space_iff.mp (space.symm ▸ hx)
    exact (faces s hs).2 (fully s hs ⟨x,hu,hx⟩) hx
  · intro s hs
    obtain ⟨A,ha,_⟩ := (faces s hs).1
    exact ⟨A,ha⟩
  · intro s hs t ht hit
    obtain ⟨x,hx,y,hy,ne,eq⟩ := hit
    have orig := stable s hs t ht ⟨x,hx,y,hy,ne,eq⟩
    obtain ⟨z,hz,w,hw,zw,old⟩ := orig
    have bs := away s hs z hz w (space ▸ J.convexHull_subset_space ht hw) zw old
    have bt := away t ht w hw z (space ▸ J.convexHull_subset_space hs hz) zw.symm old.symm
    obtain ⟨A,ah,av⟩ := (faces s hs).1
    obtain ⟨C,ch,cv⟩ := (faces t ht).1
    have im : r (π (g x)) = r (π (g y)) := congrArg r eq
    have st : Disjoint s t := by
      apply Finset.disjoint_left.mpr
      intro i si ti
      exact ne (injective_on_incident (J.convexHull_subset_space hs) (J.convexHull_subset_space ht)
        (convex_convexHull ..) (convex_convexHull ..) localg A C ah ch
        ⟨subset_convexHull ℝ _ si,subset_convexHull ℝ _ ti⟩ hx hy im)
    have general {u : Finset R3} (sub : u ⊆ s ∪ t) (small : u.card ≤ 4) :
        AffineIndependent ℝ (fun i : u => r (π (g i))) := by
      apply independent_of_interpolation u (r ∘ π ∘ g)
      intro v
      have vertices : (u : Set R3) ⊆ J.vertices := by
        intro j hj
        rcases Finset.mem_union.mp (sub hj) with h | h
        · exact J.vertices_eq.symm ▸ mem_iUnion₂.mpr ⟨s,hs,h⟩
        · exact J.vertices_eq.symm ▸ mem_iUnion₂.mpr ⟨t,ht,h⟩
      obtain ⟨L,hL⟩ := gen u vertices small v ⟨AffineMap.const ℝ R3 0,by
        intro j hj hB
        exact False.elim ((Finset.mem_union.mp (sub hj)).elim (fun si => Set.disjoint_left.mp bs si hB)
          (fun ti => Set.disjoint_left.mp bt ti hB))⟩
      refine ⟨L,fun j hj => ?_⟩
      exact ((congrArg L ((Finset.mem_union.mp (sub hj)).elim (fv hs) (fv ht)))).trans (hL j hj)
    refine ⟨st,?_,?_,fun _ sub small => general sub small⟩
    · by_contra! few
      have dim : (s ∪ t).card ≤ 4 := by rw [Finset.card_union_of_disjoint st]; omega
      have dis := disjoint_small_images (s := s) (t := t) (r ∘ π ∘ g)
        (general (u := s ∪ t) (Finset.Subset.refl _) dim) st
      have image (v : Finset R3) (L : R3 →ᵃ[ℝ] R3) (hf : EqOn (r ∘ π ∘ g) L (convexHull ℝ (v : Set R3))) :
          (r ∘ π ∘ g) '' convexHull ℝ (v : Set R3) = convexHull ℝ ((r ∘ π ∘ g) '' (v : Set R3)) := by
        rw [hf.image_eq,L.image_convexHull,(hf.mono (subset_convexHull ℝ _)).image_eq]
      exact Set.disjoint_left.mp dis (image s A ah ▸ mem_image_of_mem (r ∘ π ∘ g) hx)
        (image t C ch ▸ ⟨y,hy,im.symm⟩)
    · apply Set.disjoint_left.mpr
      intro a ha hU
      obtain ⟨i,hi⟩ := J.nonempty_of_mem_faces hs
      exact Set.disjoint_left.mp bs hi (fully s hs ⟨a,hU,ha⟩ hi)

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints
