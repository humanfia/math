-- From this LOT tree, o157/x0400 at aaf2016, Submission/Obl/Piccirillo__extendProperDiskAcrossCutBall/BoundaryMarking.lean.
-- Adapted from o150, session x0355, commit 4210663, Submission/Obl/Piccirillo__straightenTriangleRelativeToRim/BoundaryMarking.lean.
import Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.MidsectionMap
import Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.ConvexBoundary
import Submission.Obl.Piccirillo__productTubeOfEdgeCircle.OpenChart

open Set Filter Topology Function LeanEval.KnotTheory
open Submission.Obl.Piccirillo__collarTriangulatedRegion (Coordinates Plane)
open Submission.Lib.PolyhedralPairs

namespace Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall

/-- Intrinsic homeomorphisms of regions in three-space respect their ambient interiors. -/
theorem interior_iff_interior_image {S T : Set R3} (e : S ≃ₜ T) (x : S) :
    x.val ∈ interior S ↔ (e x).val ∈ interior T := by
  classical
  have step {A B : Set R3} (k : A ≃ₜ B) (v : A) (hv : v.val ∈ interior A) :
      (k v).val ∈ interior B := by
    let f (y : R3) := if hy : y ∈ A then (k ⟨y,hy⟩).val else 0
    have agree (y : interior A) : f y.val = (k ⟨y.val,interior_subset y.2⟩).val :=
      dite_eq_left (interior_subset y.2)
    have hc : ContinuousOn f (interior A) := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      exact (continuous_subtype_val.comp (k.continuous.comp (continuous_inclusion interior_subset))).congr
        (fun y => (agree y).symm)
    have hi : InjOn f (interior A) := by
      intro y hy z hz he
      rw [agree ⟨y,hy⟩,agree ⟨z,hz⟩] at he
      exact congrArg ((↑) : A → R3) (k.injective (Subtype.ext he))
    have sub : f '' interior A ⊆ B := by
      rintro _ ⟨y,hy,rfl⟩
      rw [agree ⟨y,hy⟩]
      exact Subtype.property _
    have inside := interior_maximal sub (Piccirillo__productTubeOfEdgeCircle.TubeModel.open_image
      isOpen_interior hc hi) (mem_image_of_mem f hv)
    rwa [agree ⟨v.val,hv⟩] at inside
  exact ⟨step e x,fun hv => e.symm_apply_apply x ▸ step e.symm (e x) hv⟩

private theorem restrict_frontier {S : Set R3} (hs : IsClosed S) (v : S ≃ₜ S) :
    ∃ d : frontier S ≃ₜ frontier S, ∀ x : frontier S, (d x).val = (v ⟨x.val,hs.frontier_subset x.2⟩).val := by
  let i (x : frontier S) : S := ⟨x.val,hs.frontier_subset x.2⟩
  let f (k : S ≃ₜ S) (x : frontier S) : frontier S := ⟨(k (i x)).val,
    subset_closure (k (i x)).2,fun h => x.2.2 ((interior_iff_interior_image k (i x)).mpr h)⟩
  have cont (k : S ≃ₜ S) : Continuous (f k) :=
    (continuous_subtype_val.comp (k.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _
  have inv (k : S ≃ₜ S) : LeftInverse (f k.symm) (f k) :=
    fun x => Subtype.ext (congrArg ((↑) : S → R3) (k.symm_apply_apply (i x)))
  exact ⟨⟨⟨f v,f v.symm,inv v,inv v.symm⟩,cont v,cont v.symm⟩,fun _ => rfl⟩

/-- An open affine height coordinate cuts out the midsection through an interior point. -/
theorem midsection_is_plane (t : Fin 4 → R3) (ht : AffineIndependent ℝ t) :
    ∃ (c : R3) (L : R3 →ᵃ[ℝ] ℝ), IsOpenMap L ∧ c ∈ interior (solid t) ∧ L c = 0 ∧
      ∀ x ∈ solid t, x ∈ midsectionDisk t ↔ L x = 0 := by
  obtain ⟨a,ha⟩ := section_frame t ht
  let H := a.toContinuousAffineEquiv.toHomeomorph
  have sol : H '' sectionSolid = solid t := by
    change a.toAffineMap '' convexHull ℝ (range sectionVertices) = convexHull ℝ (range t)
    rw [a.toAffineMap.image_convexHull,← range_comp]
    congr 2
    exact funext ha
  have disk : (fun w : Plane => H (w,0)) '' unitTriangle = midsectionDisk t := by
    rw [← image_image,horizontal_section]
    change a.toAffineMap '' convexHull ℝ _ = _
    rw [a.toAffineMap.image_convexHull]
    simp [midsectionDisk,ha]
  let p : Coordinates := ((1/4,1/4),0)
  let L := (AffineMap.snd : Coordinates →ᵃ[ℝ] ℝ).comp a.symm.toAffineMap
  have ev (w : Coordinates) : L (a w) = w.2 := by
    change (a.symm (a w)).2 = w.2
    rw [a.symm_apply_apply]
  refine ⟨H p,L,isOpenMap_snd.comp a.symm.toContinuousAffineEquiv.toHomeomorph.isOpenMap,?_,ev p,?_⟩
  · rw [← sol,← H.image_interior]
    exact mem_image_of_mem _ (horizontal_interior (w := p.1) (by norm_num [p,depth]))
  · intro x hx
    obtain ⟨⟨w,z⟩,hw,rfl⟩ := sol.symm ▸ hx
    rw [← disk,show L (H (w,z)) = z from ev (w,z)]
    constructor
    · rintro ⟨v,_,eq⟩
      exact (congrArg Prod.snd (H.injective eq)).symm
    · rintro rfl
      exact mem_image_of_mem _ (section_bounds hw).1

/-- A boundary action preserving the section rim can be realized on the whole
tetrahedron while carrying the entire midsection to itself. -/
theorem extend_outer_marking (t : Fin 4 → R3) (ht : AffineIndependent ℝ t)
    (v : solid t ≃ₜ solid t)
    (rim : ∀ x : solid t, x.val ∈ frontier (solid t) →
      ((v x).val ∈ midsectionDisk t ↔ x.val ∈ midsectionDisk t)) :
    ∃ e : solid t ≃ₜ solid t, (∀ x : solid t, x.val ∈ frontier (solid t) → e x = v x) ∧
      ∀ x : solid t, (e x).val ∈ midsectionDisk t ↔ x.val ∈ midsectionDisk t := by
  obtain ⟨c,L,_,hc,hz,cut⟩ := midsection_is_plane t ht
  have compact : IsCompact (solid t) := (finite_range _).isCompact_convexHull ℝ
  have hne : (frontier (solid t)).Nonempty := nonempty_frontier_iff.mpr
    ⟨⟨_,interior_subset hc⟩,compact.ne_univ⟩
  obtain ⟨d,hd⟩ := restrict_frontier compact.isClosed v
  obtain ⟨e,cone,cover⟩ := extend_convex_boundary compact (convex_convexHull ℝ _) hc hne d
  have radial (s : ℝ) (w : R3) : L (c + s • (w-c)) = s * L w := by
    have h := L.apply_lineMap c w s
    simpa only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm, hz,sub_zero,
      smul_eq_mul,zero_add] using h
  refine ⟨e,?_,?_⟩
  · intro x hx
    let w : frontier (solid t) := ⟨x.val,hx⟩
    have eq := cone w 1
    have arg : c + (1:ℝ) • (w.val-c) = x.val := by simp [w]
    have ex : (⟨c + (1:unitInterval).val • (w.val-c),arg.symm ▸ x.2⟩ : solid t) = x := Subtype.ext arg
    rw [ex] at eq
    apply Subtype.ext
    simpa [hd,w] using eq
  · intro x
    obtain ⟨w,r,rep⟩ := cover x
    have ex : (⟨c + r.val • (w.val-c),rep ▸ x.2⟩ : solid t) = x := Subtype.ext rep.symm
    have eq := cone w r
    rw [ex] at eq
    have rw₀ : L (d w).val = 0 ↔ L w.val = 0 := by
      let y : solid t := ⟨w.val,compact.isClosed.frontier_subset w.2⟩
      rw [hd,← cut _ (v y).2,← cut _ y.2]
      exact rim y w.2
    rw [cut _ (e x).2,cut _ x.2,eq,rep,radial,radial,mul_eq_zero,mul_eq_zero,rw₀]

/-- A homeomorphism of the unmarked ball-and-disk pair is enough to realize both
the whole prescribed boundary map and the whole prescribed disk parametrization. -/
theorem mark_disk_pair (t : Fin 4 → R3) (h : R3 ≃ₜ R3) (ht : AffineIndependent ℝ t)
    {P : Set R3} (f : midsectionDisk t ≃ₜ P) (sub : midsectionDisk t ⊆ solid t)
    (bd : ∀ x : midsectionDisk t, x.val ∈ frontier (solid t) → (f x).val = h x.val)
    (proper : ∀ x : midsectionDisk t, x.val ∉ frontier (solid t) → (f x).val ∈ h '' interior (solid t))
    (u : solid t ≃ₜ h '' solid t)
    (image : (fun x : solid t => (u x).val) '' {x | x.val ∈ midsectionDisk t} = P) :
    ∃ v : solid t ≃ₜ h '' solid t, (∀ x : solid t, x.val ∈ frontier (solid t) → (v x).val = h x.val) ∧
      ∀ (x : solid t) (hx : x.val ∈ midsectionDisk t), (v x).val = (f ⟨x.val,hx⟩).val := by
  have carry (x : solid t) : (u x).val ∈ P ↔ x.val ∈ midsectionDisk t := by
    rw [← image]
    constructor
    · rintro ⟨y,hy,he⟩
      exact u.injective (Subtype.ext he) ▸ hy
    · exact fun hx => mem_image_of_mem _ hx
  have boundary (x : solid t) (hx : x.val ∈ frontier (solid t)) :
      h x.val ∈ P ↔ x.val ∈ midsectionDisk t := by
    constructor
    · intro hp
      obtain ⟨y,hy⟩ := f.surjective (⟨h x.val,hp⟩ : P)
      have eq : (f y).val = h x.val := congrArg Subtype.val hy
      have hfront : y.val ∈ frontier (solid t) := by
        by_contra hn
        have inside := proper y hn
        rw [eq] at inside
        exact hx.2 (h.injective.mem_set_image.mp inside)
      exact h.injective ((bd y hfront).symm.trans eq) ▸ y.2
    · intro hd
      exact bd ⟨x.val,hd⟩ hx ▸ (f ⟨x.val,hd⟩).2
  let v := (h.image (solid t)).trans u.symm
  have uv (x : solid t) : u (v x) = h.image (solid t) x := u.apply_symm_apply _
  have uv' (x : solid t) : (u (v x)).val = h x.val := congrArg Subtype.val (uv x)
  have rim (x : solid t) (hx : x.val ∈ frontier (solid t)) :
      (v x).val ∈ midsectionDisk t ↔ x.val ∈ midsectionDisk t := by
    rw [← carry,uv']
    exact boundary x hx
  obtain ⟨e,efix,ed⟩ := extend_outer_marking t ht v rim
  let k := e.trans u
  have outer (x : solid t) (hx : x.val ∈ frontier (solid t)) : (k x).val = h x.val := by
    change (u (e x)).val = _
    rw [efix x hx,uv']
  have im : (fun x : solid t => (k x).val) '' {x | x.val ∈ midsectionDisk t} = P := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact (carry (e x)).mpr ((ed x).mpr hx)
    · intro y hy
      obtain ⟨z,hz,rfl⟩ := image.symm ▸ hy
      exact ⟨e.symm z,(ed _).mp (e.apply_symm_apply _ ▸ hz),congrArg (fun a : solid t => (u a).val)
        (e.apply_symm_apply z)⟩
  obtain ⟨g,gfix,mark⟩ := mark_installed_disk t ht sub k f im (fun w hw =>
    (outer ⟨w.val,sub w.2⟩ hw).trans (bd w hw).symm)
  exact ⟨g,fun x hx => (congrArg Subtype.val (gfix x hx)).trans (outer x hx),mark⟩

end Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall
