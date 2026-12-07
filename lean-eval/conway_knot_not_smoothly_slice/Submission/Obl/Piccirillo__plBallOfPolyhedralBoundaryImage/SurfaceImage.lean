-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/SurfaceImage.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.CutGraph
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.MeshRealization

/-! Transport of an embedded triangulated surface, with no ambient extension assumption. -/

open Set Geometry LeanEval.KnotTheory Function

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing

private theorem image_subhull {f : R3 → R3} {A : R3 →ᵃ[ℝ] R3} {s t : Set R3}
    (hf : EqOn f A (convexHull ℝ s)) (ht : t ⊆ s) :
    f '' convexHull ℝ t = convexHull ℝ (f '' t) := by
  have he := hf.mono (convexHull_mono ht)
  rw [he.image_eq,A.image_convexHull,(he.mono (subset_convexHull ℝ t)).image_eq]

/-- Transport the actual faces. Injectivity on the mesh suffices even if the
function off its carrier has self-intersections. -/
theorem embedded_image_mesh (K : Mesh) {f : R3 → R3} (hi : InjOn f K.space)
    (hf : ∀ s ∈ K.faces, ∃ A : R3 →ᵃ[ℝ] R3, EqOn f A (convexHull ℝ (s : Set R3))) :
    ∃ J : Mesh, J.faces = (fun s : Finset R3 => s.image f) '' K.faces ∧ J.space = f '' K.space := by
  classical
  let M := K.toPreAbstractSimplicialComplex.map f
  have hM {t : Finset R3} : t ∈ M.faces ↔ ∃ s ∈ K.faces, s.image f = t := Iff.rfl
  have hh {s : Finset R3} (hs : s ∈ K.faces) :
      f '' convexHull ℝ (s : Set R3) = convexHull ℝ (s.image f : Set R3) := by
    obtain ⟨A,hA⟩ := hf s hs
    rw [Finset.coe_image,image_subhull hA Subset.rfl]
  have hv {s : Finset R3} (hs : s ∈ K.faces) : (s : Set R3) ⊆ K.space :=
    (subset_convexHull ℝ _).trans (K.convexHull_subset_space hs)
  have hind {s : Finset R3} (hs : s ∈ K.faces) : AffineIndependent ℝ ((↑) : s.image f → R3) := by
    obtain ⟨A,hA⟩ := hf s hs
    let v (x : s) : s.image f := ⟨f x,Finset.mem_image_of_mem _ x.2⟩
    have vbij : Bijective v := by
      refine ⟨fun x y he => Subtype.ext (hi (hv hs x.2) (hv hs y.2) (congrArg Subtype.val he)),?_⟩
      intro z
      obtain ⟨x,hx,he⟩ := Finset.mem_image.mp z.2
      exact ⟨⟨x,hx⟩,Subtype.ext he⟩
    apply (affineIndependent_equiv (Equiv.ofBijective v vbij)).mp
    change AffineIndependent ℝ (f ∘ ((↑) : s → R3))
    by_contra hn
    obtain ⟨I,z,hz,hz'⟩ := Convex.radon_partition hn
    have img (U : Set s) : convexHull ℝ ((f ∘ ((↑) : s → R3)) '' U) =
        f '' convexHull ℝ (((↑) : s → R3) '' U) := by
      rw [image_comp,image_subhull hA (by rintro _ ⟨i,_,rfl⟩; exact i.2)]
    rw [img] at hz hz'
    obtain ⟨x,hx,rfl⟩ := hz
    obtain ⟨y,hy,he⟩ := hz'
    have hspace {U : Set s} {p : R3} (hp : p ∈ convexHull ℝ (((↑) : s → R3) '' U)) : p ∈ K.space :=
      K.convexHull_subset_space hs (convexHull_mono (by rintro _ ⟨i,_,rfl⟩; exact i.2) hp)
    obtain rfl := hi (hspace hy) (hspace hx) he
    obtain ⟨i,hi,hi'⟩ := (K.indep hs).exists_mem_inter_of_exists_mem_inter_affineSpan
      (convexHull_subset_affineSpan _ hx) (convexHull_subset_affineSpan _ hy)
    exact hi' hi
  let J : Mesh := { M with
    indep := fun hm => by obtain ⟨s,hs,rfl⟩ := hM.mp hm; exact hind hs
    inter_subset_convexHull := fun hm hn => by
      obtain ⟨s,hs,rfl⟩ := hM.mp hm
      obtain ⟨t,ht,rfl⟩ := hM.mp hn
      rintro z ⟨hxs,hxt⟩
      obtain ⟨x,hx,rfl⟩ := (hh hs).symm ▸ hxs
      obtain ⟨y,hy,he⟩ := (hh ht).symm ▸ hxt
      obtain rfl := hi (K.convexHull_subset_space ht hy) (K.convexHull_subset_space hs hx) he
      obtain ⟨L,hL⟩ := hf s hs
      have hm := mem_image_of_mem f (K.inter_subset_convexHull hs ht ⟨hx,hy⟩)
      rw [image_subhull hL inter_subset_left] at hm
      exact convexHull_mono (by
        rintro _ ⟨p,hp,rfl⟩
        simp only [Finset.coe_image]
        exact ⟨mem_image_of_mem f hp.1,mem_image_of_mem f hp.2⟩) hm }
  refine ⟨J,rfl,Subset.antisymm ?_ ?_⟩
  · intro y hy
    obtain ⟨t,ht,hy⟩ := SimplicialComplex.mem_space_iff.mp hy
    obtain ⟨s,hs,rfl⟩ := hM.mp ht
    exact image_mono (K.convexHull_subset_space hs) ((hh hs).symm ▸ hy)
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨s,hs,hx⟩ := SimplicialComplex.mem_space_iff.mp hx
    exact SimplicialComplex.mem_space_iff.mpr ⟨s.image f,hM.mpr ⟨s,hs,rfl⟩,hh hs ▸ mem_image_of_mem f hx⟩

/-- A surface marking transports triangle coverage and the second triangle at every
edge to its image. The new carrier need not already be known to bound a solid. -/
theorem embedded_image_surface (K : Mesh) (hK : SurfaceTriangles K) {f : R3 → R3}
    (hi : InjOn f K.space)
    (hf : ∀ s ∈ K.faces, ∃ A : R3 →ᵃ[ℝ] R3, EqOn f A (convexHull ℝ (s : Set R3))) :
    ∃ J : Mesh, J.faces = (fun s : Finset R3 => s.image f) '' K.faces ∧
      J.space = f '' K.space ∧ SurfaceTriangles J := by
  classical
  obtain ⟨J,hJ,hspace⟩ := embedded_image_mesh K hi hf
  have vertices {s : Finset R3} (hs : s ∈ K.faces) : (s : Set R3) ⊆ K.space :=
    (subset_convexHull ℝ _).trans (K.convexHull_subset_space hs)
  refine ⟨J,hJ,hspace,⟨?_,?_⟩⟩
  · rintro _ hz
    obtain ⟨x,hx,rfl⟩ := hspace ▸ hz
    obtain ⟨s,hs,hcard,hxs⟩ := hK.cover x hx
    obtain ⟨L,hL⟩ := hf s hs
    refine ⟨s.image f,hJ ▸ mem_image_of_mem _ hs,(Finset.card_image_of_injOn (hi.mono (vertices hs))).trans hcard,?_⟩
    rw [Finset.coe_image,← image_subhull hL Subset.rfl]
    exact mem_image_of_mem f hxs
  · intro p q r hpq hr
    obtain ⟨s,hs,he⟩ := hJ ▸ hr.2.2
    change s.image f = {p,q,r} at he
    have pull {z : R3} (hz : z ∈ ({p,q,r} : Finset R3)) :
        ∃ w ∈ s, f w = z := Finset.mem_image.mp (he.symm ▸ hz)
    obtain ⟨u,hu,rfl⟩ := pull (Finset.mem_insert_self ..)
    obtain ⟨v,hv,rfl⟩ := pull (by simp : q ∈ ({f u,q,r} : Finset R3))
    obtain ⟨w,hw,rfl⟩ := pull (by simp : r ∈ ({f u,f v,r} : Finset R3))
    have src : {u,v,w} ∈ K.faces := K.down_closed hs (by simpa [Finset.insert_subset_iff] using And.intro hu (And.intro hv hw)) (by simp)
    obtain ⟨d,hd,hdw⟩ := hK.second (fun h => hpq (congrArg f h))
      (show w ∈ thirds K u v from ⟨fun h => hr.1 (congrArg f h),fun h => hr.2.1 (congrArg f h),src⟩)
    have hdK := vertices hd.2.2 (by simp : d ∈ ({u,v,d} : Finset R3))
    refine ⟨f d,⟨fun h => hd.1 (hi hdK (vertices hs hu) h),
      fun h => hd.2.1 (hi hdK (vertices hs hv) h),?_⟩,fun h => hdw (hi hdK (vertices hs hw) h)⟩
    rw [hJ]
    exact ⟨{u,v,d},hd.2.2,by simp⟩

/-- Inverse formulas on the image are obtained from the vertex values of the
inverse marking, even for a lower dimensional carrier. -/
theorem inverse_on_image_faces {K J : Mesh} (hj : J.faces.Finite) {f g : R3 → R3}
    (hJ : J.faces = (fun s : Finset R3 => s.image f) '' K.faces)
    (hf : ∀ s ∈ K.faces, ∃ A : R3 →ᵃ[ℝ] R3, EqOn f A (convexHull ℝ (s : Set R3)))
    (hinv : ∀ x ∈ K.space, g (f x) = x) :
    ∀ t ∈ J.faces, ∃ L : R3 →ᵃ[ℝ] R3, EqOn g L (convexHull ℝ (t : Set R3)) := by
  classical
  obtain ⟨_,_,hi⟩ := interpolate_mesh J hj g
  intro t ht
  obtain ⟨L,_,hL⟩ := hi t ht
  obtain ⟨s,hs,rfl⟩ := hJ ▸ ht
  obtain ⟨A,hA⟩ := hf s hs
  have hvert : EqOn (L.comp A) (AffineMap.id ℝ R3) (s : Set R3) := by
    intro x hx
    have hh := subset_convexHull ℝ (s : Set R3) hx
    change L (A x) = x
    rw [← hA hh,hL (Finset.mem_image_of_mem f hx),hinv x (K.convexHull_subset_space hs hh)]
  refine ⟨L,?_⟩
  rw [Finset.coe_image,← image_subhull hA Subset.rfl]
  rintro _ ⟨x,hx,rfl⟩
  rw [hinv x (K.convexHull_subset_space hs hx),hA hx]
  exact (AffineMap.eqOn_affineSpan hvert (convexHull_subset_affineSpan _ hx)).symm

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
