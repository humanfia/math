-- From this LOT tree, o157/x0400 at aaf2016, Submission/Obl/Piccirillo__extendProperDiskAcrossCutBall/MeshImage.lean.
-- Adapted from o150, session x0355, commit 4210663, Submission/Obl/Piccirillo__straightenTriangleRelativeToRim/MeshImage.lean.
import Submission.Lib.PolyhedralRegions

open Set Function Geometry LeanEval.KnotTheory

namespace Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall

/-- Transport the faces of an embedded piecewise affine patch. The map only
needs to be injective on the patch itself. -/
theorem embedded_mesh_image (K : SimplicialComplex ℝ R3) (f : R3 → R3)
    (inj : InjOn f K.space)
    (aff : ∀ s ∈ K.faces, ∃ L : R3 →ᵃ[ℝ] R3, EqOn f L (convexHull ℝ (s : Set R3))) :
    ∃ J : SimplicialComplex ℝ R3, J.space = f '' K.space ∧
      ∀ s ∈ K.faces, s.image f ∈ J.faces := by
  classical
  have hull {s : Finset R3} (hs : s ∈ K.faces) {v : Set R3} (hv : v ⊆ s) :
      f '' convexHull ℝ v = convexHull ℝ (f '' v) := by
    obtain ⟨L,hL⟩ := aff s hs
    have eq := hL.mono (convexHull_mono hv)
    rw [eq.image_eq,L.image_convexHull,(eq.mono (subset_convexHull ℝ _)).image_eq]
  have hind {s : Finset R3} (hs : s ∈ K.faces) : AffineIndependent ℝ ((↑) : s.image f → R3) := by
    let e (x : s) : s.image f := ⟨f x,Finset.mem_image_of_mem f x.2⟩
    have within : (s : Set R3) ⊆ K.space := (subset_convexHull ℝ _).trans (K.convexHull_subset_space hs)
    have ei : Injective e := fun x y he => Subtype.ext (inj (within x.2) (within y.2) (congrArg Subtype.val he))
    have es : Surjective e := by
      rintro ⟨_,hy⟩
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      exact ⟨⟨x,hx⟩,rfl⟩
    apply (affineIndependent_equiv (Equiv.ofBijective e ⟨ei,es⟩)).mp
    change AffineIndependent ℝ (f ∘ ((↑) : s → R3))
    by_contra h
    obtain ⟨U,z,hu,hv⟩ := Convex.radon_partition h
    have him (W : Set s) : convexHull ℝ ((f ∘ ((↑) : s → R3)) '' W) =
        f '' convexHull ℝ (((↑) : s → R3) '' W) := by
      rw [image_comp]
      exact (hull hs (by rintro _ ⟨x,_,rfl⟩; exact x.2)).symm
    rw [him] at hu hv
    obtain ⟨x,hx,rfl⟩ := hu
    obtain ⟨y,hy,hxy⟩ := hv
    have mem {W : Set s} : convexHull ℝ (((↑) : s → R3) '' W) ⊆ K.space :=
      (convexHull_mono (by rintro _ ⟨v,_,rfl⟩; exact v.2)).trans (K.convexHull_subset_space hs)
    obtain rfl := inj (mem hy) (mem hx) hxy
    obtain ⟨i,hi,hn⟩ := (K.indep hs).exists_mem_inter_of_exists_mem_inter_affineSpan
      (convexHull_subset_affineSpan _ hx) (convexHull_subset_affineSpan _ hy)
    exact hn hi
  let C := K.toPreAbstractSimplicialComplex.map f
  have faces {t : Finset R3} : t ∈ C.faces ↔ ∃ s ∈ K.faces, s.image f = t := Iff.rfl
  have im {s : Finset R3} (hs : s ∈ K.faces) : f '' convexHull ℝ (s : Set R3) =
      convexHull ℝ (s.image f : Set R3) := by rw [Finset.coe_image,hull hs Subset.rfl]
  let J : SimplicialComplex ℝ R3 := { C with
    indep := fun ht => by obtain ⟨s,hs,rfl⟩ := faces.mp ht; exact hind hs
    inter_subset_convexHull := fun ht hu => by
      obtain ⟨s,hs,rfl⟩ := faces.mp ht
      obtain ⟨t,ht,rfl⟩ := faces.mp hu
      rintro p ⟨hps,hpt⟩
      obtain ⟨x,hx,rfl⟩ := (im hs).symm ▸ hps
      obtain ⟨y,hy,he⟩ := (im ht).symm ▸ hpt
      obtain rfl := inj (K.convexHull_subset_space ht hy) (K.convexHull_subset_space hs hx) he
      have hst := K.inter_subset_convexHull hs ht ⟨hx,hy⟩
      have entry := hull hs (inter_subset_left (s := (s : Set R3)) (t := (t : Set R3))) ▸ mem_image_of_mem f hst
      apply convexHull_mono _ entry
      rintro _ ⟨v,⟨hv,hw⟩,rfl⟩
      exact ⟨Finset.mem_image_of_mem f hv,Finset.mem_image_of_mem f hw⟩ }
  refine ⟨J,?_,fun s hs => faces.mpr ⟨s,hs,rfl⟩⟩
  apply Subset.antisymm
  · intro y hy
    obtain ⟨_,hface,hm⟩ := SimplicialComplex.mem_space_iff.mp hy
    obtain ⟨s,hs,rfl⟩ := faces.mp hface
    exact image_mono (K.convexHull_subset_space hs) ((im hs).symm ▸ hm)
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨s,hs,hx⟩ := SimplicialComplex.mem_space_iff.mp hx
    exact SimplicialComplex.mem_space_iff.mpr ⟨s.image f,faces.mpr ⟨s,hs,rfl⟩,im hs ▸ mem_image_of_mem f hx⟩

end Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall
