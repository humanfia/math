-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/MeshRealization.lean.
-- From this LOT tree, o061/x0175, MeshRealization.lean at d928aaa.
import Submission.Lib.PolyhedralPairs

/-! Realization of a vertex correspondence between two finite geometric meshes. -/

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

open Set Geometry LeanEval.KnotTheory

private theorem extend_vertex_values (s : Finset R3) (hi : AffineIndependent ℝ ((↑) : s → R3))
    (v : R3 → R3) : ∃ L : R3 →ᵃ[ℝ] R3, EqOn L v (s : Set R3) := by
  classical
  obtain ⟨t, ht, hind, hspan⟩ := exists_subset_affineIndependent_affineSpan_eq_top hi
  let b : AffineBasis t ℝ R3 := ⟨Subtype.val, hind, by rwa [Subtype.range_coe]⟩
  let := b.finite
  let := Fintype.ofFinite t
  let p (i : t) := v i
  refine ⟨(Finset.univ.affineCombination ℝ p).comp b.coords, fun x hx => ?_⟩
  let i : t := ⟨x, ht hx⟩
  change Finset.univ.affineCombination ℝ p (b.coords (b i)) = p i
  exact Finset.univ.affineCombination_of_eq_one_of_eq_zero _ _ (Finset.mem_univ i)
    (b.coord_apply_eq i) (fun j _ hji => b.coord_apply_ne hji)

/-- Interpolation on a mesh agrees on shared faces and is continuous on the entire carrier. -/
theorem interpolate_mesh (K : SimplicialComplex ℝ R3) (hk : K.faces.Finite) (v : R3 → R3) :
    ∃ f : R3 → R3, ContinuousOn f K.space ∧
      ∀ s ∈ K.faces, ∃ L : R3 →ᵃ[ℝ] R3,
        EqOn f L (convexHull ℝ (s : Set R3)) ∧ EqOn L v (s : Set R3) := by
  classical
  let := hk.to_subtype
  choose L hL using fun s : K.faces => extend_vertex_values s.val (K.indep s.2) v
  let C (s : K.faces) := convexHull ℝ (s.val : Set R3)
  have pick (x : R3) (hx : x ∈ K.space) : ∃ s : K.faces, x ∈ C s := by
    obtain ⟨s, hs, hx⟩ := SimplicialComplex.mem_space_iff.mp hx
    exact ⟨⟨s, hs⟩, hx⟩
  let f (x : R3) := if hx : x ∈ K.space then L (pick x hx).choose x else 0
  have he (s : K.faces) : EqOn f (L s) (C s) := by
    intro x hx
    have h := K.convexHull_subset_space s.2 hx
    let t := (pick x h).choose
    have ht := (pick x h).choose_spec
    have hv : EqOn (L t) (L s) ((t.val : Set R3) ∩ s.val) :=
      fun q hq => (hL t hq.1).trans (hL s hq.2).symm
    exact (dite_eq_left h).trans (AffineMap.eqOn_affineSpan hv
      (convexHull_subset_affineSpan _ (K.inter_subset_convexHull t.2 s.2 ⟨ht, hx⟩)))
  refine ⟨f, ?_, fun s hs => ⟨L ⟨s, hs⟩, he _, hL _⟩⟩
  have hc (s : K.faces) : IsClosed (C s) := (s.val.finite_toSet.isCompact_convexHull ℝ).isClosed
  have hcov : ⋃ s, C s = K.space := by
    ext x
    exact mem_iUnion.trans ⟨fun ⟨s, h⟩ => K.convexHull_subset_space s.2 h, pick x⟩
  rw [← hcov]
  exact (locallyFinite_of_finite C).continuousOn_iUnion hc
    (fun s => (L s).continuous_of_finiteDimensional.continuousOn.congr (he s))

/-- An ambient vertex assignment with a face-preserving inverse induces a two-sided
piecewise affine homeomorphism on the carriers. Both maps take the prescribed vertex values. -/
theorem realize_mesh_equivalence (K J : SimplicialComplex ℝ R3)
    (hK : K.faces.Finite) (hJ : J.faces.Finite) (v w : R3 → R3)
    (hv : ∀ s ∈ K.faces, s.image v ∈ J.faces)
    (hw : ∀ s ∈ J.faces, s.image w ∈ K.faces)
    (hwv : EqOn (w ∘ v) id K.vertices) (hvw : EqOn (v ∘ w) id J.vertices) :
    ∃ e : K.space ≃ₜ J.space,
      (∀ s ∈ K.faces, ∃ L : R3 →ᵃ[ℝ] R3, EqOn L v (s : Set R3) ∧
        ∀ x : K.space, x.val ∈ convexHull ℝ (s : Set R3) → (e x).val = L x) ∧
      (∀ s ∈ J.faces, ∃ L : R3 →ᵃ[ℝ] R3, EqOn L w (s : Set R3) ∧
        ∀ x : J.space, x.val ∈ convexHull ℝ (s : Set R3) → (e.symm x).val = L x) := by
  classical
  obtain ⟨f, hf, hL⟩ := interpolate_mesh K hK v
  obtain ⟨g, hg, hM⟩ := interpolate_mesh J hJ w
  have image_face {K' : SimplicialComplex ℝ R3} {f' v' : R3 → R3}
      (h : ∀ s ∈ K'.faces, ∃ L : R3 →ᵃ[ℝ] R3, EqOn f' L (convexHull ℝ (s : Set R3)) ∧
        EqOn L v' (s : Set R3)) (s : Finset R3) (hs : s ∈ K'.faces) :
      f' '' convexHull ℝ (s : Set R3) = convexHull ℝ (s.image v' : Set R3) := by
    obtain ⟨L, he, hverts⟩ := h s hs
    rw [he.image_eq, L.image_convexHull, hverts.image_eq, Finset.coe_image]
  have maps {K' J' : SimplicialComplex ℝ R3} {f' v' : R3 → R3}
      (hv' : ∀ s ∈ K'.faces, s.image v' ∈ J'.faces)
      (hi : ∀ s ∈ K'.faces, f' '' convexHull ℝ (s : Set R3) =
        convexHull ℝ (s.image v' : Set R3)) : MapsTo f' K'.space J'.space := by
    intro x hx
    obtain ⟨s, hs, hx⟩ := SimplicialComplex.mem_space_iff.mp hx
    exact J'.convexHull_subset_space (hv' s hs) (hi s hs ▸ mem_image_of_mem f' hx)
  have left {K' J' : SimplicialComplex ℝ R3} {f' g' v' w' : R3 → R3}
      (h : ∀ s ∈ K'.faces, ∃ L : R3 →ᵃ[ℝ] R3, EqOn f' L (convexHull ℝ (s : Set R3)) ∧
        EqOn L v' (s : Set R3))
      (h' : ∀ s ∈ J'.faces, ∃ M : R3 →ᵃ[ℝ] R3, EqOn g' M (convexHull ℝ (s : Set R3)) ∧
        EqOn M w' (s : Set R3)) (hv' : ∀ s ∈ K'.faces, s.image v' ∈ J'.faces)
      (hi : EqOn (w' ∘ v') id K'.vertices) : LeftInvOn g' f' K'.space := by
    intro x hx
    obtain ⟨s, hs, hx⟩ := SimplicialComplex.mem_space_iff.mp hx
    obtain ⟨L, hfL, hLv⟩ := h s hs
    obtain ⟨M, hgM, hMw⟩ := h' _ (hv' s hs)
    have he : EqOn (M.comp L) (AffineMap.id ℝ R3) (s : Set R3) := by
      intro q hq
      change M (L q) = q
      rw [hLv hq, hMw (Finset.mem_image_of_mem v' hq)]
      exact hi (K'.vertices_eq.symm ▸ mem_iUnion₂.mpr ⟨s, hs, hq⟩)
    rw [hgM (image_face h s hs ▸ mem_image_of_mem f' hx), hfL hx]
    exact AffineMap.eqOn_affineSpan he (convexHull_subset_affineSpan _ hx)
  have hm := maps hv (image_face hL)
  have hn := maps hw (image_face hM)
  let e : K.space ≃ₜ J.space := {
    toFun := hm.restrict f K.space J.space
    invFun := hn.restrict g J.space K.space
    left_inv := fun x => Subtype.ext (left hL hM hv hwv x.2)
    right_inv := fun x => Subtype.ext (left hM hL hw hvw x.2)
    continuous_toFun := hf.mapsToRestrict hm
    continuous_invFun := hg.mapsToRestrict hn }
  refine ⟨e, fun s hs => ?_, fun s hs => ?_⟩
  · obtain ⟨L, he, hLv⟩ := hL s hs
    exact ⟨L, hLv, fun x hx => he hx⟩
  · obtain ⟨L, he, hLw⟩ := hM s hs
    exact ⟨L, hLw, fun x hx => he hx⟩

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
