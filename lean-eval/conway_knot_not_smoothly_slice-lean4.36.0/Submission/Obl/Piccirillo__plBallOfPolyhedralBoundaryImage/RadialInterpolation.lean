-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/RadialInterpolation.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.RayCells
import Submission.Obl.Piccirillo__collarTriangulatedRegion.Formulas

open Set Filter Geometry LeanEval.KnotTheory
open scoped Topology
open Submission.Obl.Piccirillo__collarTriangulatedRegion
namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Radial

noncomputable def cell (s : Finset R3) : Set R3 := rays (convexHull ℝ (s : Set R3))

theorem eq_on_rays {Y : Type*} [AddCommGroup Y] [Module ℝ Y] {s : Finset R3} {L M : R3 →ₗ[ℝ] Y}
    (h : EqOn L M (s : Set R3)) : EqOn L M (cell s) := by
  have he := AffineMap.eqOn_affineSpan (f := L.toAffineMap) (g := M.toAffineMap) h
  rintro _ ⟨t,_,y,hy,rfl⟩
  rw [map_smul,map_smul]
  exact congrArg (t • ·) (he (convexHull_subset_affineSpan _ hy))

theorem cells_cover (K : SimplicialComplex ℝ R3) {D : Set R3} (hc : IsCompact D) (hv : Convex ℝ D)
    (h0 : D ∈ 𝓝 (0:R3)) (hS : K.space = frontier D) (x : R3) : ∃ s ∈ K.faces, x ∈ cell s := by
  by_cases hz : x = 0
  · obtain ⟨y,hy⟩ := nonempty_frontier_iff.mpr ⟨⟨0,mem_of_mem_nhds h0⟩,hc.ne_univ⟩
    obtain ⟨s,hs,hys⟩ := SimplicialComplex.mem_space_iff.mp (hS.symm ▸ hy)
    exact ⟨s,hs,hz ▸ rays_zero ⟨y,hys⟩⟩
  obtain ⟨s,hs,hys⟩ := SimplicialComplex.mem_space_iff.mp (hS.symm ▸ direction_mem hc hv h0 hz)
  exact ⟨s,hs,gauge D x,gauge_nonneg x,_,hys,rescale_direction hc h0 hz⟩

private theorem interpolate_rays (K : SimplicialComplex ℝ R3) (hK : K.faces.Finite)
    {D : Set R3} (hc : IsCompact D) (hv : Convex ℝ D) (h0 : D ∈ 𝓝 (0:R3))
    (hS : K.space = frontier D) (k : R3 → ℝ)
    (hsep : ∀ s ∈ K.faces, ∃ l : R3 →ₗ[ℝ] ℝ, ∀ x ∈ s, l x = 1) :
    ∃ f : R3 → R3, Continuous f ∧ Formulas f ∧ ∀ s ∈ K.faces, ∃ A : R3 →ₗ[ℝ] R3,
      EqOn f A (cell s) ∧ ∀ v ∈ s, A v = k v • v := by
  classical
  let _ := hK.fintype
  obtain ⟨_,_,hmap⟩ := interpolate_mesh K hK (fun v => k v • v)
  have linear_piece (s : K.faces) : ∃ A : R3 →ₗ[ℝ] R3, ∀ v ∈ s.val, A v = k v • v := by
    obtain ⟨L,_,hL⟩ := hmap s.val s.2
    obtain ⟨l,hl⟩ := hsep _ s.2
    refine ⟨L.linear + l.smulRight (L 0),fun v hv => ?_⟩
    change L.linear v + l v • L 0 = k v • v
    rw [hl v hv,one_smul]
    exact (show L.linear v + L 0 = L v by simpa using (L.map_vadd (0:R3) v).symm).trans (hL hv)
  choose A hA using linear_piece
  have in_side (s : K.faces) : convexHull ℝ (s.val : Set R3) ⊆ frontier D :=
    hS ▸ K.convexHull_subset_space s.2
  have meet (s t : K.faces) {x : R3} (hs : x ∈ cell s.val) (ht : x ∈ cell t.val) : A s x = A t x := by
    by_cases hz : x = 0
    · simp [hz]
    have hy := K.inter_subset_convexHull s.2 t.2 ⟨direction_of_ray hv h0 (in_side s) hz hs,
      direction_of_ray hv h0 (in_side t) hz ht⟩
    have agree : EqOn (A s).toAffineMap (A t).toAffineMap ((s.val : Set R3) ∩ t.val) :=
      fun v h => (hA s v h.1).trans (hA t v h.2).symm
    have he : A s (direction D x) = A t (direction D x) :=
      AffineMap.eqOn_affineSpan agree (convexHull_subset_affineSpan _ hy)
    have hscaled := congrArg (fun y : R3 => gauge D x • y) he
    simpa only [← map_smul,rescale_direction hc h0 hz] using hscaled
  have cover (x : R3) : ∃ s : K.faces, x ∈ cell s.val := by
    obtain ⟨s,hs,hx⟩ := cells_cover K hc hv h0 hS x
    exact ⟨⟨s,hs⟩,hx⟩
  let f (x : R3) := A (cover x).choose x
  have he (s : K.faces) : EqOn f (A s) (cell s.val) := fun _ hx => meet _ _ (cover _).choose_spec hx
  have hcl (s : K.faces) : IsClosed (cell s.val) := isClosed_rays hc hv h0 (in_side s)
    (s.val.finite_toSet.isCompact_convexHull ℝ).isClosed ((SimplicialComplex.nonempty_of_mem_faces s.2).to_set.mono (subset_convexHull ℝ _))
  refine ⟨f,(locallyFinite_of_finite (fun s : K.faces => cell s.val)).continuous (iUnion_eq_univ_iff.mpr cover)
    hcl (fun s => (A s).continuous_of_finiteDimensional.continuousOn.congr (he s)),?_,fun s hs => ⟨_,he ⟨s,hs⟩,hA ⟨s,hs⟩⟩⟩
  let S (s : K.faces) := (A s).toAffineMap
  exact ⟨Finset.univ.image S,fun x => ⟨_,Finset.mem_image_of_mem S (Finset.mem_univ (cover x).choose),rfl⟩⟩

/-- Independently rescale every vertex of a triangulated polyhedral link by
a positive factor. Linear interpolation in the cones gives a global
piecewise linear homeomorphism, preserving each cone in both directions. -/
theorem interpolate_positive_scaling (K : SimplicialComplex ℝ R3) (hK : K.faces.Finite)
    {D : Set R3} (hc : IsCompact D) (hv : Convex ℝ D) (h0 : D ∈ 𝓝 (0:R3))
    (hS : K.space = frontier D)
    (hsep : ∀ s ∈ K.faces, ∃ l : R3 →ₗ[ℝ] ℝ, ∀ x ∈ s, l x = 1)
    (k : R3 → ℝ) (hk : ∀ v ∈ K.vertices, 0 < k v) :
    ∃ g : R3 ≃ₜ R3, AffineCharts g ∧ ∀ s ∈ K.faces,
      MapsTo g (cell s) (cell s) ∧ MapsTo g.symm (cell s) (cell s) ∧
      ∃ L : R3 →ₗ[ℝ] R3, EqOn g L (cell s) ∧ ∀ v ∈ s, L v = k v • v := by
  obtain ⟨f,fc,ff,hf⟩ := interpolate_rays K hK hc hv h0 hS k hsep
  obtain ⟨q,qc,qf,hq⟩ := interpolate_rays K hK hc hv h0 hS (fun v => (k v)⁻¹) hsep
  have side {s : Finset R3} (hs : s ∈ K.faces) :
      MapsTo f (cell s) (cell s) ∧ MapsTo q (cell s) (cell s) ∧
      EqOn (q ∘ f) id (cell s) ∧ EqOn (f ∘ q) id (cell s) := by
    obtain ⟨L,hL,hLv⟩ := hf s hs
    obtain ⟨M,hM,hMv⟩ := hq s hs
    have hp (v : R3) (hx : v ∈ s) := hk v (K.vertices_eq.symm ▸ mem_iUnion₂.mpr ⟨s,hs,hx⟩)
    have hmL := preserves_rays s L (fun v h => ⟨_,(hp v h).le,hLv v h⟩)
    have hmM := preserves_rays s M (fun v h => ⟨_,(inv_pos.mpr (hp v h)).le,hMv v h⟩)
    refine ⟨fun x hx => hL hx ▸ hmL hx,fun x hx => hM hx ▸ hmM hx,?_,?_⟩
    · intro x hx
      change q (f x) = x
      rw [hL hx,hM (hmL hx)]
      apply eq_on_rays (L := M.comp L) (M := LinearMap.id) _ hx
      intro v hv
      change M (L v) = v
      rw [hLv v hv,map_smul,hMv v hv,smul_inv_smul₀ (hp v hv).ne']
    · intro x hx
      change f (q x) = x
      rw [hM hx,hL (hmM hx)]
      apply eq_on_rays (L := L.comp M) (M := LinearMap.id) _ hx
      intro v hv
      change L (M v) = v
      rw [hMv v hv,map_smul,hLv v hv,inv_smul_smul₀ (hp v hv).ne']
  have cov := cells_cover K hc hv h0 hS
  let g : R3 ≃ₜ R3 := {
    toFun := f
    invFun := q
    continuous_toFun := fc
    continuous_invFun := qc
    left_inv := fun x => by obtain ⟨s,hs,hx⟩ := cov x; exact (side hs).2.2.1 hx
    right_inv := fun x => by obtain ⟨s,hs,hx⟩ := cov x; exact (side hs).2.2.2 hx }
  exact ⟨g,⟨ff,qf⟩,fun s hs => ⟨(side hs).1,(side hs).2.1,hf s hs⟩⟩

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Radial
