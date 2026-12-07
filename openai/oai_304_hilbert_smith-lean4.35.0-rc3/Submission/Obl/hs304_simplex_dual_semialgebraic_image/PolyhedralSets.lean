-- Adapted from o172, session x0629, commits d164f8c through 04079a3,
-- Submission/Obl/hs304_semialgebraic_sphere_duality/PolyhedralSets.lean. All proofs written in this workspace.
import Submission.Obl.hs304_simplex_dual_semialgebraic_image.PolynomialSets
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_simplex_dual_semialgebraic_image

open Set MvPolynomial
open Submission.Lib.HS304SphereWittInputs

noncomputable section

/-- A face of an affine basis is cut out by nonnegative coordinates and the
vanishing of the coordinates at the other vertices. -/
lemma affineBasis_face_hull {ι : Type} [Fintype ι] {n : ℕ}
    (b : AffineBasis ι ℝ (Fin n → ℝ)) (s : Finset ι) :
    convexHull ℝ (b '' (s : Set ι)) =
      {x | (∀ i, 0 ≤ (b.coord i) x) ∧ ∀ i, i ∉ s → (b.coord i) x = 0} := by
  classical
  ext x
  constructor
  · intro hx
    refine ⟨?_, ?_⟩
    · change x ∈ {x | ∀ i, 0 ≤ (b.coord i) x}
      rw [← b.convexHull_eq_nonneg_coord]
      exact convexHull_mono (Set.image_subset_range _ _) hx
    · intro i hi
      apply convexHull_min ?_ ((convex_singleton (0 : ℝ)).affine_preimage (b.coord i)) hx
      rintro y ⟨j, hj, rfl⟩
      exact b.coord_apply_ne (fun h => hi (h ▸ hj))
  · rintro ⟨hnonneg, hzero⟩
    have hsum : ∑ i ∈ s, (b.coord i) x = 1 := by
      rw [← b.sum_coord_apply_eq_one x]
      exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hzero i hi)
    have he : s.centerMass (fun i => (b.coord i) x) b = x := by
      rw [Finset.centerMass_eq_of_sum_1 s b hsum]
      calc
        _ = ∑ i, (b.coord i) x • b i :=
          Finset.sum_subset (Finset.subset_univ _)
            (fun i _ hi => by rw [hzero i hi, zero_smul])
        _ = x := b.linear_combination_coord_eq_self x
    rw [← he]
    exact s.centerMass_mem_convexHull (fun i _ => hnonneg i)
      (by rw [hsum]; norm_num) (fun i hi => ⟨i, hi, rfl⟩)

/-- No projection theorem for semialgebraic sets is needed for simplex faces:
an affinely independent finite set extends to an affine basis, whose scalar
coordinates are polynomials. -/
theorem polynomialSet_convexHull {n : ℕ} (s : Finset (Fin n → ℝ))
    (hs : AffineIndependent ℝ ((↑) : s → (Fin n → ℝ))) :
    PolynomialSet (Fin n) (convexHull ℝ (s : Set (Fin n → ℝ))) := by
  classical
  obtain ⟨t, hst, ht, hspan⟩ := exists_subset_affineIndependent_affineSpan_eq_top hs
  let b : AffineBasis t ℝ (Fin n → ℝ) :=
    ⟨Subtype.val, ht, by simpa only [Subtype.range_coe_subtype, Set.ofPred_mem_eq] using hspan⟩
  haveI := b.finite
  letI := Fintype.ofFinite t
  let u : Finset t := Finset.univ.filter (fun i => i.val ∈ s)
  have hu : b '' (u : Set t) = (s : Set (Fin n → ℝ)) := by
    ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact (Finset.mem_filter.mp hi).2
    · intro hx
      exact ⟨⟨x, hst hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
  rw [← hu, affineBasis_face_hull b u]
  choose p hp using (fun i : t => PolynomialSets.affine_polynomial (b.coord i))
  have hn : PolynomialSet (Fin n) {x | ∀ i, 0 ≤ (b.coord i) x} := by
    simpa only [← hp, Set.mem_ofPred_eq] using
      PolynomialSets.all (fun i => {x | 0 ≤ MvPolynomial.eval x (p i)})
        (fun i => PolynomialSets.nonnegative (p i))
  have hz : PolynomialSet (Fin n) {x | ∀ i, i ∉ u → (b.coord i) x = 0} := by
    have h := PolynomialSets.all
      (fun i : t => {x | MvPolynomial.eval x (if i ∈ u then 0 else p i) = 0})
      (fun i => PolynomialSets.zero _)
    convert h using 1
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hx i
      split_ifs with hi
      · simp
      · exact (hp i x) ▸ hx i hi
    · intro hx i hi
      have h := hx i
      simpa only [if_neg hi, hp] using h
  exact hn.inter hz

/-- Every finite geometric polyhedron is a Boolean polynomial set. -/
theorem polynomialSet_polyhedron {n : ℕ}
    (K : _root_.Geometry.SimplicialComplex ℝ (Fin n → ℝ)) (hK : K.faces.Finite) :
    PolynomialSet (Fin n) K.space := by
  classical
  change PolynomialSet (Fin n) (⋃ s ∈ K.faces, convexHull ℝ (s : Set (Fin n → ℝ)))
  simpa only [Set.Finite.mem_toFinset] using
    PolynomialSets.finite_iUnion hK.toFinset (fun s => convexHull ℝ (s : Set (Fin n → ℝ)))
      (fun s hs => polynomialSet_convexHull s (K.indep (hK.mem_toFinset.mp hs)))

end
end Submission.Obl.hs304_simplex_dual_semialgebraic_image
