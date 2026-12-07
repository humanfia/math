-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/SimplexInjections.lean.
-- Adapted from o150/x0392 at 715ed45, SimplexInjections.lean.
import Submission.Lib.LiftedPolyhedra

open Set Geometry LeanEval.KnotTheory
open Submission.Lib.LiftedPolyhedra.MarkedWeights

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower

/-- An affine map is injective on a simplex precisely when its vertex images
are affinely independent. This also covers simplices in proper affine planes. -/
theorem affine_independent_iff_injOn_hull {s : Finset R3}
    (ind : AffineIndependent ℝ ((↑) : s → R3)) (L : R3 →ᵃ[ℝ] R3) :
    AffineIndepOn ℝ L (s : Set R3) ↔ InjOn L (convexHull ℝ (s : Set R3)) := by
  classical
  constructor
  · intro images
    let p (i : s) : R3 := L i.val
    let t : Finset s := Finset.univ
    obtain ⟨C,hC⟩ := affine_inverse_on_face (p := p) (s := t)
      (images.comp_embedding (Function.Embedding.subtype _))
    let G := (evaluate ((↑) : s → R3)).toAffineMap.comp C
    have recover : EqOn (G.comp L) (AffineMap.id ℝ R3) (s : Set R3) := by
      intro v hv
      let i : s := ⟨v,hv⟩
      have atVert := hC (point i) (point_mem (s := t) (Finset.mem_univ i))
      rw [evaluate_point] at atVert
      change evaluate ((↑) : s → R3) (C (p i)) = i.val
      rw [atVert,evaluate_point]
    have left {x} (hx : x ∈ convexHull ℝ (s : Set R3)) : G (L x) = x :=
      AffineMap.eqOn_affineSpan recover (convexHull_subset_affineSpan _ hx)
    intro x hx y hy e
    exact (left hx).symm.trans ((congrArg G e).trans (left hy))
  · intro one
    change AffineIndependent ℝ (fun i : s => L i.val)
    by_contra hn
    obtain ⟨I,z,h₁,h₂⟩ := Convex.radon_partition hn
    let f : s → R3 := Subtype.val
    have lift (J : Set s) (hz : z ∈ convexHull ℝ ((fun i : s => L i.val) '' J)) :
        ∃ x ∈ convexHull ℝ (f '' J), L x = z := by
      change z ∈ convexHull ℝ ((L ∘ f) '' J) at hz
      rwa [Set.image_comp,← L.image_convexHull] at hz
    obtain ⟨x,hx,ex⟩ := lift I h₁
    obtain ⟨y,hy,ey⟩ := lift Iᶜ h₂
    have sub (J : Set s) : f '' J ⊆ (s : Set R3) := by
      rintro _ ⟨v,_,rfl⟩
      exact v.property
    have e := one (convexHull_mono (sub I) hx) (convexHull_mono (sub Iᶜ) hy) (ex.trans ey.symm)
    exact disjoint_left.mp (ind.affineSpan_disjoint_of_disjoint disjoint_compl_right)
      (convexHull_subset_affineSpan _ hx) (e ▸ convexHull_subset_affineSpan _ hy)

/-- A finite complex admitting simplexwise injections has finite fibers. -/
theorem finite_fiber_of_injOn_faces (K : SimplicialComplex ℝ R3) (fin : K.faces.Finite)
    {q : R3 → R3} (inj : ∀ s ∈ K.faces, InjOn q (convexHull ℝ (s : Set R3))) (y : R3) :
    (K.space ∩ q ⁻¹' {y}).Finite := by
  let H (s : Finset R3) := convexHull ℝ (s : Set R3) ∩ q ⁻¹' {y}
  have finite (s) (hs : s ∈ K.faces) : (H s).Finite := by
    apply Set.Subsingleton.finite
    intro x hx z hz
    exact inj s hs hx.1 hz.1 (hx.2.trans hz.2.symm)
  apply (fin.biUnion finite).subset
  intro x hx
  obtain ⟨s,hs,u⟩ := K.mem_space_iff.mp hx.1
  exact mem_iUnion₂.mpr ⟨s,hs,u,hx.2⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower
