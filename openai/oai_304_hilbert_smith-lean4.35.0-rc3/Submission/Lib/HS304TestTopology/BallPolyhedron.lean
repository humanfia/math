import Mathlib.Analysis.Convex.SimplicialComplex.AffineIndependentUnion
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# Finite simplex models for closed balls

The convex-body normalization follows the same local Mathlib route used by
hs304_polyhedral_sphere_approx/SimplexBoundary.lean for sphere boundaries.
Here the whole simplex gives a finite-polyhedron model for the closed-ball
factor of the sphere-disk homotopy test.
-/

namespace Submission.Lib.HS304TestTopology

open Set Metric

/-- A compact convex body with nonempty interior is homeomorphic to every
closed ball of positive radius in its ambient normed space. -/
theorem compact_convexBody_homeomorph_closedBall {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Set E) (hc : Convex ℝ s)
    (hi : (interior s).Nonempty) (hk : IsCompact s) (r : ℝ) (hr : 0 < r) :
    Nonempty (s ≃ₜ closedBall (0 : E) r) := by
  obtain ⟨h, _, hh, _⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hi hk.isBounded
  have hhs : h '' s = closedBall (0 : E) 1 := by
    simpa only [hk.isClosed.closure_eq] using hh
  let e₁ : s ≃ₜ closedBall (0 : E) 1 := (h.image s).trans (Homeomorph.setCongr hhs)
  have hri : (interior (closedBall (0 : E) r)).Nonempty :=
    ⟨0, (interior_maximal ball_subset_closedBall isOpen_ball) (mem_ball_self hr)⟩
  obtain ⟨h₂, _, hh₂, _⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall
      (convex_closedBall (0 : E) r) hri isBounded_closedBall
  have hh₂' : h₂ '' closedBall (0 : E) r = closedBall (0 : E) 1 := by
    simpa only [isClosed_closedBall.closure_eq] using hh₂
  let e₂ : closedBall (0 : E) r ≃ₜ closedBall (0 : E) 1 :=
    (h₂.image _).trans (Homeomorph.setCongr hh₂')
  exact ⟨e₁.trans e₂.symm⟩

variable {ι E : Type*} [Fintype ι] [Nonempty ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The full simplex on a finite affine basis, including all its faces. -/
noncomputable def fullSimplexComplex (b : AffineBasis ι ℝ E) :
    Geometry.SimplicialComplex ℝ E := by
  classical
  refine Geometry.SimplicialComplex.ofAffineIndependent
    ((⊤ : PreAbstractSimplicialComplex ι).map b) (b.ind.range.mono ?_)
  rintro x hx
  obtain ⟨s, ⟨t, ht, rfl⟩, hx⟩ := Set.mem_iUnion₂.mp hx
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  exact Set.mem_range_self i

theorem fullSimplexComplex_faces_finite (b : AffineBasis ι ℝ E) :
    (fullSimplexComplex b).faces.Finite := by
  classical
  exact (Set.toFinite (⊤ : PreAbstractSimplicialComplex ι).faces).image (fun s => s.image b)

theorem fullSimplexComplex_space (b : AffineBasis ι ℝ E) :
    (fullSimplexComplex b).space = convexHull ℝ (Set.range b) := by
  classical
  ext x
  rw [Geometry.SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨s, ⟨t, ht, rfl⟩, hx⟩
    apply convexHull_mono _ hx
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    exact Set.mem_range_self i
  · intro hx
    refine ⟨Finset.univ.image b, ⟨Finset.univ, Finset.univ_nonempty, rfl⟩, ?_⟩
    simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using hx

/-- Every positive-radius closed ball has a finite full-simplex model, with
an arbitrary equivalent norm on its ambient space allowed. -/
theorem fullSimplexComplex_homeomorph_closedBall {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (b : AffineBasis ι ℝ E)
    (e : E ≃L[ℝ] F) (r : ℝ) (hr : 0 < r) :
    Nonempty (↥(fullSimplexComplex b).space ≃ₜ closedBall (0 : F) r) := by
  let s : Set F := e '' convexHull ℝ (Set.range b)
  have hc : Convex ℝ s := (convex_convexHull ℝ _).linear_image e.toLinearMap
  have hk : IsCompact s := ((Set.finite_range b).isCompact_convexHull ℝ).image e.continuous
  have hi : (interior s).Nonempty := by
    rw [show s = e.toHomeomorph '' convexHull ℝ (Set.range b) from rfl,
      ← e.toHomeomorph.image_interior]
    exact ⟨_, ⟨_, b.centroid_mem_interior_convexHull, rfl⟩⟩
  obtain ⟨h⟩ := compact_convexBody_homeomorph_closedBall s hc hi hk r hr
  exact ⟨((Homeomorph.setCongr (fullSimplexComplex_space b)).trans
    (e.toHomeomorph.image _)).trans h⟩

/-- Closed balls in finite-dimensional real normed spaces have actual finite
geometric simplicial-complex models in a standard coordinate space. -/
theorem exists_finiteSimplex_model_closedBall (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (r : ℝ) (hr : 0 < r) :
    ∃ (N : ℕ) (K : Geometry.SimplicialComplex ℝ (Fin N → ℝ)),
      K.faces.Finite ∧ Nonempty (↥K.space ≃ₜ closedBall (0 : F) r) := by
  let N := Module.finrank ℝ F
  let e : (Fin N → ℝ) ≃L[ℝ] F := (Module.finBasis ℝ F).equivFunL.symm
  obtain ⟨b⟩ := AffineBasis.exists_affineBasis_of_finiteDimensional
    (k := ℝ) (V := Fin N → ℝ) (P := Fin N → ℝ) (ι := Fin (N + 1)) (by simp)
  exact ⟨N, fullSimplexComplex b, fullSimplexComplex_faces_finite b,
    fullSimplexComplex_homeomorph_closedBall b e r hr⟩

end Submission.Lib.HS304TestTopology
