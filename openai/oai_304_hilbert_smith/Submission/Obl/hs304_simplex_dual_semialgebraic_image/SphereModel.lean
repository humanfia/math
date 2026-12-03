-- Adapted from o172, session x0629, commits d164f8c through 04079a3,
-- Submission/Obl/hs304_semialgebraic_sphere_duality/SphereModel.lean. All proofs written in this workspace.
import Submission.Obl.hs304_simplex_dual_semialgebraic_image.RadialGraph
import Submission.Obl.hs304_polyhedral_sphere_approx.SimplexBoundary
import Mathlib.Analysis.Convex.GaugeRescale

set_option autoImplicit false

namespace Submission.Obl.hs304_simplex_dual_semialgebraic_image

open Set Metric Filter
open scoped Topology Pointwise
open Submission.Lib.HS304SphereWittInputs
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_polyhedral_sphere_approx

noncomputable section

/-- Radial rescaling of the frontier of a convex neighbourhood of zero.
The explicit formula is retained for the polynomial graph calculation. -/
def radialFrontierSphere {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Set E) (hc : Convex ℝ s) (h0 : s ∈ 𝓝 0) (hb : Bornology.IsBounded s) :
    frontier s ≃ₜ sphere (0 : E) 1 := by
  let h := gaugeRescaleHomeomorph s (ball (0 : E) 1) hc h0
    (NormedSpace.isVonNBounded_of_isBounded ℝ hb)
    (convex_ball 0 1) (ball_mem_nhds _ (by norm_num))
    (NormedSpace.isVonNBounded_ball ℝ E 1)
  have hi : h '' interior s = ball (0 : E) 1 := by
    simpa only [isOpen_ball.interior_eq] using
      image_gaugeRescaleHomeomorph_interior hc h0
        (NormedSpace.isVonNBounded_of_isBounded ℝ hb)
        (convex_ball 0 1) (ball_mem_nhds 0 (by norm_num))
        (NormedSpace.isVonNBounded_ball ℝ E 1)
  have hcl : h '' closure s = closedBall (0 : E) 1 := by
    simpa only [closure_ball (0 : E) (by norm_num : (1 : ℝ) ≠ 0)] using
      image_gaugeRescaleHomeomorph_closure hc h0
        (NormedSpace.isVonNBounded_of_isBounded ℝ hb)
        (convex_ball 0 1) (ball_mem_nhds 0 (by norm_num))
        (NormedSpace.isVonNBounded_ball ℝ E 1)
  have hfr : h '' frontier s = sphere (0 : E) 1 := by
    rw [← closure_sdiff_interior, image_sdiff h.injective, hi, hcl,
      closedBall_sdiff_ball]
  exact (h.image _).trans (Homeomorph.setCongr hfr)

lemma radialFrontierSphere_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Set E) (hc : Convex ℝ s) (h0 : s ∈ 𝓝 0) (hb : Bornology.IsBounded s)
    (x : frontier s) :
    (radialFrontierSphere s hc h0 hb x).val = ‖x.val‖⁻¹ • x.val := by
  change gaugeRescale s (ball (0 : E) 1) x.val = _
  rw [gaugeRescale, (gauge_eq_one_iff_mem_frontier hc h0).mpr x.property,
    gauge_ball (by norm_num : (0 : ℝ) ≤ 1), div_one, one_div]

lemma polynomialSet_simplex {n : ℕ} {ι : Type} [Fintype ι]
    (b : AffineBasis ι ℝ (Fin n → ℝ)) :
    PolynomialSet (Fin n) (convexHull ℝ (Set.range b)) := by
  rw [b.convexHull_eq_nonneg_coord]
  choose p hp using (fun i => PolynomialSets.affine_polynomial (b.coord i))
  simpa only [← hp, mem_ofPred_eq] using
    PolynomialSets.all (fun i => {x | 0 ≤ MvPolynomial.eval x (p i)})
      (fun i => PolynomialSets.nonnegative (p i))

lemma polynomialSet_simplexBoundary {n : ℕ} {ι : Type} [Fintype ι]
    (b : AffineBasis ι ℝ (Fin n → ℝ)) :
    PolynomialSet (Fin n) (boundaryComplex b).space := by
  rw [boundaryComplex_space, frontier, ((Set.finite_range b).isCompact_convexHull ℝ).isClosed.closure_eq,
    b.interior_convexHull]
  choose p hp using (fun i => PolynomialSets.affine_polynomial (b.coord i))
  have hpos : PolynomialSet (Fin n) {x | ∀ i, 0 < (b.coord i) x} := by
    simpa only [← hp, mem_ofPred_eq] using
      PolynomialSets.all (fun i => {x | 0 < MvPolynomial.eval x (p i)})
        (fun i => PolynomialSet.positive (p i))
  exact (polynomialSet_simplex b).inter hpos.compl

/-- A full affine simplex can be translated so that zero is an interior point. -/
lemma exists_centered_affineBasis (n : ℕ) :
    ∃ b : AffineBasis (Fin (n + 1)) ℝ (Fin n → ℝ),
      (0 : Fin n → ℝ) ∈ interior (convexHull ℝ (Set.range b)) := by
  obtain ⟨b⟩ := AffineBasis.exists_affineBasis_of_finiteDimensional
    (k := ℝ) (V := Fin n → ℝ) (P := Fin n → ℝ) (ι := Fin (n + 1)) (by simp)
  let a := Finset.univ.centroid ℝ b
  refine ⟨-a +ᵥ b, ?_⟩
  have hrange : Set.range (-a +ᵥ b) = -a +ᵥ Set.range b := by
    ext x
    change (∃ i, -a + b i = x) ↔ ∃ y, (∃ i, b i = y) ∧ -a + y = x
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨b i, ⟨i, rfl⟩, hi⟩
    · rintro ⟨y, ⟨i, rfl⟩, hi⟩
      exact ⟨i, hi⟩
  rw [hrange, convexHull_vadd, interior_vadd]
  exact ⟨a, b.centroid_mem_interior_convexHull, neg_add_cancel a⟩

/-- A literal finite-polyhedron model of every standard sphere, with its
literal graph certified by polynomial inequalities. -/
theorem sphere_semialgebraic_model (d : ℕ) :
    ∃ (N : ℕ) (K : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ)),
      K.faces.Finite ∧ ∃ h : ↥K.space ≃ₜ (TestSpace.sphere d).top,
        PolynomialSet (Fin N ⊕ Fin (d + 1))
          (sphereGraph K (h : C(↥K.space, (TestSpace.sphere d).top))) := by
  obtain ⟨b, h0⟩ := exists_centered_affineBasis (d + 1)
  let K := boundaryComplex b
  let e := (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm
  let s := e '' convexHull ℝ (Set.range b)
  have hc : Convex ℝ s := (convex_convexHull ℝ _).linear_image e.toLinearMap
  have hk : IsCompact s :=
    ((Set.finite_range b).isCompact_convexHull ℝ).image e.continuous
  have hs0 : s ∈ 𝓝 0 := by
    apply mem_interior_iff_mem_nhds.mp
    rw [show s = e.toHomeomorph '' convexHull ℝ (Set.range b) from rfl,
      ← e.toHomeomorph.image_interior]
    exact ⟨0, h0, map_zero e⟩
  have hefr : e '' K.space = frontier s := by
    rw [show K.space = frontier (convexHull ℝ (Set.range b)) from
      boundaryComplex_space b]
    exact e.toHomeomorph.image_frontier _
  let h₁ : ↥K.space ≃ₜ frontier s :=
    (e.toHomeomorph.image _).trans (Homeomorph.setCongr hefr)
  let h : ↥K.space ≃ₜ (TestSpace.sphere d).top :=
    h₁.trans (radialFrontierSphere s hc hs0 hk.isBounded)
  refine ⟨d + 1, K, boundaryComplex_faces_finite b, h, ?_⟩
  apply polynomialSet_radialGraph K (polynomialSet_simplexBoundary b)
  · rw [show K.space = frontier (convexHull ℝ (Set.range b)) from
      boundaryComplex_space b]
    exact fun hz => hz.2 h0
  · intro x i
    change (radialFrontierSphere s hc hs0 hk.isBounded (h₁ x)).val i = _
    rw [radialFrontierSphere_apply]
    rfl

end
end Submission.Obl.hs304_simplex_dual_semialgebraic_image
