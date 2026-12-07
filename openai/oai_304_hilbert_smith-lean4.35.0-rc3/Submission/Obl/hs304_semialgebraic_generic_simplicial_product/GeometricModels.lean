import Mathlib
import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.CoefficientModels

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_generic_simplicial_product

open Convexity
open Submission.Lib.HS304SimplicialLocalProducts

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Evaluate formal barycentric coefficients at their geometric vertices. -/
def coefficientPoint (w : StdSimplex ℝ E) : E := w.weights.sum (fun v a => a • v)

theorem continuous_coefficientPoint : Continuous (coefficientPoint (E := E)) := by
  letI : ConvexSpace ℝ E := ConvexSpace.ofModule
  letI : IsModuleConvexSpace ℝ E := IsModuleConvexSpace.of_module
  convert StdSimplex.continuous_of_affineMap
    (StdSimplex.affineMapMk (R := ℝ) (id : E → E)) using 1
  funext w
  simp [coefficientPoint, StdSimplex.affineMapMk_apply, iConvexComb_eq_sum]

theorem sum_weights_of_support_subset (w : StdSimplex ℝ E) (s : Finset E)
    (h : w.weights.support ⊆ s) : ∑ v ∈ s, w.weights v = 1 := by
  rw [← w.weights.sum_of_support_subset h (fun _ a => a) (by simp)]
  exact w.total

theorem coefficientPoint_eq_sum (w : StdSimplex ℝ E) (s : Finset E)
    (h : w.weights.support ⊆ s) :
    coefficientPoint w = ∑ v ∈ s, w.weights v • v :=
  w.weights.sum_of_support_subset h (fun v a => a • v) (by simp)

theorem coefficientPoint_mem_convexHull (w : StdSimplex ℝ E) :
    coefficientPoint w ∈ convexHull ℝ (w.weights.support : Set E) := by
  rw [Finset.mem_convexHull']
  exact ⟨w.weights, fun v _ => w.weights_nonneg v, w.total, rfl⟩

theorem exists_coefficients_of_mem_convexHull (s : Finset E) {x : E}
    (hx : x ∈ convexHull ℝ (s : Set E)) :
    ∃ w : StdSimplex ℝ E, w.weights.support ⊆ s ∧ coefficientPoint w = x := by
  classical
  obtain ⟨u, hu, hsum, hpoint⟩ := Finset.mem_convexHull'.mp hx
  let c : E →₀ ℝ := Finsupp.onFinset s (fun v => if v ∈ s then u v else 0)
    (by intro v hv; by_contra h; simp [h] at hv)
  have hcs : c.support ⊆ s := Finsupp.support_onFinset_subset
  have hcn : ∀ v, 0 ≤ c v := by
    intro v
    by_cases hv : v ∈ s <;> simp [c, hv, hu]
  have hct : (c.sum fun _ a => a) = 1 := by
    rw [c.sum_of_support_subset hcs (fun _ a => a) (by simp)]
    simpa [c] using hsum
  refine ⟨⟨c, hcn, hct⟩, hcs, ?_⟩
  change (c.sum fun v a => a • v) = x
  rw [c.sum_of_support_subset hcs (fun v a => a • v) (by simp)]
  simpa [c] using hpoint

/-- Affine independence gives uniqueness of coefficients on one face. -/
theorem coefficientPoint_injective_on_face (s : Finset E)
    (hs : AffineIndependent ℝ ((↑) : s → E)) (x y : StdSimplex ℝ E)
    (hx : x.weights.support ⊆ s) (hy : y.weights.support ⊆ s)
    (hxy : coefficientPoint x = coefficientPoint y) : x = y := by
  have hsum : ∑ v ∈ s, x.weights v = ∑ v ∈ s, y.weights v := by
    rw [sum_weights_of_support_subset x s hx, sum_weights_of_support_subset y s hy]
  have hpoint : ∑ v ∈ s, x.weights v • v = ∑ v ∈ s, y.weights v • v := by
    rw [← coefficientPoint_eq_sum x s hx, ← coefficientPoint_eq_sum y s hy, hxy]
  apply StdSimplex.ext
  ext v
  by_cases hv : v ∈ s
  · exact hs.eq_of_sum_eq_sum_subtype hsum hpoint v hv
  · rw [Finsupp.notMem_support_iff.mp (fun h => hv (hx h)),
      Finsupp.notMem_support_iff.mp (fun h => hv (hy h))]

variable (K : Geometry.SimplicialComplex ℝ E)

/-- Barycentric evaluation lands in the underlying geometric polyhedron. -/
def geometricRealizationMap : C(realization K.toPreAbstractSimplicialComplex, ↥K.space) where
  toFun w := ⟨coefficientPoint w.val,
    Geometry.SimplicialComplex.convexHull_subset_space w.property
      (coefficientPoint_mem_convexHull w.val)⟩
  continuous_toFun :=
    (continuous_coefficientPoint.comp continuous_subtype_val).subtype_mk _

/-- The intersection condition on geometric faces gives global uniqueness of
barycentric coefficients, although different faces need not span independently. -/
theorem geometricRealizationMap_injective : Function.Injective (geometricRealizationMap K) := by
  classical
  intro x y hxy
  have heq : coefficientPoint x.val = coefficientPoint y.val := congrArg Subtype.val hxy
  have hinter : coefficientPoint x.val ∈
      convexHull ℝ ((x.val.weights.support ∩ y.val.weights.support : Finset E) : Set E) := by
    rw [Finset.coe_inter]
    apply K.inter_subset_convexHull x.property y.property
    exact ⟨coefficientPoint_mem_convexHull x.val, heq ▸ coefficientPoint_mem_convexHull y.val⟩
  obtain ⟨w, hw, hpoint⟩ := exists_coefficients_of_mem_convexHull _ hinter
  have hxw : x.val = w := coefficientPoint_injective_on_face _ (K.indep x.property)
    x.val w (Finset.Subset.refl _) (hw.trans Finset.inter_subset_left) hpoint.symm
  have hyw : y.val = w := coefficientPoint_injective_on_face _ (K.indep y.property)
    y.val w (Finset.Subset.refl _) (hw.trans Finset.inter_subset_right) (heq.symm.trans hpoint.symm)
  exact Subtype.ext (hxw.trans hyw.symm)

theorem geometricRealizationMap_surjective : Function.Surjective (geometricRealizationMap K) := by
  intro x
  obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.mp x.property
  obtain ⟨w, hw, hpoint⟩ := exists_coefficients_of_mem_convexHull s hxs
  have hwface : w ∈ realization K.toPreAbstractSimplicialComplex :=
    K.down_closed hs hw w.support_weights_nonempty
  exact ⟨⟨w, hwface⟩, Subtype.ext hpoint⟩

/-- A finite geometric complex has its actual coefficient realization as a
homeomorphic model. -/
def geometricRealizationHomeomorph (hK : K.faces.Finite) :
    realization K.toPreAbstractSimplicialComplex ≃ₜ ↥K.space := by
  haveI : CompactSpace (realization K.toPreAbstractSimplicialComplex) :=
    compactSpace_coefficient_realization K.toPreAbstractSimplicialComplex hK
  exact Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (geometricRealizationMap K)
      ⟨geometricRealizationMap_injective K, geometricRealizationMap_surjective K⟩)
    (geometricRealizationMap K).continuous

/-- The precise finite numbered coefficient model required in o223 exists for
every finite geometric polyhedron. -/
theorem exists_geometric_coefficient_model (hK : K.faces.Finite) :
    ∃ (m : ℕ) (L : PreAbstractSimplicialComplex (Fin m)),
      Nonempty (↥K.space ≃ₜ realization L) := by
  obtain ⟨m, L, ⟨e⟩⟩ := exists_finite_coefficient_model K.toPreAbstractSimplicialComplex hK
  exact ⟨m, L, ⟨(geometricRealizationHomeomorph K hK).symm.trans e⟩⟩

end

end Submission.Obl.hs304_semialgebraic_generic_simplicial_product
