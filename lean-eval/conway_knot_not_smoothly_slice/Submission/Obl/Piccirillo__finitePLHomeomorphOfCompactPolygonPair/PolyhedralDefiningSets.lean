import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SelectorCells
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.PolytopeCuts
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.FormulaAlgebra

open Set Function Filter Metric Geometry LeanEval.KnotTheory Topology
open Submission.Lib.PolyhedralRegions Submission.Lib.AffineArrangement
open scoped Topology

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

/-- A weak inequality for a continuous finite affine scalar function is a
union of closed cells for one finite arrangement and all its refinements. -/
theorem cuts_of_nonnegative_selector {f : R3 → ℝ} (cf : Continuous f) (form : AffineFormulasOn f univ) :
    HasCutPlanes {x | 0 ≤ f x} := by
  classical
  obtain ⟨F,form⟩ := form
  let tests := (F ×ˢ F).image (fun p => p.1-p.2)
  refine ⟨F ∪ tests,fun T cover x hx y hy => ?_⟩
  have comparisons (A : R3 →ᵃ[ℝ] ℝ) (ha : A ∈ F) (B : R3 →ᵃ[ℝ] ℝ) (hb : B ∈ F)
      (z : R3) (hz : z ∈ Cc T x) : A x = B x ↔ A z = B z := by
    have test : A-B ∈ T.forms := cover (Finset.mem_union_right F
      (Finset.mem_image_of_mem _ (Finset.mk_mem_product ha hb)))
    have h := zero_on_cell test hz
    change A x-B x = 0 ↔ A z-B z = 0 at h
    simpa only [sub_eq_zero] using h
  obtain ⟨A,ha,eq⟩ := fixed_formula_on_connected_set F (open_cell_convex T x).isPreconnected f cf.continuousOn
    (fun z _ => form z trivial) (self_mem_Cc x) comparisons
  have closed : EqOn f A (Dc T x) := eq.of_subset_closure cf.continuousOn
    A.continuous_of_finiteDimensional.continuousOn (Cc_subset_Dc x) (cell_subset_closure_open T x)
  change 0 ≤ f y
  change 0 ≤ f x at hx
  rw [closed hy]
  exact hy A (cover (Finset.mem_union_left tests ha)) (eq (self_mem_Cc x) ▸ hx)

/-- Finite affine equations and weak inequalities in a Euclidean chart
can represent a surface germ and a transverse boundary simultaneously. -/
theorem cuts_of_complex_selector {q : R3 → ℂ} (cq : Continuous q) (form : AffineFormulasOn q univ) :
    HasCutPlanes {x | (q x).re = 0} ∧ HasCutPlanes {x | (q x).re = 0 ∧ (q x).im ≤ 0} ∧
      HasCutPlanes {x | q x = 0} := by
  classical
  have scalar (A : ℂ →L[ℝ] ℝ) : HasCutPlanes {x | 0 ≤ A (q x)} := by
    apply cuts_of_nonnegative_selector (A.continuous.comp cq)
    obtain ⟨F,hF⟩ := form
    refine ⟨F.image (A.toLinearMap.toAffineMap.comp ·),fun x hx => ?_⟩
    obtain ⟨B,hB,e⟩ := hF x hx
    exact ⟨_,Finset.mem_image_of_mem _ hB,congrArg A e⟩
  have realGE := scalar Complex.reCLM
  have realLE := scalar (-Complex.reCLM)
  have imagLE := scalar (-Complex.imCLM)
  have hz : {x | 0 ≤ (q x).re} ∩ {x | 0 ≤ -(q x).re} = {x | (q x).re = 0} := by
    ext x
    simp only [mem_inter_iff,mem_ofPred_eq,neg_nonneg,le_antisymm_iff]
    tauto
  have face : HasCutPlanes {x | (q x).re = 0} := hz ▸ cuts_intersection realGE realLE
  have half : HasCutPlanes ({x | (q x).re = 0} ∩ {x | (q x).im ≤ 0}) :=
    cuts_intersection face (by simpa only [neg_apply,Complex.imCLM_apply,neg_nonneg] using imagLE)
  refine ⟨face,half,?_⟩
  have eq : ({x | (q x).re = 0} ∩ {x | (q x).im ≤ 0}) ∩ {x | 0 ≤ (q x).im} = {x | q x = 0} := by
    ext x
    change ((q x).re = 0 ∧ (q x).im ≤ 0) ∧ 0 ≤ (q x).im ↔ q x = 0
    constructor
    · rintro ⟨⟨hr,hi⟩,hj⟩
      exact Complex.ext hr (le_antisymm hi hj)
    · intro h
      simp [h]
  exact eq ▸ cuts_intersection half (scalar Complex.imCLM)

/-- A compact set that is cut out by finitely many planes in a neighborhood
of each of its points admits one global finite system of cutting planes. -/
theorem cuts_of_compact_germs {D : Set R3} (cd : IsCompact D)
    (germ : ∀ x ∈ D, ∃ S : Set R3, HasCutPlanes S ∧ ∀ᶠ y in 𝓝 x, y ∈ D ↔ y ∈ S) :
    HasCutPlanes D := by
  classical
  choose S cuts hS using (fun x : D => germ x x.2)
  have patches (x : D) : ∃ (V : Finset R3), x.val ∈ interior (convexHull ℝ (V : Set R3)) ∧
      ∀ y ∈ convexHull ℝ (V : Set R3), y ∈ D ↔ y ∈ S x := by
    obtain ⟨b,hx,ib⟩ := exists_mem_interior_convexHull_affineBasis (hS x)
    refine ⟨(finite_range b).toFinset,?_,?_⟩ <;> simpa only [Set.Finite.coe_toFinset] using ‹_›
  choose V inside valid using patches
  let H (x : D) := convexHull ℝ (V x : Set R3)
  obtain ⟨T,hT⟩ := cd.elim_finite_subcover (fun x => interior (H x)) (fun _ => isOpen_interior)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,inside ⟨x,hx⟩⟩)
  let A (i : T) := H i.val ∩ S i.val
  have eq : D = ⋃ i : T, A i := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,hi⟩ := mem_iUnion₂.mp (hT hx)
      exact mem_iUnion.mpr ⟨⟨y,hy⟩,interior_subset hi,(valid y x (interior_subset hi)).mp hx⟩
    · intro hx
      obtain ⟨y,hy⟩ := mem_iUnion.mp hx
      exact (valid y.val x hy.1).mpr hy.2
  rw [eq]
  exact HasCutPlanes.iUnion A (fun i => cuts_intersection (cuts_convexHull (V i.val)) (cuts i.val))

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
