-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/External/CanonicalTopology/Topology/Homotopy/PlaneTriangle.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homotopy/TriangleEdges.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homotopy/TriangleBoundaryQuotient.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homotopy/TrianglePathBoundary.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homotopy/TriangleFaces.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homology/TriangleFilling.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homology/PathCones.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Path
import Submission.DG.External.CanonicalTopology.Topology.Homotopy.ConvexPlaneExtension
import Submission.DG.External.CanonicalTopology.Topology.Homology.PathEvaluation

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homotopy/PlaneTriangle.lean ======
section


/-! # The original barycentric triangle as a planar convex body -/

noncomputable section

open Set Function
open scoped Topology

namespace DifferentialGeometry.Topology

/-- The planar triangle with vertices 0, 1 and i. -/
def planeTriangle : Set ℂ := {z | 0 ≤ z.re ∧ 0 ≤ z.im ∧ z.re + z.im ≤ 1}

/-- The actual triangle is closed. -/
theorem isClosed_planeTriangle : IsClosed planeTriangle :=
  (isClosed_le continuous_const Complex.continuous_re).inter
    ((isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_le (Complex.continuous_re.add Complex.continuous_im) continuous_const))

/-- The actual triangle is convex over the reals. -/
theorem convex_planeTriangle : Convex ℝ planeTriangle := by
  intro z hz w hw a b ha hb hab
  change 0 ≤ (a • z + b • w).re ∧ 0 ≤ (a • z + b • w).im ∧
    (a • z + b • w).re + (a • z + b • w).im ≤ 1
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  exact ⟨add_nonneg (mul_nonneg ha hz.1) (mul_nonneg hb hw.1),
    add_nonneg (mul_nonneg ha hz.2.1) (mul_nonneg hb hw.2.1), by
      nlinarith [mul_nonneg ha (sub_nonneg.mpr hz.2.2),
        mul_nonneg hb (sub_nonneg.mpr hw.2.2)]⟩

/-- The same triangle is bounded in the original complex norm. -/
theorem isBounded_planeTriangle : Bornology.IsBounded planeTriangle := by
  apply (Metric.isBounded_closedBall : Bornology.IsBounded (Metric.closedBall (0 : ℂ) 1)).subset
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (Complex.norm_le_abs_re_add_abs_im z).trans (by
    simpa only [abs_of_nonneg hz.1, abs_of_nonneg hz.2.1] using hz.2.2)

/-- Its interior contains the original barycenter. -/
theorem planeTriangle_interior_nonempty : (interior planeTriangle).Nonempty := by
  let U : Set ℂ := {z | 0 < z.re ∧ 0 < z.im ∧ z.re + z.im < 1}
  have hU : IsOpen U := by
    simp only [U, Set.ofPred_and]
    exact (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt (Complex.continuous_re.add Complex.continuous_im) continuous_const))
  have hsub : U ⊆ planeTriangle := fun _ h => ⟨h.1.le, h.2.1.le, h.2.2.le⟩
  let z : ℂ := ⟨1 / 3, 1 / 3⟩
  have hz : z ∈ U := by norm_num [U, z]
  exact ⟨z, mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hU.mem_nhds hz) hsub)⟩

/-- Every frontier point lies on one of the original three straight edges. -/
theorem planeTriangle_frontier_edges {z : ℂ} (hz : z ∈ frontier planeTriangle) :
    z.re = 0 ∨ z.im = 0 ∨ z.re + z.im = 1 := by
  change z ∈ frontier ({z : ℂ | 0 ≤ z.re} ∩ ({z : ℂ | 0 ≤ z.im} ∩
    {z : ℂ | z.re + z.im ≤ 1})) at hz
  rcases frontier_inter_subset _ _ hz with h | h
  · exact Or.inl (frontier_le_subset_eq continuous_const Complex.continuous_re h.1).symm
  · rcases frontier_inter_subset _ _ h.2 with hi | hs
    · exact Or.inr (Or.inl (frontier_le_subset_eq continuous_const Complex.continuous_im hi.1).symm)
    · exact Or.inr (Or.inr (frontier_le_subset_eq
        (Complex.continuous_re.add Complex.continuous_im) continuous_const hs.2))

/-- The original barycentric 2-simplex and the actual planar triangle are
homeomorphic by the affine coordinates z = t1 + i t2. -/
def simplexTriangleHomeomorph : Convexity.StdSimplex ℝ (Fin 3) ≃ₜ planeTriangle where
  toFun t := ⟨⟨t.weights 1, t.weights 2⟩, t.weights_nonneg 1, t.weights_nonneg 2, by
    change t.weights 1 + t.weights 2 ≤ 1
    have ht := t.total_of_fintype
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at ht
    change t.weights 0 + (t.weights 1 + t.weights 2) = 1 at ht
    linarith [t.weights_nonneg 0]⟩
  invFun z :=
    { weights := Finsupp.equivFunOnFinite.symm ![1 - z.val.re - z.val.im, z.val.re, z.val.im]
      nonneg := by
        intro i
        fin_cases i
        · change 0 ≤ 1 - z.val.re - z.val.im
          linarith [z.property.2.2]
        · exact z.property.1
        · exact z.property.2.1
      total := by
        rw [Finsupp.sum_fintype _ _ (by simp)]
        change ∑ i : Fin 3, (![1 - z.val.re - z.val.im, z.val.re, z.val.im] i) = 1
        simp [Fin.sum_univ_succ] }
  left_inv t := by
    ext i
    fin_cases i
    · change 1 - t.weights 1 - t.weights 2 = t.weights 0
      have ht := t.total_of_fintype
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at ht
      change t.weights 0 + (t.weights 1 + t.weights 2) = 1 at ht
      linarith
    · rfl
    · rfl
  right_inv z := by rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hc : Continuous (fun t : Convexity.StdSimplex ℝ (Fin 3) =>
        (t.weights 1 : ℂ) + (t.weights 2 : ℂ) * Complex.I) :=
      (Complex.continuous_ofReal.comp
        (Convexity.StdSimplex.continuous_weights_apply ℝ 1)).add
        ((Complex.continuous_ofReal.comp
          (Convexity.StdSimplex.continuous_weights_apply ℝ 2)).mul continuous_const)
    apply hc.congr
    intro t
    apply Complex.ext <;> simp
  continuous_invFun := by
    rw [(Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 3)).continuous_iff]
    apply continuous_pi
    intro i
    change Continuous (fun z : planeTriangle =>
      ![1 - z.val.re - z.val.im, z.val.re, z.val.im] i)
    fin_cases i <;> dsimp <;> fun_prop

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homotopy/PlaneTriangle.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homotopy/TriangleEdges.lean ======
section


/-! # The actual three edges of the original planar triangle -/

noncomputable section

open Set Function
open scoped Topology

namespace DifferentialGeometry.Topology

/-- A point in the triangle is on its frontier precisely when one of its
three affine defining inequalities is an equality. -/
theorem planeTriangle_mem_frontier_iff (z : ℂ) :
    z ∈ frontier planeTriangle ↔ z ∈ planeTriangle ∧
      (z.re = 0 ∨ z.im = 0 ∨ z.re + z.im = 1) := by
  constructor
  · intro hz
    exact ⟨isClosed_planeTriangle.frontier_subset hz, planeTriangle_frontier_edges hz⟩
  · rintro ⟨hz, he⟩
    rw [frontier, isClosed_planeTriangle.closure_eq]
    refine ⟨hz, ?_⟩
    intro hi
    rcases he with hr | hi0 | hsum
    · have ho : IsOpenMap Complex.re := Complex.reLm.isOpenMap_of_finiteDimensional
        (fun r => ⟨(r : ℂ), by simp⟩)
      have hm : z ∈ interior (Complex.re ⁻¹' Ici 0) := interior_mono (s := planeTriangle) (fun _ h => h.1) hi
      have hc := ho.interior_preimage_subset_preimage_interior hm
      simp only [mem_preimage, interior_Ici, mem_Ioi, hr, lt_self_iff_false] at hc
    · have ho : IsOpenMap Complex.im := Complex.imLm.isOpenMap_of_finiteDimensional
        (fun r => ⟨(r : ℂ) * Complex.I, by simp⟩)
      have hm : z ∈ interior (Complex.im ⁻¹' Ici 0) := interior_mono (s := planeTriangle) (fun _ h => h.2.1) hi
      have hc := ho.interior_preimage_subset_preimage_interior hm
      simp only [mem_preimage, interior_Ici, mem_Ioi, hi0, lt_self_iff_false] at hc
    · have ho : IsOpenMap (fun z : ℂ => z.re + z.im) :=
        (Complex.reLm + Complex.imLm).isOpenMap_of_finiteDimensional
          (fun r => ⟨(r : ℂ), by simp⟩)
      have hm : z ∈ interior ((fun z : ℂ => z.re + z.im) ⁻¹' Iic 1) :=
        interior_mono (s := planeTriangle) (fun _ h => h.2.2) hi
      have hc := ho.interior_preimage_subset_preimage_interior hm
      simp only [mem_preimage, interior_Iic, mem_Iio, hsum, lt_self_iff_false] at hc

/-- The edge coordinates are ordered by their missing barycentric vertex:
edge 12, edge 02, and edge 01. -/
def planeTriangleEdgeValue (i : Fin 3) (s : unitInterval) : ℂ :=
  ![((1 - s.val : ℝ) : ℂ) + (s.val : ℂ) * Complex.I,
    (s.val : ℂ) * Complex.I, (s.val : ℂ)] i

/-- Each original edge parametrization lies on the same actual frontier. -/
theorem planeTriangleEdgeValue_mem (i : Fin 3) (s : unitInterval) :
    planeTriangleEdgeValue i s ∈ frontier planeTriangle := by
  rw [planeTriangle_mem_frontier_iff]
  fin_cases i
  · simpa [planeTriangleEdgeValue, planeTriangle] using And.intro s.property.2 s.property.1
  · simpa [planeTriangleEdgeValue, planeTriangle] using And.intro s.property.1 s.property.2
  · simpa [planeTriangleEdgeValue, planeTriangle] using And.intro s.property.1 s.property.2

/-- The actual closed-interval parametrizations of the three edges. -/
def planeTriangleEdge (i : Fin 3) : C(unitInterval, frontier planeTriangle) :=
  ⟨fun s => ⟨planeTriangleEdgeValue i s, planeTriangleEdgeValue_mem i s⟩, by
    apply Continuous.subtype_mk
    fin_cases i
    · exact (Complex.continuous_ofReal.comp (continuous_const.sub continuous_subtype_val)).add
        ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const)
    · exact (Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const
    · exact Complex.continuous_ofReal.comp continuous_subtype_val⟩

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homotopy/TriangleEdges.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homotopy/TriangleBoundaryQuotient.lean ======
section


/-! # The actual triangle frontier as a quotient of its three ordered edges -/

noncomputable section

open Set Function ContinuousMap
open scoped Topology

namespace DifferentialGeometry.Topology

/-- Glue the same three original closed intervals along their actual vertices. -/
def triangleBoundaryProjection : C(Fin 3 × unitInterval, frontier planeTriangle) :=
  (⟨planeTriangleEdge, continuous_of_discreteTopology⟩ : C(Fin 3, C(unitInterval, frontier planeTriangle))).uncurry

/-- The quotient formula is exactly the chosen ordered edge parametrization. -/
theorem triangleBoundaryProjection_apply (i : Fin 3) (s : unitInterval) :
    (triangleBoundaryProjection (i, s)).val = planeTriangleEdgeValue i s := rfl

/-- Every original frontier point lies on one of the original parametrized edges. -/
theorem triangleBoundaryProjection_surjective : Surjective triangleBoundaryProjection := by
  intro z
  have hz := isClosed_planeTriangle.frontier_subset z.property
  have him : z.val.im ≤ 1 := by linarith [hz.1, hz.2.2]
  have hre : z.val.re ≤ 1 := by linarith [hz.2.1, hz.2.2]
  rcases planeTriangle_frontier_edges z.property with hr | hi | hs
  · refine ⟨(1, ⟨z.val.im, hz.2.1, him⟩), ?_⟩
    apply Subtype.ext
    change planeTriangleEdgeValue 1 _ = z.val
    apply Complex.ext
    · simpa [planeTriangleEdgeValue] using hr.symm
    · simp [planeTriangleEdgeValue]
  · refine ⟨(2, ⟨z.val.re, hz.1, hre⟩), ?_⟩
    apply Subtype.ext
    change planeTriangleEdgeValue 2 _ = z.val
    apply Complex.ext
    · simp [planeTriangleEdgeValue]
    · simpa [planeTriangleEdgeValue] using hi.symm
  · refine ⟨(0, ⟨z.val.im, hz.2.1, him⟩), ?_⟩
    apply Subtype.ext
    change planeTriangleEdgeValue 0 _ = z.val
    apply Complex.ext
    · simpa [planeTriangleEdgeValue] using (show 1 - z.val.im = z.val.re by linarith)
    · simp [planeTriangleEdgeValue]

/-- This actual compact-domain continuous surjection is a quotient map. -/
theorem triangleBoundaryProjection_isQuotientMap :
    _root_.Topology.IsQuotientMap triangleBoundaryProjection :=
  .of_surjective_continuous triangleBoundaryProjection_surjective triangleBoundaryProjection.continuous

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homotopy/TriangleBoundaryQuotient.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homotopy/TrianglePathBoundary.lean ======
section


/-! # Gluing the same three prescribed paths on the actual triangle frontier -/

noncomputable section

open Set Function ContinuousMap
open scoped Topology

namespace DifferentialGeometry.Topology

variable {Q : Type*} [TopologicalSpace Q] {a b c : Q}

/-- The original three paths on the ordered disjoint union of intervals. -/
def triangleBoundaryPaths (p : Path a b) (q : Path b c) (r : Path a c) :
    C(Fin 3 × unitInterval, Q) :=
  (⟨![q.toContinuousMap, r.toContinuousMap, p.toContinuousMap], continuous_of_discreteTopology⟩ :
    C(Fin 3, C(unitInterval, Q))).uncurry

/-- The same paths agree whenever two original edge parameters represent
the same actual boundary point. All nine edge pairs are checked. -/
theorem triangleBoundaryPaths_fiber (p : Path a b) (q : Path b c) (r : Path a c)
    {z w : Fin 3 × unitInterval} (h : triangleBoundaryProjection z = triangleBoundaryProjection w) :
    triangleBoundaryPaths p q r z = triangleBoundaryPaths p q r w := by
  rcases z with ⟨i, s⟩
  rcases w with ⟨j, t⟩
  have he : planeTriangleEdgeValue i s = planeTriangleEdgeValue j t := congrArg Subtype.val h
  have hre := congrArg Complex.re he
  have him := congrArg Complex.im he
  fin_cases i <;> fin_cases j <;> norm_num [planeTriangleEdgeValue] at hre him
  · change q s = q t
    exact congrArg q (Subtype.ext him)
  · change q s = r t
    have hs : s = 1 := Subtype.ext (by change (s : ℝ) = 1; linarith only [hre, him])
    have ht : t = 1 := Subtype.ext (by change (t : ℝ) = 1; simp only [hs] at hre him; linarith only [hre, him])
    simp [hs, ht]
  · change q s = p t
    have hs : s = 0 := him
    have hsR : (s : ℝ) = 0 := congrArg Subtype.val hs
    have ht : t = 1 := Subtype.ext (by change (t : ℝ) = 1; linarith only [hre, hsR])
    simp [hs, ht]
  · change r s = q t
    have hs : s = 1 := Subtype.ext (by change (s : ℝ) = 1; linarith only [hre, him])
    have ht : t = 1 := Subtype.ext (by change (t : ℝ) = 1; simp only [hs] at hre him; linarith only [hre, him])
    simp [hs, ht]
  · change r s = r t
    exact congrArg r (Subtype.ext him)
  · change r s = p t
    have hs : s = 0 := by assumption
    have ht : t = 0 := Subtype.ext (by change (t : ℝ) = 0; linarith)
    simp [hs, ht]
  · change p s = q t
    have hs : s = 1 := Subtype.ext (by change (s : ℝ) = 1; linarith only [hre, him])
    have ht : t = 0 := Subtype.ext (by change (t : ℝ) = 0; linarith)
    simp [hs, ht]
  · change p s = r t
    have hs : s = 0 := by assumption
    have ht : t = 0 := Subtype.ext (by change (t : ℝ) = 0; linarith)
    simp [hs, ht]
  · change p s = p t
    exact congrArg p (Subtype.ext hre)

/-- The single boundary map obtained from those original paths. -/
def triangleBoundaryMap (p : Path a b) (q : Path b c) (r : Path a c) :
    C(frontier planeTriangle, Q) := by
  let j := Function.surjInv triangleBoundaryProjection_surjective
  let F : frontier planeTriangle → Q := fun z => triangleBoundaryPaths p q r (j z)
  have he : F ∘ triangleBoundaryProjection = triangleBoundaryPaths p q r := by
    funext z
    exact triangleBoundaryPaths_fiber p q r
      (Function.surjInv_eq triangleBoundaryProjection_surjective (triangleBoundaryProjection z))
  exact ⟨F, triangleBoundaryProjection_isQuotientMap.continuous_iff.mpr
    (he.symm ▸ (triangleBoundaryPaths p q r).continuous)⟩

/-- Descent preserves all the original edge values exactly. -/
theorem triangleBoundaryMap_edge (p : Path a b) (q : Path b c) (r : Path a c)
    (i : Fin 3) (s : unitInterval) :
    triangleBoundaryMap p q r (planeTriangleEdge i s) = triangleBoundaryPaths p q r (i, s) :=
  triangleBoundaryPaths_fiber p q r
    (Function.surjInv_eq triangleBoundaryProjection_surjective (triangleBoundaryProjection (i, s)))

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homotopy/TrianglePathBoundary.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homotopy/TriangleFaces.lean ======
section


/-! # Exact ordered barycentric faces of the original planar triangle -/

noncomputable section

open Set Function
open scoped Topology

namespace DifferentialGeometry.Topology

/-- The ordered face maps have the same interval parameter as the original
three planar edges, including all their endpoints. -/
theorem simplexTriangleHomeomorph_face (i : Fin 3) (t : Convexity.StdSimplex ℝ (Fin 2)) :
    (simplexTriangleHomeomorph (Convexity.StdSimplex.map i.succAbove t)).val =
      planeTriangleEdgeValue i (Convexity.StdSimplex.homeomorphI t) := by
  have ht := t.total_fin_two
  change (⟨(t.weights.mapDomain i.succAbove) 1,
    (t.weights.mapDomain i.succAbove) 2⟩ : ℂ) =
      planeTriangleEdgeValue i ⟨t.weights 1, _⟩
  simp only [Finsupp.mapDomain_fintype, Fin.sum_univ_two,
    Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
  fin_cases i <;> apply Complex.ext <;>
    simp [planeTriangleEdgeValue, Fin.succAbove]
  linarith

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homotopy/TriangleFaces.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/TriangleFilling.lean ======
section


/-! # Actual singular triangle fillings from simple connectivity -/

noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set
open scoped Simplicial Topology

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X] {a b c : X}

/-- Three prescribed paths with compatible endpoints are the exact ordered
faces of one actual singular triangle. No reparametrization or homotopic
replacement of any of the three paths occurs. -/
theorem exists_integralPathTriangle (p : Path a b) (q : Path b c) (r : Path a c) :
    ∃ σ : integralSingularSimplex 2 X,
      ∀ i : Fin 3, (TopCat.toSSet.obj (TopCat.of X)).δ i σ =
        ![integralPathSimplex q, integralPathSimplex r, integralPathSimplex p] i := by
  obtain ⟨F, hF⟩ := exists_convex_plane_boundary_extension convex_planeTriangle
    isClosed_planeTriangle isBounded_planeTriangle planeTriangle_interior_nonempty
      (triangleBoundaryMap p q r)
  let σ : integralSingularSimplex 2 X := (integralSingularSimplexEquiv 2 X).symm
    (F.comp ⟨simplexTriangleHomeomorph, simplexTriangleHomeomorph.continuous⟩)
  have hf (i : Fin 3) (t : Convexity.StdSimplex ℝ (Fin 2)) :
      integralSingularSimplexEquiv 1 X ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) t =
        triangleBoundaryPaths p q r (i, Convexity.StdSimplex.homeomorphI t) := by
    change (TopCat.of X).toSSetObjEquiv _ ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) t = _
    rw [TopCat.toSSetObjEquiv_δ_apply]
    change integralSingularSimplexEquiv 2 X ((integralSingularSimplexEquiv 2 X).symm
      (F.comp ⟨simplexTriangleHomeomorph, simplexTriangleHomeomorph.continuous⟩))
        (Convexity.StdSimplex.map i.succAbove t) = _
    rw [Equiv.apply_symm_apply]
    change F (simplexTriangleHomeomorph (Convexity.StdSimplex.map i.succAbove t)) = _
    let z := planeTriangleEdge i (Convexity.StdSimplex.homeomorphI t)
    have he : simplexTriangleHomeomorph (Convexity.StdSimplex.map i.succAbove t) =
        (⟨z.val, isClosed_planeTriangle.frontier_subset z.property⟩ : planeTriangle) :=
      Subtype.ext (simplexTriangleHomeomorph_face i t)
    rw [he]
    exact (hF z).trans (triangleBoundaryMap_edge p q r i (Convexity.StdSimplex.homeomorphI t))
  refine ⟨σ, fun i => (integralSingularSimplexEquiv 1 X).injective ?_⟩
  apply ContinuousMap.ext
  intro t
  rw [hf]
  fin_cases i <;> exact (integralPathSimplex_apply _ t).symm

/-- The same triangle gives the original signed singular boundary q - r + p. -/
theorem exists_integralPathTriangle_boundary (p : Path a b) (q : Path b c) (r : Path a c) :
    ∃ σ : integralSingularSimplex 2 X,
      (integralSingularChains X).d 2 1 (integralSimplexChain 2 σ) =
        integralPathChain q - integralPathChain r + integralPathChain p := by
  obtain ⟨σ, hσ⟩ := exists_integralPathTriangle p q r
  refine ⟨σ, ?_⟩
  rw [integralSimplexChain_boundary_two, hσ 0, hσ 1, hσ 2]
  rfl

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/TriangleFilling.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/PathCones.lean ======
section


/-! # Path cones in the actual original integral singular complex -/

noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Module
open scoped Simplicial Topology

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]

/-- Extend the actual chosen paths from a to vertices linearly on the
original singular degree-zero basis. -/
def integralSingularConeZero (a : X) :
    (integralSingularChains X).X 0 →ₗ[ℤ] (integralSingularChains X).X 1 :=
  (integralSingularChainBasis 0 X).constr (M' := (integralSingularChains X).X 1) ℕ (fun σ =>
    integralPathChain (PathConnectedSpace.somePath a (TopCat.toSSetObj₀Equiv σ)))

/-- On each original vertex this is its same chosen path chain. -/
theorem integralSingularConeZero_simplex (a : X) (σ : integralSingularSimplex 0 X) :
    integralSingularConeZero a (integralSimplexChain 0 σ) =
      integralPathChain (PathConnectedSpace.somePath a (TopCat.toSSetObj₀Equiv σ)) := by
  rw [← integralSingularChainBasis_apply]
  exact (integralSingularChainBasis 0 X).constr_basis ℕ _ σ

/-- A selected actual triangle fills the original singular edge together
with its two original chosen vertex paths. -/
def integralSingularConeTriangle (a : X) (σ : integralSingularSimplex 1 X) :
    integralSingularSimplex 2 X :=
  (exists_integralPathTriangle (PathConnectedSpace.somePath a _)
    (integralSimplexPath σ) (PathConnectedSpace.somePath a _)).choose

/-- This selected triangle has the exact original signed boundary. -/
theorem integralSingularConeTriangle_boundary (a : X) (σ : integralSingularSimplex 1 X) :
    (integralSingularChains X).d 2 1 (integralSimplexChain 2 (integralSingularConeTriangle a σ)) =
      integralSimplexChain 1 σ -
        integralSingularConeZero a (integralSimplexChain 0
          ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ)) +
        integralSingularConeZero a (integralSimplexChain 0
          ((TopCat.toSSet.obj (TopCat.of X)).δ 1 σ)) := by
  have h (i : Fin 3) :
      (TopCat.toSSet.obj (TopCat.of X)).δ i (integralSingularConeTriangle a σ) =
        ![integralPathSimplex (integralSimplexPath σ),
          integralPathSimplex (PathConnectedSpace.somePath a
            (TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ))),
          integralPathSimplex (PathConnectedSpace.somePath a
            (TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj (TopCat.of X)).δ 1 σ)))] i :=
    (exists_integralPathTriangle (PathConnectedSpace.somePath a _)
      (integralSimplexPath σ) (PathConnectedSpace.somePath a _)).choose_spec i
  rw [integralSimplexChain_boundary_two, h 0, h 1, h 2]
  change integralPathChain (integralSimplexPath σ) -
      integralPathChain (PathConnectedSpace.somePath a _) +
      integralPathChain (PathConnectedSpace.somePath a _) = _
  rw [integralPathChain_simplexPath, integralSingularConeZero_simplex,
    integralSingularConeZero_simplex]

/-- Extend those same actual triangles linearly on the original edge basis. -/
def integralSingularConeOne (a : X) :
    (integralSingularChains X).X 1 →ₗ[ℤ] (integralSingularChains X).X 2 :=
  (integralSingularChainBasis 1 X).constr (M' := (integralSingularChains X).X 2) ℕ (fun σ =>
    integralSimplexChain 2 (integralSingularConeTriangle a σ))

/-- No replacement of an original basis edge occurs in linear extension. -/
theorem integralSingularConeOne_simplex (a : X) (σ : integralSingularSimplex 1 X) :
    integralSingularConeOne a (integralSimplexChain 1 σ) =
      integralSimplexChain 2 (integralSingularConeTriangle a σ) := by
  rw [← integralSingularChainBasis_apply]
  exact (integralSingularChainBasis 1 X).constr_basis ℕ _ σ

/-- The actual degree-one cone equation, for the original singular
boundary operators and original integral chain groups. -/
theorem integralSingularConeOne_equation (a : X) :
    ((integralSingularChains X).d 2 1).hom.comp (integralSingularConeOne a) =
      LinearMap.id - (integralSingularConeZero a).comp ((integralSingularChains X).d 1 0).hom := by
  apply (integralSingularChainBasis 1 X).ext
  intro σ
  rw [integralSingularChainBasis_apply]
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    integralSingularConeOne_simplex, integralSingularConeTriangle_boundary,
    integralSimplexChain_boundary_one, map_sub]
  abel

/-- Every actual singular 1-cycle is bounded by the same constructed cone. -/
theorem integralSingularConeOne_bounds (a : X) (c : (integralSingularChains X).X 1)
    (hc : (integralSingularChains X).d 1 0 c = 0) :
    (integralSingularChains X).d 2 1 (integralSingularConeOne a c) = c := by
  have h := LinearMap.congr_fun (integralSingularConeOne_equation a) c
  simpa only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    hc, map_zero, sub_zero] using h

/-- First integral singular homology vanishes for every simply connected
space, proved by actual triangle fillings of its original chains. -/
theorem integralSingularHomology_one_subsingleton :
    Subsingleton (integralSingularHomology 1 X) := by
  apply (integralSingularHomology_vanishing_iff 0 X).mpr
  intro c hc
  let a : X := Classical.choice (inferInstance : Nonempty X)
  exact ⟨integralSingularConeOne a c, integralSingularConeOne_bounds a c hc⟩

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/PathCones.lean ======
