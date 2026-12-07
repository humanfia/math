-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SubdivisionHomotopyNaturality.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SingularSubdivision.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homology/UniversalSubdivisionFaces.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.External.CanonicalTopology.Topology.Homology.CarrierRestriction
import Submission.DG.External.CanonicalTopology.Topology.Homology.SimplexPushFaces

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SubdivisionHomotopyNaturality.lean ======
section


/-! # Naturality of the same affine subdivision homotopy -/

noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module

universe u

namespace DifferentialGeometry.Topology

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The SAME constructed homotopy commutes with original continuous-linear
chain maps, including all ordered face maps and degenerate image simplices. -/
theorem affineSubdivisionHomotopy_linear (n : ℕ) (f : E →L[ℝ] F)
    {A : Set E} (hA : Convex ℝ A)
    {c : (integralSingularChains E).X n} (hc : c ∈ affineSingularChainsIn n A) :
    (integralSingularChainMap ⟨f, f.continuous⟩).f (n + 1) (affineSubdivisionHomotopy n c) =
      affineSubdivisionHomotopy n ((integralSingularChainMap ⟨f, f.continuous⟩).f n c) := by
  induction n with
  | zero => simp only [affineSubdivisionHomotopy_zero, map_zero]
  | succ n ih =>
    let D := ((integralSingularChainMap ⟨f, f.continuous⟩).f (n + 2)).hom.comp
      (affineSubdivisionHomotopy (n + 1)) - (affineSubdivisionHomotopy (n + 1)).comp
        ((integralSingularChainMap ⟨f, f.continuous⟩).f (n + 1)).hom
    have h : affineSingularChainsIn (n + 1) A ≤ LinearMap.ker D := by
      apply Submodule.span_le.mpr
      rintro _ ⟨v, hv, rfl⟩
      change D (affineSingularChain (n + 1) v) = 0
      apply sub_eq_zero.mpr
      have hgen := affineSingularChain_mem (n + 1) A v hv
      have hδ := affineSingularChainsIn_boundary n A hgen
      have hb := Submodule.sub_mem (affineSingularChainsIn (n + 1) A)
        (Submodule.sub_mem _ hgen (affineSingularSubdivision_mem (n + 1) hA hgen))
          (affineSubdivisionHomotopy_mem n hA hδ)
      change (integralSingularChainMap ⟨f, f.continuous⟩).f (n + 2)
        (affineSubdivisionHomotopy (n + 1) (affineSingularChain (n + 1) v)) =
          affineSubdivisionHomotopy (n + 1) ((integralSingularChainMap ⟨f, f.continuous⟩).f (n + 1)
            (affineSingularChain (n + 1) v))
      rw [affineSubdivisionHomotopy_succ, affineSingularCone_linear (n + 1) f _ A hb]
      simp only [map_sub]
      rw [affineSingularSubdivision_linear (n + 1) f hA hgen, ih hδ,
        integralSingularChainMap_boundary, affineSingularChain_linear, affineSimplexBarycenter_linear,
        affineSubdivisionHomotopy_succ]
      simp only [map_sub]
    exact sub_eq_zero.mp (h hc)

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SubdivisionHomotopyNaturality.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SingularSubdivision.lean ======
section


/-! # Subdivision and its same homotopy on all original singular chains -/

noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module

universe u

namespace DifferentialGeometry.Topology

/-- The original universal affine subdivision, exactly restricted to its
same lifted simplex body. -/
def universalSimplexSubdivision (n : ℕ) : integralSingularChainsIn n (liftedSimplexBody.{u} n) :=
  ⟨affineSingularSubdivision n (affineSingularChain n (liftedSimplexVertex n)),
    affineSingularChainsIn_le n (convex_liftedSimplexBody n)
      (affineSingularSubdivision_mem n (convex_liftedSimplexBody n) (liftedSimplexChain_mem n))⟩

/-- The SAME universal affine homotopy, carried by the same lifted simplex body. -/
def universalSimplexHomotopy (n : ℕ) : integralSingularChainsIn (n + 1) (liftedSimplexBody.{u} n) :=
  ⟨affineSubdivisionHomotopy n (affineSingularChain n (liftedSimplexVertex n)),
    affineSingularChainsIn_le (n + 1) (convex_liftedSimplexBody n)
      (affineSubdivisionHomotopy_mem n (convex_liftedSimplexBody n) (liftedSimplexChain_mem n))⟩

variable {X : Type u} [TopologicalSpace X]

/-- Subdivision on EVERY original singular simplex, by evaluation of its
same universal subdivided simplex, extended on the original singular basis. -/
def integralSingularSubdivision (n : ℕ) :
    (integralSingularChains X).X n →ₗ[ℤ] (integralSingularChains X).X n :=
  (integralSingularChainBasis n X).constr (M' := (integralSingularChains X).X n) ℕ
    (fun σ => singularSimplexChainPush n n σ (universalSimplexSubdivision n))

/-- Exact evaluation formula on each original coefficient-one singular simplex. -/
theorem integralSingularSubdivision_simplex (n : ℕ) (σ : integralSingularSimplex n X) :
    integralSingularSubdivision n (integralSimplexChain n σ) =
      singularSimplexChainPush n n σ (universalSimplexSubdivision n) := by
  rw [← integralSingularChainBasis_apply]
  exact (integralSingularChainBasis n X).constr_basis ℕ _ σ

/-- The original universal homotopy similarly acts on EVERY original singular simplex. -/
def integralSingularSubdivisionHomotopy (n : ℕ) :
    (integralSingularChains X).X n →ₗ[ℤ] (integralSingularChains X).X (n + 1) :=
  (integralSingularChainBasis n X).constr (M' := (integralSingularChains X).X (n + 1)) ℕ
    (fun σ => singularSimplexChainPush n (n + 1) σ (universalSimplexHomotopy n))

/-- The same homotopy component on each original coefficient-one simplex. -/
theorem integralSingularSubdivisionHomotopy_simplex (n : ℕ) (σ : integralSingularSimplex n X) :
    integralSingularSubdivisionHomotopy n (integralSimplexChain n σ) =
      singularSimplexChainPush n (n + 1) σ (universalSimplexHomotopy n) := by
  rw [← integralSingularChainBasis_apply]
  exact (integralSingularChainBasis n X).constr_basis ℕ _ σ

/-- Subdivision is the original identity in degree zero. -/
theorem integralSingularSubdivision_zero :
    integralSingularSubdivision (X := X) 0 = LinearMap.id := by
  apply (integralSingularChainBasis 0 X).ext
  intro σ
  rw [integralSingularChainBasis_apply, integralSingularSubdivision_simplex]
  exact singularSimplexChainPush_identity 0 σ

/-- The SAME homotopy has zero degree-zero component. -/
theorem integralSingularSubdivisionHomotopy_zero :
    integralSingularSubdivisionHomotopy (X := X) 0 = 0 := by
  apply (integralSingularChainBasis 0 X).ext
  intro σ
  rw [integralSingularChainBasis_apply, integralSingularSubdivisionHomotopy_simplex]
  exact (singularSimplexChainPush 0 1 σ).map_zero

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SingularSubdivision.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/UniversalSubdivisionFaces.lean ======
section


/-! # Exact ordered faces of the universal subdivided simplex chains -/

noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module

universe u

namespace DifferentialGeometry.Topology

/-- The subdivided original affine face is the actual image of the same
universal subdivided lower-dimensional simplex. -/
theorem universalSimplexSubdivision_face (n : ℕ) (i : Fin (n + 2)) :
    affineSingularSubdivision n
      (affineSingularChain n (liftedSimplexVertex.{u} (n + 1) ∘ i.succAbove)) =
      (singularCarrierMap n ⟨liftedSimplexLinearMap n (n + 1) i.succAbove,
        (liftedSimplexLinearMap n (n + 1) i.succAbove).continuous⟩
          (liftedSimplexLinearMap_body n (n + 1) i.succAbove) (universalSimplexSubdivision n)).val := by
  change _ = (integralSingularChainMap
    ⟨liftedSimplexLinearMap n (n + 1) i.succAbove, (liftedSimplexLinearMap n (n + 1) i.succAbove).continuous⟩).f n
      (affineSingularSubdivision n (affineSingularChain n (liftedSimplexVertex.{u} n)))
  rw [affineSingularSubdivision_linear n _ (convex_liftedSimplexBody n) (liftedSimplexChain_mem n),
    affineSingularChain_linear]
  have hv : liftedSimplexLinearMap.{u} n (n + 1) i.succAbove ∘ liftedSimplexVertex n =
      liftedSimplexVertex (n + 1) ∘ i.succAbove :=
    funext (liftedSimplexLinearMap_vertex n (n + 1) i.succAbove)
  rw [hv]

/-- The SAME universal homotopy has the corresponding exact face naturality. -/
theorem universalSimplexHomotopy_face (n : ℕ) (i : Fin (n + 2)) :
    affineSubdivisionHomotopy n
      (affineSingularChain n (liftedSimplexVertex.{u} (n + 1) ∘ i.succAbove)) =
      (singularCarrierMap (n + 1) ⟨liftedSimplexLinearMap n (n + 1) i.succAbove,
        (liftedSimplexLinearMap n (n + 1) i.succAbove).continuous⟩
          (liftedSimplexLinearMap_body n (n + 1) i.succAbove) (universalSimplexHomotopy n)).val := by
  change _ = (integralSingularChainMap
    ⟨liftedSimplexLinearMap n (n + 1) i.succAbove, (liftedSimplexLinearMap n (n + 1) i.succAbove).continuous⟩).f (n + 1)
      (affineSubdivisionHomotopy n (affineSingularChain n (liftedSimplexVertex.{u} n)))
  rw [affineSubdivisionHomotopy_linear n _ (convex_liftedSimplexBody n) (liftedSimplexChain_mem n),
    affineSingularChain_linear]
  have hv : liftedSimplexLinearMap.{u} n (n + 1) i.succAbove ∘ liftedSimplexVertex n =
      liftedSimplexVertex (n + 1) ∘ i.succAbove :=
    funext (liftedSimplexLinearMap_vertex n (n + 1) i.succAbove)
  rw [hv]

/-- The actual boundary of the original universal subdivision is exactly
the signed sum of those original subdivided faces, in the same carrier. -/
theorem universalSimplexSubdivision_boundary (n : ℕ) :
    (⟨(integralSingularChains (liftedSimplexSpace.{u} (n + 1))).d (n + 1) n
        (universalSimplexSubdivision (n + 1)).val,
      integralSingularChainsIn_boundary n _ (universalSimplexSubdivision (n + 1)).property⟩ :
        integralSingularChainsIn n (liftedSimplexBody (n + 1))) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
        singularCarrierMap n ⟨liftedSimplexLinearMap n (n + 1) i.succAbove,
          (liftedSimplexLinearMap n (n + 1) i.succAbove).continuous⟩
            (liftedSimplexLinearMap_body n (n + 1) i.succAbove) (universalSimplexSubdivision n) := by
  apply Subtype.ext
  change (integralSingularChains (liftedSimplexSpace.{u} (n + 1))).d (n + 1) n
    (affineSingularSubdivision (n + 1) (affineSingularChain (n + 1) (liftedSimplexVertex (n + 1)))) =
      (integralSingularChainsIn n (liftedSimplexBody (n + 1))).subtype (∑ i : Fin (n + 2),
        (-1 : ℤ) ^ i.val • singularCarrierMap n
          ⟨liftedSimplexLinearMap n (n + 1) i.succAbove, (liftedSimplexLinearMap n (n + 1) i.succAbove).continuous⟩
            (liftedSimplexLinearMap_body n (n + 1) i.succAbove) (universalSimplexSubdivision n))
  rw [map_sum, affineSingularSubdivision_boundary n (convex_liftedSimplexBody (n + 1))
    (liftedSimplexChain_mem (n + 1)), affineSingularChain_boundary, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul, map_zsmul, universalSimplexSubdivision_face]
  rfl

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/UniversalSubdivisionFaces.lean ======
