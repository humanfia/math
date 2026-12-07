-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/External/CanonicalTopology/Topology/Homology/CarrierMaps.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homology/LiftedSimplex.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homology/LiftedFaces.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SimplexEvaluation.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SimplexPushFaces.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.External.CanonicalTopology.Topology.Homology.CarrierRestriction
import Submission.DG.External.CanonicalTopology.Topology.Homology.RelativeMaps
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Topology.Algebra.Monoid.FunOnFinite

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/CarrierMaps.lean ======
section


/-! # Actual maps of singular-chain carriers and exact restrictions -/

noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module

universe u

namespace DifferentialGeometry.Topology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The original induced chain map carries chains in A to chains in B
whenever the original continuous map takes A into B. -/
theorem integralSingularChainsIn_map (n : ℕ) (f : C(X, Y)) {A : Set X} {B : Set Y}
    (hf : MapsTo f A B) {c : (integralSingularChains X).X n} (hc : c ∈ integralSingularChainsIn n A) :
    (integralSingularChainMap f).f n c ∈ integralSingularChainsIn n B := by
  have h : integralSingularChainsIn n A ≤
      Submodule.comap ((integralSingularChainMap f).f n).hom (integralSingularChainsIn n B) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨σ, hσ, rfl⟩
    change (integralSingularChainMap f).f n (integralSimplexChain n σ) ∈ integralSingularChainsIn n B
    rw [integralSimplexChain_map]
    apply Submodule.subset_span
    refine ⟨integralSingularSimplexMap n f σ, ?_, rfl⟩
    rintro _ ⟨t, rfl⟩
    rw [integralSingularSimplexMap_apply]
    exact hf (hσ ⟨t, rfl⟩)
  exact h hc

/-- The actual induced map restricted to the corresponding original carriers. -/
def singularCarrierMap (n : ℕ) (f : C(X, Y)) {A : Set X} {B : Set Y} (hf : MapsTo f A B) :
    integralSingularChainsIn n A →ₗ[ℤ] integralSingularChainsIn n B :=
  ((integralSingularChainMap f).f n).hom.restrict (fun _ hc => integralSingularChainsIn_map n f hf hc)

/-- Exact restriction commutes with the SAME original map of subspaces. -/
theorem integralSingularChainRestriction_map (n : ℕ) (f : C(X, Y)) {A : Set X} {B : Set Y}
    (hf : MapsTo f A B) (c : integralSingularChainsIn n A) :
    integralSingularChainRestriction n B (singularCarrierMap n f hf c) =
      (integralSingularChainMap (singularPairRestriction f hf)).f n (integralSingularChainRestriction n A c) := by
  apply integralSingularChainInclusion_injective n B
  rw [integralSingularChainRestriction_inclusion]
  have h := congrArg (fun h : integralSingularChains A ⟶ integralSingularChains Y =>
    h.f n (integralSingularChainRestriction n A c)) (integralSingularChainMap_pair_square f hf)
  change (integralSingularChainMap f).f n ((integralSingularChainMap (singularSubspaceInclusion A)).f n
    (integralSingularChainRestriction n A c)) =
      (integralSingularChainMap (singularSubspaceInclusion B)).f n
        ((integralSingularChainMap (singularPairRestriction f hf)).f n
          (integralSingularChainRestriction n A c)) at h
  rw [integralSingularChainRestriction_inclusion] at h
  exact h

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/CarrierMaps.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/LiftedSimplex.lean ======
section


/-! # The actual standard simplex in the singular chain universe -/

noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module

universe u

namespace DifferentialGeometry.Topology

/-- The standard finite coordinate space, lifted only to the target universe. -/
abbrev liftedSimplexSpace (n : ℕ) := ULift.{u} (Fin (n + 1) → ℝ)

/-- The actual barycentric simplex as a convex subset of that lifted space. -/
def liftedSimplexBody (n : ℕ) : Set (liftedSimplexSpace.{u} n) :=
  range (fun t : Convexity.StdSimplex ℝ (Fin (n + 1)) =>
    ULift.up.{u} (t.weights : Fin (n + 1) → ℝ))

/-- Its original ordered vertices, with only the universe lift added. -/
def liftedSimplexVertex (n : ℕ) (i : Fin (n + 1)) : liftedSimplexSpace.{u} n :=
  ULift.up (Pi.single i 1)

/-- The lifted body is convex for the original real scalar action. -/
theorem convex_liftedSimplexBody (n : ℕ) : Convex ℝ (liftedSimplexBody.{u} n) := by
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ a b ha hb hab
  refine ⟨Convexity.convexCombPair a b ha hb hab s t, ?_⟩
  apply ULift.ext
  change (⇑(Convexity.convexCombPair a b ha hb hab s t).weights) =
    a • (⇑s.weights) + b • (⇑t.weights)
  simp only [Convexity.StdSimplex.weights_convexCombPair, Finsupp.coe_add, Finsupp.coe_smul]

/-- Each lifted original vertex belongs to the same lifted body. -/
theorem liftedSimplexVertex_mem (n : ℕ) (i : Fin (n + 1)) :
    liftedSimplexVertex.{u} n i ∈ liftedSimplexBody n := by
  refine ⟨Convexity.StdSimplex.single i, ?_⟩
  apply ULift.ext
  exact Finsupp.single_eq_pi_single i (1 : ℝ)

/-- The actual original standard simplex and this body have exactly the
same points, parameters and topology, modulo the universe lift. -/
def liftedSimplexHomeomorph (n : ℕ) :
    Convexity.StdSimplex ℝ (Fin (n + 1)) ≃ₜ liftedSimplexBody.{u} n :=
  ((Homeomorph.ulift : liftedSimplexSpace.{u} n ≃ₜ (Fin (n + 1) → ℝ)).symm.isEmbedding.comp
    (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1)))).toHomeomorph

/-- The original affine simplex on these vertices is exactly the lifted
identity parametrization of the same standard simplex. -/
theorem affineSimplexMap_liftedSimplexVertex (n : ℕ) (t : Convexity.StdSimplex ℝ (Fin (n + 1))) :
    affineSimplexMap (liftedSimplexVertex.{u} n) t = ULift.up t.weights := by
  apply (ULift.moduleEquiv : liftedSimplexSpace.{u} n ≃ₗ[ℝ] (Fin (n + 1) → ℝ)).injective
  change (ULift.moduleEquiv : liftedSimplexSpace.{u} n ≃ₗ[ℝ] (Fin (n + 1) → ℝ))
    (∑ i, t.weights i • liftedSimplexVertex n i) = t.weights
  rw [map_sum]
  simp only [map_smul]
  funext j
  simp [Finset.sum_apply, liftedSimplexVertex, Pi.single_apply]

/-- The original universal affine simplex chain lies in that same body. -/
theorem liftedSimplexChain_mem (n : ℕ) :
    affineSingularChain n (liftedSimplexVertex.{u} n) ∈ affineSingularChainsIn n (liftedSimplexBody n) :=
  affineSingularChain_mem n _ _ (liftedSimplexVertex_mem n)

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/LiftedSimplex.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/LiftedFaces.lean ======
section


/-! # The same original face maps on lifted simplex bodies -/

noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module

universe u

namespace DifferentialGeometry.Topology

/-- The original barycentric coordinate pushforward as a continuous linear
map on the lifted finite coordinate spaces. -/
def liftedSimplexLinearMap (n m : ℕ) (f : Fin (n + 1) → Fin (m + 1)) :
    liftedSimplexSpace.{u} n →L[ℝ] liftedSimplexSpace.{u} m :=
  (ContinuousLinearEquiv.ulift : liftedSimplexSpace.{u} m ≃L[ℝ] (Fin (m + 1) → ℝ)).symm.toContinuousLinearMap ∘L
    (⟨FunOnFinite.linearMap ℝ ℝ f, FunOnFinite.continuous_linearMap ℝ ℝ f⟩ :
      (Fin (n + 1) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ)) ∘L
        (ContinuousLinearEquiv.ulift : liftedSimplexSpace.{u} n ≃L[ℝ] (Fin (n + 1) → ℝ)).toContinuousLinearMap

/-- Its original vertex action is exactly the specified vertex map. -/
theorem liftedSimplexLinearMap_vertex (n m : ℕ) (f : Fin (n + 1) → Fin (m + 1)) (i : Fin (n + 1)) :
    liftedSimplexLinearMap.{u} n m f (liftedSimplexVertex n i) = liftedSimplexVertex m (f i) := by
  apply ULift.ext
  exact FunOnFinite.linearMap_piSingle ℝ ℝ f i 1

/-- This same map preserves the actual simplex bodies. -/
theorem liftedSimplexLinearMap_body (n m : ℕ) (f : Fin (n + 1) → Fin (m + 1)) :
    MapsTo (liftedSimplexLinearMap.{u} n m f) (liftedSimplexBody n) (liftedSimplexBody m) := by
  rintro _ ⟨t, rfl⟩
  refine ⟨Convexity.StdSimplex.map f t, ?_⟩
  apply ULift.ext
  change (⇑(t.weights.mapDomain f)) =
    Finsupp.equivFunOnFinite (Finsupp.mapDomain f (Finsupp.equivFunOnFinite.symm t.weights))
  rw [Finsupp.equivFunOnFinite_symm_coe]
  rfl

/-- Restriction of the original coordinate map to the original simplex bodies. -/
def liftedSimplexBodyMap (n m : ℕ) (f : Fin (n + 1) → Fin (m + 1)) :
    C(liftedSimplexBody.{u} n, liftedSimplexBody.{u} m) :=
  singularPairRestriction ⟨liftedSimplexLinearMap n m f, (liftedSimplexLinearMap n m f).continuous⟩
    (liftedSimplexLinearMap_body n m f)

/-- Under the exact original homeomorphisms, the body map is the original
barycentric simplex map, including every boundary face. -/
theorem liftedSimplexBodyMap_apply (n m : ℕ) (f : Fin (n + 1) → Fin (m + 1))
    (t : Convexity.StdSimplex ℝ (Fin (n + 1))) :
    liftedSimplexBodyMap.{u} n m f (liftedSimplexHomeomorph.{u} n t) =
      liftedSimplexHomeomorph.{u} m (Convexity.StdSimplex.map f t) := by
  apply Subtype.ext
  apply ULift.ext
  change Finsupp.equivFunOnFinite
      (Finsupp.mapDomain f (Finsupp.equivFunOnFinite.symm t.weights)) =
    (⇑(t.weights.mapDomain f))
  rw [Finsupp.equivFunOnFinite_symm_coe]
  rfl

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/LiftedFaces.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SimplexEvaluation.lean ======
section


/-! # Evaluating universal original chains through the same singular simplex -/

noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module

universe u

namespace DifferentialGeometry.Topology

/-- The original identity simplex with values in its same lifted body. -/
def liftedSimplexIdentity (n : ℕ) : integralSingularSimplex n (liftedSimplexBody.{u} n) :=
  (integralSingularSimplexEquiv n _).symm ⟨liftedSimplexHomeomorph.{u} n,
    (liftedSimplexHomeomorph.{u} n).continuous⟩

/-- Including that identity gives the actual affine simplex on the original vertices. -/
theorem liftedSimplexIdentity_inclusion (n : ℕ) :
    integralSingularSimplexMap n (singularSubspaceInclusion (liftedSimplexBody.{u} n))
      (liftedSimplexIdentity n) = affineSingularSimplex n (liftedSimplexVertex n) := by
  apply (integralSingularSimplexEquiv n _).injective
  rw [integralSingularSimplexMap_apply]
  unfold liftedSimplexIdentity affineSingularSimplex
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  apply ContinuousMap.ext
  intro t
  exact (affineSimplexMap_liftedSimplexVertex n t).symm

/-- Exact restriction of the universal affine identity chain gives that
SAME singular identity chain on the lifted body. -/
theorem liftedSimplexChain_restriction (n : ℕ) :
    integralSingularChainRestriction n (liftedSimplexBody.{u} n)
      ⟨affineSingularChain n (liftedSimplexVertex n),
        affineSingularChainsIn_le n (convex_liftedSimplexBody n) (liftedSimplexChain_mem n)⟩ =
      integralSimplexChain n (liftedSimplexIdentity n) := by
  apply integralSingularChainInclusion_injective n (liftedSimplexBody n)
  rw [integralSingularChainRestriction_inclusion, integralSimplexChain_map, liftedSimplexIdentity_inclusion]
  rfl

variable {X : Type u} [TopologicalSpace X]

/-- Evaluate an original singular simplex on its same lifted barycentric body. -/
def singularSimplexEvaluation (n : ℕ) (σ : integralSingularSimplex n X) :
    C(liftedSimplexBody.{u} n, X) :=
  (integralSingularSimplexEquiv n X σ).comp
    ⟨(liftedSimplexHomeomorph.{u} n).symm, (liftedSimplexHomeomorph.{u} n).symm.continuous⟩

/-- This evaluation sends the original identity simplex to the SAME input
singular simplex, with no replacement or reparametrization. -/
theorem singularSimplexEvaluation_identity (n : ℕ) (σ : integralSingularSimplex n X) :
    integralSingularSimplexMap n (singularSimplexEvaluation n σ) (liftedSimplexIdentity n) = σ := by
  apply (integralSingularSimplexEquiv n X).injective
  rw [integralSingularSimplexMap_apply]
  unfold liftedSimplexIdentity
  rw [Equiv.apply_symm_apply]
  apply ContinuousMap.ext
  intro t
  change integralSingularSimplexEquiv n X σ
    ((liftedSimplexHomeomorph.{u} n).symm (liftedSimplexHomeomorph.{u} n t)) = _
  rw [Homeomorph.symm_apply_apply]

/-- Push an original chain carried by the lifted simplex through the SAME
original singular simplex, by exact restriction and its actual induced map. -/
def singularSimplexChainPush (n k : ℕ) (σ : integralSingularSimplex n X) :
    integralSingularChainsIn k (liftedSimplexBody.{u} n) →ₗ[ℤ] (integralSingularChains X).X k :=
  ((integralSingularChainMap (singularSimplexEvaluation n σ)).f k).hom.comp
    (integralSingularChainRestriction k (liftedSimplexBody n))

/-- Pushing the original affine identity chain recovers the input coefficient-one simplex. -/
theorem singularSimplexChainPush_identity (n : ℕ) (σ : integralSingularSimplex n X) :
    singularSimplexChainPush n n σ
      ⟨affineSingularChain n (liftedSimplexVertex n),
        affineSingularChainsIn_le n (convex_liftedSimplexBody n) (liftedSimplexChain_mem n)⟩ =
      integralSimplexChain n σ := by
  unfold singularSimplexChainPush
  rw [LinearMap.comp_apply, liftedSimplexChain_restriction, integralSimplexChain_map,
    singularSimplexEvaluation_identity]

/-- Pushing these same carrier chains commutes with their actual original boundary. -/
theorem singularSimplexChainPush_boundary (n k : ℕ) (σ : integralSingularSimplex n X)
    (c : integralSingularChainsIn (k + 1) (liftedSimplexBody.{u} n)) :
    singularSimplexChainPush n k σ
      ⟨(integralSingularChains (liftedSimplexSpace n)).d (k + 1) k c.val,
        integralSingularChainsIn_boundary k _ c.property⟩ =
      (integralSingularChains X).d (k + 1) k (singularSimplexChainPush n (k + 1) σ c) := by
  unfold singularSimplexChainPush
  rw [LinearMap.comp_apply, integralSingularChainRestriction_boundary,
    integralSingularChainMap_boundary]
  rfl

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SimplexEvaluation.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SimplexPushFaces.lean ======
section


/-! # Exact ordered-face compatibility for original simplex chain evaluation -/

noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]

/-- Evaluation of an original face is evaluation of the same original
simplex after its actual ordered barycentric face inclusion. -/
theorem singularSimplexEvaluation_face (n : ℕ) (σ : integralSingularSimplex (n + 1) X)
    (i : Fin (n + 2)) :
    singularSimplexEvaluation n ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) =
      (singularSimplexEvaluation (n + 1) σ).comp (liftedSimplexBodyMap n (n + 1) i.succAbove) := by
  apply ContinuousMap.ext
  intro z
  obtain ⟨t, rfl⟩ := (liftedSimplexHomeomorph.{u} n).surjective z
  simp only [ContinuousMap.comp_apply, liftedSimplexBodyMap_apply]
  change integralSingularSimplexEquiv n X _
      ((liftedSimplexHomeomorph.{u} n).symm (liftedSimplexHomeomorph.{u} n t)) =
    integralSingularSimplexEquiv (n + 1) X σ
      ((liftedSimplexHomeomorph.{u} (n + 1)).symm
        (liftedSimplexHomeomorph.{u} (n + 1) (Convexity.StdSimplex.map i.succAbove t)))
  simp only [Homeomorph.symm_apply_apply]
  exact TopCat.toSSetObjEquiv_δ_apply σ i t

/-- Pushing through an original face equals pushing its original carrier
image through the same simplex, in every chain degree. -/
theorem singularSimplexChainPush_face (n k : ℕ) (σ : integralSingularSimplex (n + 1) X)
    (i : Fin (n + 2)) (c : integralSingularChainsIn k (liftedSimplexBody.{u} n)) :
    singularSimplexChainPush (n + 1) k σ
      (singularCarrierMap k ⟨liftedSimplexLinearMap n (n + 1) i.succAbove,
        (liftedSimplexLinearMap n (n + 1) i.succAbove).continuous⟩
          (liftedSimplexLinearMap_body n (n + 1) i.succAbove) c) =
      singularSimplexChainPush n k ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) c := by
  unfold singularSimplexChainPush
  rw [LinearMap.comp_apply, integralSingularChainRestriction_map, LinearMap.comp_apply]
  have hmap : integralSingularChainMap
      (singularSimplexEvaluation n ((TopCat.toSSet.obj (TopCat.of X)).δ i σ)) =
        integralSingularChainMap (liftedSimplexBodyMap n (n + 1) i.succAbove) ≫
          integralSingularChainMap (singularSimplexEvaluation (n + 1) σ) := by
    rw [singularSimplexEvaluation_face, integralSingularChainMap_comp]
  exact (congrArg (fun h : integralSingularChains (liftedSimplexBody.{u} n) ⟶ integralSingularChains X =>
    h.f k (integralSingularChainRestriction k (liftedSimplexBody n) c)) hmap).symm

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SimplexPushFaces.lean ======
