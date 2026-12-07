-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SubspaceCarriers.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homology/ModuleHomologyCriterion.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SmallComplex.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homology/UniversalSubdivisionIteration.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homology/FineAffineImages.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SubdivisionSmallness.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SmallCycles.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SmallHomology.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SmallSubspaceInclusion.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SmallRelative.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homology/TwoSetSmallChains.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.External.CanonicalTopology.Topology.Homology.SimplexPushFaces
import Submission.DG.External.CanonicalTopology.Topology.Homology.ChainSupport
import Submission.DG.External.CanonicalTopology.Topology.Homology.ModuleHomologyMaps
import Submission.DG.External.CanonicalTopology.Topology.Homology.SmallChains
import Submission.DG.External.CanonicalTopology.Topology.Homology.SubdivisionIterationHomotopy
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Algebra.Homology.QuasiIso

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SubspaceCarriers.lean ======
section


/-! # Exact carriers of chains in an original subspace -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap Set Module

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]

/-- The SAME intersection, viewed as a subset of the original subspace B. -/
def subspaceIntersection (A B : Set X) : Set B := {b | b.val ∈ A}

/-- An original chain on B is carried by A inside B exactly when its
SAME original ambient inclusion is carried by A. -/
theorem integralSingularChainsIn_subspace_iff (n : ℕ) (A B : Set X)
    (c : (integralSingularChains B).X n) :
    c ∈ integralSingularChainsIn n (subspaceIntersection A B) ↔
      (integralSingularChainMap (singularSubspaceInclusion B)).f n c ∈ integralSingularChainsIn n A := by
  constructor
  · intro hc
    exact integralSingularChainsIn_map n (singularSubspaceInclusion B) (fun _ h => h) hc
  · intro hc
    have hB : (integralSingularChainMap (singularSubspaceInclusion B)).f n c ∈
        integralSingularChainsIn n B := by
      rw [integralSingularChainsIn_eq_range]
      exact ⟨c, rfl⟩
    have hAB : (integralSingularChainMap (singularSubspaceInclusion B)).f n c ∈
        integralSingularChainsIn n (A ∩ B) := by
      rw [integralSingularChainsIn_inter]
      exact ⟨hc, hB⟩
    let b := integralSingularChainRestriction n (A ∩ B)
      ⟨(integralSingularChainMap (singularSubspaceInclusion B)).f n c, hAB⟩
    let f : C(↥(A ∩ B), subspaceIntersection A B) :=
      ⟨fun x => ⟨⟨x.val, x.property.2⟩, x.property.1⟩,
        (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
    rw [integralSingularChainsIn_eq_range]
    refine ⟨(integralSingularChainMap f).f n b, ?_⟩
    apply integralSingularChainInclusion_injective n B
    have he : integralSingularChainMap f ≫
        integralSingularChainMap (singularSubspaceInclusion (subspaceIntersection A B)) ≫
          integralSingularChainMap (singularSubspaceInclusion B) =
            integralSingularChainMap (singularSubspaceInclusion (A ∩ B)) := by
      rw [← integralSingularChainMap_comp, ← integralSingularChainMap_comp]
      rfl
    have h := congrArg (fun k : integralSingularChains ↥(A ∩ B) ⟶ integralSingularChains X => k.f n b) he
    exact h.trans (integralSingularChainRestriction_inclusion n (A ∩ B) _)

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SubspaceCarriers.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/ModuleHomologyCriterion.lean ======
section


/-! # A concrete cycle-and-boundary criterion for the original homology map -/

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace DifferentialGeometry.Topology

variable {R : Type u} [Ring R] {S T : ShortComplex (ModuleCat.{v} R)}

/-- Proved algebraic criterion: lifting cycle classes and reflecting
actual boundaries makes the ORIGINAL categorical homology map an isomorphism. -/
theorem isIso_moduleHomologyMap_of_cycles (φ : S ⟶ T)
    (hinj : ∀ c : LinearMap.ker S.g.hom, ∀ b : T.X₁, T.f b = φ.τ₂ c.val →
      ∃ a : S.X₁, S.f a = c.val)
    (hsurj : ∀ d : LinearMap.ker T.g.hom, ∃ c : LinearMap.ker S.g.hom,
      ∃ b : T.X₁, T.f b = d.val - φ.τ₂ c.val) :
    IsIso (ShortComplex.homologyMap φ) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · apply (injective_iff_map_eq_zero (ShortComplex.homologyMap φ).hom).mpr
    intro a ha
    obtain ⟨c, rfl⟩ := moduleHomologyClass_surjective S a
    change ShortComplex.homologyMap φ (moduleHomologyClass S c) = 0 at ha
    rw [moduleHomologyClass_map, moduleHomologyClass_eq_zero_iff] at ha
    obtain ⟨b, hb⟩ := ha
    exact (moduleHomologyClass_eq_zero_iff S c).mpr (hinj c b hb)
  · intro a
    obtain ⟨d, rfl⟩ := moduleHomologyClass_surjective T a
    obtain ⟨c, b, hb⟩ := hsurj d
    refine ⟨moduleHomologyClass S c, ?_⟩
    rw [moduleHomologyClass_map]
    exact ((moduleHomologyClass_eq_iff T d (moduleCycleMap φ c)).mpr ⟨b, hb⟩).symm

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/ModuleHomologyCriterion.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SmallComplex.lean ======
section


/-! # The actual small singular chain subcomplex -/

noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module

universe u v

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X] {ι : Type v}

/-- Retain the original submodule scalar action on the small-chain subtype. -/
instance integralSingularSmallChainsModule (n : ℕ) (U : ι → Set X) :
    Module ℤ (integralSingularSmallChains n U) := (integralSingularSmallChains n U).module

/-- Restrict the same actual singular boundary to the small-chain submodules. -/
def integralSingularSmallBoundary (i j : ℕ) (U : ι → Set X) :
    integralSingularSmallChains i U →ₗ[ℤ] integralSingularSmallChains j U :=
  ((integralSingularChains X).d i j).hom.restrict
    (fun _ hc => integralSingularSmallChains_d i j U hc)

/-- The original small-chain subcomplex with its inherited boundary. -/
def integralSingularSmallComplex (U : ι → Set X) : ChainComplex (ModuleCat.{u} ℤ) ℕ where
  X n := ModuleCat.of ℤ (integralSingularSmallChains n U)
  d i j := ModuleCat.ofHom (integralSingularSmallBoundary i j U)
  shape i j h := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    change (integralSingularChains X).d i j c.val = 0
    rw [(integralSingularChains X).shape i j h]
    rfl
  d_comp_d' i j k _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    change (integralSingularChains X).d j k ((integralSingularChains X).d i j c.val) = 0
    exact congrArg (fun f : (integralSingularChains X).X i ⟶
      (integralSingularChains X).X k => f c.val) ((integralSingularChains X).d_comp_d i j k)

/-- Inclusion is the actual subtype inclusion in every degree. -/
def integralSingularSmallInclusion (U : ι → Set X) :
    integralSingularSmallComplex U ⟶ integralSingularChains X where
  f n := ModuleCat.ofHom (integralSingularSmallChains n U).subtype
  comm' _ _ _ := rfl

/-- The original small-chain inclusion is injective on the full complex. -/
instance integralSingularSmallInclusion_mono (U : ι → Set X) :
    Mono (integralSingularSmallInclusion U) :=
  HomologicalComplex.mono_of_mono_f _ (fun _n =>
    (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective)

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SmallComplex.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/UniversalSubdivisionIteration.lean ======
section


/-! # Evaluating iterates of the same universal simplex chain -/

noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]

/-- Exact restriction commutes with every original subdivision iterate. -/
theorem integralSingularSubdivisionIterate_restriction (n k : ℕ) (A : Set X)
    (c : integralSingularChainsIn n A) :
    integralSingularChainRestriction n A
      ⟨integralSingularSubdivisionIterate n k c.val, integralSingularSubdivisionIterate_mem n k A c.property⟩ =
        integralSingularSubdivisionIterate n k (integralSingularChainRestriction n A c) := by
  apply integralSingularChainInclusion_injective n A
  rw [integralSingularChainRestriction_inclusion, ← integralSingularSubdivisionIterate_map,
    integralSingularChainRestriction_inclusion]

/-- Evaluation through the SAME original simplex commutes with each iterate. -/
theorem singularSimplexChainPush_iterate (n m k : ℕ) (σ : integralSingularSimplex n X)
    (c : integralSingularChainsIn m (liftedSimplexBody.{u} n)) :
    singularSimplexChainPush n m σ
      ⟨integralSingularSubdivisionIterate m k c.val,
        integralSingularSubdivisionIterate_mem m k _ c.property⟩ =
          integralSingularSubdivisionIterate m k (singularSimplexChainPush n m σ c) := by
  unfold singularSimplexChainPush
  rw [LinearMap.comp_apply, integralSingularSubdivisionIterate_restriction,
    ← integralSingularSubdivisionIterate_map]
  rfl

/-- Every subdivision of an original coefficient-one simplex is the
image of the SAME geometrically shrinking universal affine iterate. -/
theorem integralSingularSubdivisionIterate_simplex (n k : ℕ) (σ : integralSingularSimplex n X) :
    integralSingularSubdivisionIterate n k (integralSimplexChain n σ) =
      singularSimplexChainPush n n σ
        ⟨affineSubdivisionIterate n k (affineSingularChain n (liftedSimplexVertex n)),
          affineSingularChainsIn_le n (convex_liftedSimplexBody n)
            (affineSingularMesh_le n _ _ (affineSubdivisionIterate_mesh n k (convex_liftedSimplexBody n)
              (Metric.diam (range (liftedSimplexVertex n)))
              (affineSingularMesh_generator n _ _ _ (liftedSimplexVertex_mem n) le_rfl)))⟩ := by
  have h := singularSimplexChainPush_iterate n n k σ
    ⟨affineSingularChain n (liftedSimplexVertex n),
      affineSingularChainsIn_le n (convex_liftedSimplexBody n) (liftedSimplexChain_mem n)⟩
  rw [singularSimplexChainPush_identity] at h
  rw [← h]
  congr 1
  apply Subtype.ext
  exact integralSingularSubdivisionIterate_affine n k (convex_liftedSimplexBody n) (liftedSimplexChain_mem n)

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/UniversalSubdivisionIteration.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/FineAffineImages.lean ======
section


/-! # Actual images of fine original affine chains are small -/

noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module

universe u v

namespace DifferentialGeometry.Topology

variable {E X : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] {ι : Type v}

/-- Exact restriction of any original coefficient-one simplex. -/
theorem integralSingularChainRestriction_simplex (n : ℕ) (A : Set X)
    (σ : integralSingularSimplex n X) (hσ : range (integralSingularSimplexEquiv n X σ) ⊆ A) :
    integralSingularChainRestriction n A
      ⟨integralSimplexChain n σ, Submodule.subset_span ⟨σ, hσ, rfl⟩⟩ =
        integralSimplexChain n (integralSingularSimplexRestriction n A σ hσ) := by
  apply integralSingularChainInclusion_injective n A
  rw [integralSingularChainRestriction_inclusion, integralSimplexChain_map,
    integralSingularSimplexRestriction_inclusion]

/-- All points of the SAME affine simplex are within its original vertex
diameter of its zeroth vertex. -/
theorem affineSimplexMap_dist_vertex_zero (n : ℕ) (v : Fin (n + 1) → E)
    (t : Convexity.StdSimplex ℝ (Fin (n + 1))) :
    dist (affineSimplexMap v t) (v 0) ≤ Metric.diam (range v) := by
  have hb : Bornology.IsBounded (convexHull ℝ (range v)) :=
    isBounded_convexHull.mpr (Set.finite_range v).isBounded
  simpa only [convexHull_diam] using Metric.dist_le_diam_of_mem hb
    (affineSimplexMap_mem_convexHull v t) (subset_convexHull ℝ (range v) ⟨0, rfl⟩)

/-- If the actual image of every radius-δ ball in a convex carrier lies
in one member of U, every original affine chain of mesh ε < δ maps to an
original U-small chain after exact restriction to that SAME carrier. -/
theorem fineAffineChain_image_small (n : ℕ) {A : Set E} (hA : Convex ℝ A)
    (f : C(A, X)) (U : ι → Set X) {δ ε : ℝ} (hεδ : ε < δ)
    (hδ : ∀ a : A, ∃ i, ∀ b : A, dist b a < δ → f b ∈ U i)
    {c : (integralSingularChains E).X n} (hc : c ∈ affineSingularMesh n A ε)
    (hcarrier : c ∈ integralSingularChainsIn n A) :
    (integralSingularChainMap f).f n
      (integralSingularChainRestriction n A ⟨c, hcarrier⟩) ∈ integralSingularSmallChains n U := by
  let F : integralSingularChainsIn n A →ₗ[ℤ] (integralSingularChains X).X n :=
    ((integralSingularChainMap f).f n).hom.comp (integralSingularChainRestriction n A)
  change F ⟨c, hcarrier⟩ ∈ integralSingularSmallChains n U
  let Q := (Submodule.comap F (integralSingularSmallChains n U)).map
    (integralSingularChainsIn n A).subtype
  have h : affineSingularMesh n A ε ≤ Q := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v, hv, hdiam, rfl⟩
    obtain ⟨i, hi⟩ := hδ ⟨v 0, hv 0⟩
    have hσ : range (integralSingularSimplexEquiv n E (affineSingularSimplex n v)) ⊆ A := by
      rintro _ ⟨t, rfl⟩
      change affineSimplexMap v t ∈ A
      exact (convexHull_min (by rintro _ ⟨j, rfl⟩; exact hv j) hA)
        (affineSimplexMap_mem_convexHull v t)
    have hvcarrier := affineSingularChainsIn_le n hA (affineSingularChain_mem n A v hv)
    refine ⟨⟨affineSingularChain n v, hvcarrier⟩, ?_, rfl⟩
    change (integralSingularChainMap f).f n
      (integralSingularChainRestriction n A ⟨integralSimplexChain n (affineSingularSimplex n v), hvcarrier⟩) ∈ integralSingularSmallChains n U
    rw [integralSingularChainRestriction_simplex n A _ hσ, integralSimplexChain_map]
    apply Submodule.mem_iSup_of_mem i
    apply Submodule.subset_span
    refine ⟨_, ?_, rfl⟩
    rintro _ ⟨t, rfl⟩
    rw [integralSingularSimplexMap_apply]
    apply hi
    change dist (affineSimplexMap v t) (v 0) < δ
    exact ((affineSimplexMap_dist_vertex_zero n v t).trans hdiam).trans_lt hεδ
  obtain ⟨b, hb, he⟩ := h hc
  have he' : b = ⟨c, hcarrier⟩ := Subtype.ext he
  rw [← he']
  exact hb

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/FineAffineImages.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SubdivisionSmallness.lean ======
section


/-! # Actual singular chains become small for every open cover -/

noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module

universe u v

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X] {ι : Type v}

/-- Compactness of the SAME original simplex and its actual evaluation
give a small subdivision of every original singular simplex. -/
theorem exists_integralSingularSubdivisionIterate_simplex_small (n : ℕ) (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i)
    (σ : integralSingularSimplex n X) :
    ∃ k : ℕ, integralSingularSubdivisionIterate n k (integralSimplexChain n σ) ∈
      integralSingularSmallChains n U := by
  let : CompactSpace (liftedSimplexBody.{u} n) := (liftedSimplexHomeomorph.{u} n).compactSpace
  let f := singularSimplexEvaluation n σ
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric
    (s := (univ : Set (liftedSimplexBody.{u} n)))
    (c := fun i => f ⁻¹' U i) isCompact_univ (fun i => (hU i).preimage f.continuous)
    (by intro x _; exact mem_iUnion.mpr (hcover (f x)))
  obtain ⟨k, hk⟩ := exists_affineSubdivisionIterate_fine n (convex_liftedSimplexBody n)
    (liftedSimplexChain_mem n) (half_pos hδ)
  refine ⟨k, ?_⟩
  rw [integralSingularSubdivisionIterate_simplex]
  exact fineAffineChain_image_small n (convex_liftedSimplexBody n) f U (half_lt_self hδ)
    (fun a => by
      obtain ⟨i, hi⟩ := hball a (mem_univ a)
      exact ⟨i, fun b hb => hi hb⟩) hk _

/-- Addition of iteration counts applies the SAME later subdivision to
the SAME preceding original chain. -/
theorem integralSingularSubdivisionIterate_add (n k l : ℕ) (c : (integralSingularChains X).X n) :
    integralSingularSubdivisionIterate n (k + l) c =
      integralSingularSubdivisionIterate n l (integralSingularSubdivisionIterate n k c) := by
  unfold integralSingularSubdivisionIterate
  rw [Nat.add_comm k l, pow_add]
  rfl

/-- Once an original chain is small, every later subdivision remains
small for the SAME family. -/
theorem integralSingularSubdivisionIterate_small_of_le (n k l : ℕ) (U : ι → Set X)
    (hkl : k ≤ l) {c : (integralSingularChains X).X n}
    (hc : integralSingularSubdivisionIterate n k c ∈ integralSingularSmallChains n U) :
    integralSingularSubdivisionIterate n l c ∈ integralSingularSmallChains n U := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkl
  rw [integralSingularSubdivisionIterate_add]
  exact integralSingularSubdivisionIterate_small n m U hc

/-- Every original singular chain becomes small after a finite number of
subdivisions, and stays small at every later iteration. Finite linear
generation supplies ONE count for the SAME chain and open cover. -/
theorem exists_integralSingularSubdivisionIterate_small (n : ℕ) (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i)
    (c : (integralSingularChains X).X n) :
    ∃ N : ℕ, ∀ k ≥ N, integralSingularSubdivisionIterate n k c ∈ integralSingularSmallChains n U := by
  have hc : c ∈ Submodule.span ℤ (range (integralSingularChainBasis n X)) := by
    rw [(integralSingularChainBasis n X).span_eq]
    exact Submodule.mem_top
  induction hc using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨σ, rfl⟩ := hc
    rw [integralSingularChainBasis_apply]
    obtain ⟨N, hN⟩ := exists_integralSingularSubdivisionIterate_simplex_small n U hU hcover σ
    exact ⟨N, fun k hk => integralSingularSubdivisionIterate_small_of_le n N k U hk hN⟩
  | zero =>
    refine ⟨0, fun k _ => ?_⟩
    rw [map_zero]
    exact Submodule.zero_mem _
  | add c d _ _ hc hd =>
    obtain ⟨N, hN⟩ := hc
    obtain ⟨M, hM⟩ := hd
    refine ⟨max N M, fun k hk => ?_⟩
    rw [map_add]
    exact Submodule.add_mem _ (hN k ((le_max_left N M).trans hk))
      (hM k ((le_max_right N M).trans hk))
  | smul a c _ hc =>
    obtain ⟨N, hN⟩ := hc
    refine ⟨N, fun k hk => ?_⟩
    rw [(integralSingularSubdivisionIterate n k).map_smul]
    exact Submodule.smul_mem _ a (hN k hk)

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SubdivisionSmallness.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SmallCycles.lean ======
section


/-! # Small representatives and small bounding chains in the original complex -/

noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module

universe u v

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X] {ι : Type v}

/-- Every original positive-degree cycle has an actual small cycle
representative, with an explicit original chain bounding their difference. -/
theorem exists_small_cycle_representative (n : ℕ) (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i)
    (c : (integralSingularChains X).X (n + 1)) (hc : (integralSingularChains X).d (n + 1) n c = 0) :
    ∃ s : (integralSingularChains X).X (n + 1), s ∈ integralSingularSmallChains (n + 1) U ∧
      (integralSingularChains X).d (n + 1) n s = 0 ∧
        ∃ b : (integralSingularChains X).X (n + 2), (integralSingularChains X).d (n + 2) (n + 1) b = c - s := by
  obtain ⟨k, hk⟩ := exists_integralSingularSubdivisionIterate_small (n + 1) U hU hcover c
  refine ⟨integralSingularSubdivisionIterate (n + 1) k c, hk k le_rfl, ?_,
    integralSingularSubdivisionIterateHomotopy (n + 1) k c,
    integralSingularSubdivisionIterateHomotopy_cycle n k c hc⟩
  rw [integralSingularSubdivisionIterate_boundary, hc, map_zero]

/-- If an actual small positive-degree cycle bounds in the original
complex, it bounds an actual SMALL chain for the SAME cover. -/
theorem exists_small_boundary_of_boundary (n : ℕ) (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i)
    (c : (integralSingularChains X).X (n + 1)) (hsmall : c ∈ integralSingularSmallChains (n + 1) U)
    (hc : (integralSingularChains X).d (n + 1) n c = 0)
    (b : (integralSingularChains X).X (n + 2)) (hb : (integralSingularChains X).d (n + 2) (n + 1) b = c) :
    ∃ a : (integralSingularChains X).X (n + 2), a ∈ integralSingularSmallChains (n + 2) U ∧
      (integralSingularChains X).d (n + 2) (n + 1) a = c := by
  obtain ⟨k, hk⟩ := exists_integralSingularSubdivisionIterate_small (n + 2) U hU hcover b
  refine ⟨integralSingularSubdivisionIterate (n + 2) k b +
    integralSingularSubdivisionIterateHomotopy (n + 1) k c,
    Submodule.add_mem _ (hk k le_rfl) (integralSingularSubdivisionIterateHomotopy_small (n + 1) k U hsmall), ?_⟩
  rw [map_add, integralSingularSubdivisionIterate_boundary, hb,
    integralSingularSubdivisionIterateHomotopy_cycle n k c hc]
  abel

/-- Every original degree-zero subdivision is exactly the identity. -/
theorem integralSingularSubdivisionIterate_zero (k : ℕ) :
    integralSingularSubdivisionIterate (X := X) 0 k = LinearMap.id := by
  unfold integralSingularSubdivisionIterate
  rw [integralSingularSubdivision_zero]
  exact one_pow k

/-- Every original zero-chain is already small for an actual open cover. -/
theorem integralSingularSmallChains_zero_all (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i)
    (c : (integralSingularChains X).X 0) : c ∈ integralSingularSmallChains 0 U := by
  obtain ⟨k, hk⟩ := exists_integralSingularSubdivisionIterate_small 0 U hU hcover c
  have h := hk k le_rfl
  rwa [integralSingularSubdivisionIterate_zero, LinearMap.id_apply] at h

/-- A zero-chain bounding in the original complex has an actual small
bounding one-chain for the same open cover. -/
theorem exists_small_zero_boundary_of_boundary (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i)
    (c : (integralSingularChains X).X 0)
    (b : (integralSingularChains X).X 1) (hb : (integralSingularChains X).d 1 0 b = c) :
    ∃ a : (integralSingularChains X).X 1, a ∈ integralSingularSmallChains 1 U ∧
      (integralSingularChains X).d 1 0 a = c := by
  obtain ⟨k, hk⟩ := exists_integralSingularSubdivisionIterate_small 1 U hU hcover b
  refine ⟨integralSingularSubdivisionIterate 1 k b, hk k le_rfl, ?_⟩
  rw [integralSingularSubdivisionIterate_boundary 0, hb, integralSingularSubdivisionIterate_zero,
    LinearMap.id_apply]

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SmallCycles.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SmallHomology.lean ======
section


/-! # The original small-chain inclusion induces the actual homology isomorphism -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap Set Module

universe u v

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X] {ι : Type v}

/-- The SAME original small-chain inclusion is a quasi-isomorphism in
every positive degree, by the constructed small representatives and boundaries. -/
theorem integralSingularSmallInclusion_quasiIsoAt_succ (n : ℕ) (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i) :
    QuasiIsoAt (integralSingularSmallInclusion U) (n + 1) := by
  rw [quasiIsoAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp),
    ShortComplex.quasiIso_iff]
  apply isIso_moduleHomologyMap_of_cycles
  · intro c b hb
    change (integralSingularChains X).d (n + 2) (n + 1) b = c.val.val at hb
    have hc : (integralSingularChains X).d (n + 1) n c.val.val = 0 :=
      congrArg Subtype.val c.property
    obtain ⟨a, ha, hab⟩ := exists_small_boundary_of_boundary n U hU hcover c.val.val c.val.property hc b hb
    exact ⟨⟨a, ha⟩, Subtype.ext hab⟩
  · intro d
    obtain ⟨s, hs, hcycle, b, hb⟩ := exists_small_cycle_representative n U hU hcover d.val d.property
    exact ⟨⟨⟨s, hs⟩, Subtype.ext hcycle⟩, b, hb⟩

/-- The SAME original inclusion also induces an isomorphism in degree zero. -/
theorem integralSingularSmallInclusion_quasiIsoAt_zero (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i) :
    QuasiIsoAt (integralSingularSmallInclusion U) 0 := by
  rw [quasiIsoAt_iff' _ 1 0 0 (by simp) (by simp),
    ShortComplex.quasiIso_iff]
  apply isIso_moduleHomologyMap_of_cycles
  · intro c b hb
    change (integralSingularChains X).d 1 0 b = c.val.val at hb
    obtain ⟨a, ha, hab⟩ := exists_small_zero_boundary_of_boundary U hU hcover c.val.val b hb
    exact ⟨⟨a, ha⟩, Subtype.ext hab⟩
  · intro d
    refine ⟨⟨⟨d.val, integralSingularSmallChains_zero_all U hU hcover d.val⟩,
      Subtype.ext d.property⟩, 0, ?_⟩
    change (integralSingularChains X).d 1 0 0 = d.val - d.val
    rw [map_zero, sub_self]
    rfl

/-- The actual inclusion of original small chains for any open cover is
a quasi-isomorphism of the original integral singular chain complexes. -/
theorem integralSingularSmallInclusion_quasiIso (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i) :
    QuasiIso (integralSingularSmallInclusion U) := by
  rw [quasiIso_iff]
  intro n
  cases n with
  | zero => exact integralSingularSmallInclusion_quasiIsoAt_zero U hU hcover
  | succ n => exact integralSingularSmallInclusion_quasiIsoAt_succ n U hU hcover

/-- The resulting isomorphism is induced by the SAME original small-chain
inclusion; it does not replace either complex or its homology. -/
def integralSingularSmallHomologyIso (n : ℕ) (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i) :
    (integralSingularSmallComplex U).homology n ≅ (integralSingularChains X).homology n := by
  letI := integralSingularSmallInclusion_quasiIso U hU hcover
  exact asIso (HomologicalComplex.homologyMap (integralSingularSmallInclusion U) n)

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SmallHomology.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SmallSubspaceInclusion.lean ======
section


/-! # Actual subspace chains included in the original small complex -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap Set Module

universe u v

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X] {ι : Type v}

/-- The original inclusion of a cover member takes its chains into the
SAME original small-chain submodule. -/
theorem integralSingularChainToSmall_mem (n : ℕ) (U : ι → Set X) (i : ι)
    (c : (integralSingularChains (U i)).X n) :
    (integralSingularChainMap (singularSubspaceInclusion (U i))).f n c ∈ integralSingularSmallChains n U := by
  apply Submodule.mem_iSup_of_mem i
  rw [integralSingularChainsIn_eq_range]
  exact ⟨c, rfl⟩

/-- The SAME actual inclusion, corestricted to the original small complex. -/
def integralSingularChainToSmall (U : ι → Set X) (i : ι) :
    integralSingularChains (U i) ⟶ integralSingularSmallComplex U where
  f n := ModuleCat.ofHom (((integralSingularChainMap (singularSubspaceInclusion (U i))).f n).hom.codRestrict
    (integralSingularSmallChains n U) (integralSingularChainToSmall_mem n U i))
  comm' j k _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    exact congrArg (fun f : (integralSingularChains (U i)).X j ⟶ (integralSingularChains X).X k => f c)
      ((integralSingularChainMap (singularSubspaceInclusion (U i))).comm j k)

/-- Factoring through the small complex gives the SAME original subspace inclusion. -/
theorem integralSingularChainToSmall_inclusion (U : ι → Set X) (i : ι) :
    integralSingularChainToSmall U i ≫ integralSingularSmallInclusion U =
      integralSingularChainMap (singularSubspaceInclusion (U i)) := rfl

/-- This actual inclusion into the small complex is injective. -/
instance integralSingularChainToSmall_mono (U : ι → Set X) (i : ι) :
    Mono (integralSingularChainToSmall U i) := by
  apply HomologicalComplex.mono_of_mono_f
  intro n
  apply (ModuleCat.mono_iff_injective _).mpr
  intro a b h
  apply integralSingularChainInclusion_injective n (U i)
  exact congrArg Subtype.val h

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SmallSubspaceInclusion.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SmallRelative.lean ======
section


/-! # The same relative complex formed using original small chains -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap Set Module

universe u v

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X] {ι : Type v}

/-- Quotient the ORIGINAL small complex by the ORIGINAL chains of the
specified cover member. -/
def integralSmallRelativeChains (U : ι → Set X) (i : ι) : ChainComplex (ModuleCat.{u} ℤ) ℕ :=
  cokernel (integralSingularChainToSmall U i)

/-- The actual subspace-small-relative short complex. -/
def integralSmallRelativeSequence (U : ι → Set X) (i : ι) :
    ShortComplex (ChainComplex (ModuleCat.{u} ℤ) ℕ) :=
  ShortComplex.mk (integralSingularChainToSmall U i) (cokernel.π _) (cokernel.condition _)

/-- This sequence is short exact for the same proved inclusion and cokernel. -/
theorem integralSmallRelativeSequence_shortExact (U : ι → Set X) (i : ι) :
    (integralSmallRelativeSequence U i).ShortExact where
  exact := (integralSmallRelativeSequence U i).exact_of_g_is_cokernel (cokernelIsCokernel _)
  mono_f := integralSingularChainToSmall_mono U i
  epi_g := inferInstanceAs (Epi (cokernel.π (integralSingularChainToSmall U i)))

/-- The SAME small inclusion induces the comparison to the original
relative singular complex, with identity on the specified subspace. -/
def integralSmallRelativeComparison (U : ι → Set X) (i : ι) :
    integralSmallRelativeChains U i ⟶ integralRelativeChains (U i) :=
  cokernel.map _ _ (𝟙 _) (integralSingularSmallInclusion U)
    (by rw [integralSingularChainToSmall_inclusion, Category.id_comp])

/-- The comparison is a morphism of these SAME original short exact sequences. -/
def integralSmallRelativeSequenceComparison (U : ι → Set X) (i : ι) :
    integralSmallRelativeSequence U i ⟶ integralRelativeChainSequence (U i) where
  τ₁ := 𝟙 _
  τ₂ := integralSingularSmallInclusion U
  τ₃ := integralSmallRelativeComparison U i
  comm₁₂ := by
    change (𝟙 _) ≫ integralSingularChainMap (singularSubspaceInclusion (U i)) =
      integralSingularChainToSmall U i ≫ integralSingularSmallInclusion U
    rw [Category.id_comp, integralSingularChainToSmall_inclusion]
  comm₂₃ := (cokernel.π_desc _ _ _).symm

/-- For an actual open cover, the SAME relative comparison is a
quasi-isomorphism, using the proved small-chain result and the exact sequences. -/
theorem integralSmallRelativeComparison_quasiIso (U : ι → Set X) (i : ι)
    (hU : ∀ j, IsOpen (U j)) (hcover : ∀ x, ∃ j, x ∈ U j) :
    QuasiIso (integralSmallRelativeComparison U i) := by
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃
    (integralSmallRelativeSequenceComparison U i)
    (integralSmallRelativeSequence_shortExact U i)
    (integralRelativeChainSequence_shortExact (U i))
    (inferInstanceAs (QuasiIso (𝟙 (integralSingularChains (U i)))))
    (integralSingularSmallInclusion_quasiIso U hU hcover)

/-- Its actual homology map identifies the small relative quotient with
the ORIGINAL relative singular homology, in every degree. -/
def integralSmallRelativeHomologyIso (n : ℕ) (U : ι → Set X) (i : ι)
    (hU : ∀ j, IsOpen (U j)) (hcover : ∀ x, ∃ j, x ∈ U j) :
    (integralSmallRelativeChains U i).homology n ≅ integralRelativeHomology n (U i) := by
  letI := integralSmallRelativeComparison_quasiIso U i hU hcover
  exact asIso (HomologicalComplex.homologyMap (integralSmallRelativeComparison U i) n)

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SmallRelative.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/TwoSetSmallChains.lean ======
section


/-! # The actual two-set small complex and its quotient square -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap Set Module

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]

/-- The specified two original subspaces, in the order A, B. -/
abbrev twoSetCover (A B : Set X) : Bool → Set X := fun b => if b then B else A

/-- Small chains for this pair are exactly sums of original A- and B-carried chains. -/
theorem integralSingularTwoSetSmallChains_eq (n : ℕ) (A B : Set X) :
    integralSingularSmallChains n (twoSetCover A B) =
      integralSingularChainsIn n A ⊔ integralSingularChainsIn n B := by
  simp [integralSingularSmallChains, twoSetCover, iSup_bool_eq, sup_comm]

/-- Every actual small chain for the pair decomposes into actual chains
on A and B through their SAME original inclusions. -/
theorem integralSingularTwoSetSmallChains_decompose (n : ℕ) (A B : Set X)
    (c : integralSingularSmallChains n (twoSetCover A B)) :
    ∃ a : (integralSingularChains A).X n, ∃ b : (integralSingularChains B).X n,
      (integralSingularChainMap (singularSubspaceInclusion A)).f n a +
        (integralSingularChainMap (singularSubspaceInclusion B)).f n b = c.val := by
  have hc := (integralSingularTwoSetSmallChains_eq n A B).le c.property
  rw [Submodule.mem_sup] at hc
  obtain ⟨a, ha, b, hb, hab⟩ := hc
  rw [integralSingularChainsIn_eq_range] at ha hb
  obtain ⟨a', rfl⟩ := ha
  obtain ⟨b', rfl⟩ := hb
  exact ⟨a', b', hab⟩

/-- The original map of pairs (B, B ∩ A) → (X,A). -/
theorem subspaceIntersection_mapsTo (A B : Set X) :
    MapsTo (singularSubspaceInclusion B) (subspaceIntersection A B) A := fun _ h => h

/-- The SAME original pair square factors through the two-set small complex. -/
theorem integralSingularTwoSetSmall_square (A B : Set X) :
    integralSingularChainMap (singularSubspaceInclusion (subspaceIntersection A B)) ≫
      integralSingularChainToSmall (twoSetCover A B) true =
        integralSingularChainMap (singularPairRestriction (singularSubspaceInclusion B)
          (subspaceIntersection_mapsTo A B)) ≫ integralSingularChainToSmall (twoSetCover A B) false := by
  apply (cancel_mono (integralSingularSmallInclusion (twoSetCover A B))).mp
  exact integralSingularChainMap_pair_square (singularSubspaceInclusion B) (subspaceIntersection_mapsTo A B)

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/TwoSetSmallChains.lean ======
