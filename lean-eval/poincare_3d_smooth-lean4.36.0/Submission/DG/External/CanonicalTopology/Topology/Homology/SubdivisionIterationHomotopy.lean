-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SingularSubdivisionHomotopy.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SingularSubdivisionNaturality.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SubdivisionCarriers.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SubdivisionAffineAgreement.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SingularSubdivisionIteration.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SubdivisionIterationHomotopy.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.External.CanonicalTopology.Topology.Homology.SingularSubdivisionBoundary
import Submission.DG.External.CanonicalTopology.Topology.Homology.UniversalHomotopyBoundary
import Submission.DG.External.CanonicalTopology.Topology.Homology.SmallChains
import Submission.DG.External.CanonicalTopology.Topology.Homology.MeshIteration

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SingularSubdivisionHomotopy.lean ======
section


/-! # The same subdivision homotopy on the original full singular chains -/

noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]

/-- The exact homotopy boundary formula on every original singular simplex. -/
theorem integralSingularSubdivisionHomotopy_boundary_simplex (n : ℕ)
    (σ : integralSingularSimplex (n + 1) X) :
    (integralSingularChains X).d (n + 2) (n + 1)
      (integralSingularSubdivisionHomotopy (n + 1) (integralSimplexChain (n + 1) σ)) =
        integralSimplexChain (n + 1) σ - integralSingularSubdivision (n + 1) (integralSimplexChain (n + 1) σ) -
          integralSingularSubdivisionHomotopy n ((integralSingularChains X).d (n + 1) n
            (integralSimplexChain (n + 1) σ)) := by
  rw [integralSingularSubdivisionHomotopy_simplex, ← singularSimplexChainPush_boundary,
    universalSimplexHomotopy_boundary]
  simp only [map_sub, map_sum, map_zsmul]
  rw [singularSimplexChainPush_identity, integralSingularSubdivision_simplex,
    integralSimplexChain_boundary, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [singularSimplexChainPush_face, map_zsmul, integralSingularSubdivisionHomotopy_simplex]

/-- The same original operators satisfy the actual identity-minus-subdivision
homotopy equation on EVERY original singular chain in positive degrees. -/
theorem integralSingularSubdivisionHomotopy_boundary (n : ℕ) :
    ((integralSingularChains X).d (n + 2) (n + 1)).hom.comp (integralSingularSubdivisionHomotopy (n + 1)) =
      LinearMap.id - integralSingularSubdivision (n + 1) -
        (integralSingularSubdivisionHomotopy n).comp ((integralSingularChains X).d (n + 1) n).hom := by
  apply (integralSingularChainBasis (n + 1) X).ext
  intro σ
  rw [integralSingularChainBasis_apply]
  exact integralSingularSubdivisionHomotopy_boundary_simplex n σ

/-- Each original cycle and its subdivision differ by the boundary of the
SAME constructed homotopy chain. -/
theorem integralSingularSubdivisionHomotopy_cycle (n : ℕ)
    (c : (integralSingularChains X).X (n + 1)) (hc : (integralSingularChains X).d (n + 1) n c = 0) :
    (integralSingularChains X).d (n + 2) (n + 1) (integralSingularSubdivisionHomotopy (n + 1) c) =
      c - integralSingularSubdivision (n + 1) c := by
  have h := LinearMap.congr_fun (integralSingularSubdivisionHomotopy_boundary n) c
  simpa only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, hc, map_zero, sub_zero] using h

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SingularSubdivisionHomotopy.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SingularSubdivisionNaturality.lean ======
section


/-! # Naturality of subdivision and its same homotopy on original singular chains -/

noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module

universe u

namespace DifferentialGeometry.Topology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- Evaluation through the original image simplex is the same composed map. -/
theorem singularSimplexEvaluation_map (n : ℕ) (f : C(X, Y))
    (σ : integralSingularSimplex n X) :
    singularSimplexEvaluation n (integralSingularSimplexMap n f σ) =
      f.comp (singularSimplexEvaluation n σ) := by
  unfold singularSimplexEvaluation
  rw [integralSingularSimplexMap_apply]
  rfl

/-- Pushing the same universal chain commutes with every continuous target map. -/
theorem singularSimplexChainPush_map (n k : ℕ) (f : C(X, Y))
    (σ : integralSingularSimplex n X)
    (c : integralSingularChainsIn k (liftedSimplexBody.{u} n)) :
    singularSimplexChainPush n k (integralSingularSimplexMap n f σ) c =
      (integralSingularChainMap f).f k (singularSimplexChainPush n k σ c) := by
  unfold singularSimplexChainPush
  rw [singularSimplexEvaluation_map, integralSingularChainMap_comp]
  rfl

/-- The original full subdivision is natural under every continuous map. -/
theorem integralSingularSubdivision_map (n : ℕ) (f : C(X, Y))
    (c : (integralSingularChains X).X n) :
    integralSingularSubdivision n ((integralSingularChainMap f).f n c) =
      (integralSingularChainMap f).f n (integralSingularSubdivision n c) := by
  have h : (integralSingularSubdivision n).comp ((integralSingularChainMap f).f n).hom =
      ((integralSingularChainMap f).f n).hom.comp (integralSingularSubdivision n) := by
    apply (integralSingularChainBasis n X).ext
    intro σ
    rw [integralSingularChainBasis_apply]
    simp only [LinearMap.comp_apply]
    change integralSingularSubdivision n ((integralSingularChainMap f).f n (integralSimplexChain n σ)) = _
    rw [integralSimplexChain_map, integralSingularSubdivision_simplex,
      singularSimplexChainPush_map, integralSingularSubdivision_simplex]
  exact LinearMap.congr_fun h c

/-- The SAME full subdivision homotopy is natural under every continuous map. -/
theorem integralSingularSubdivisionHomotopy_map (n : ℕ) (f : C(X, Y))
    (c : (integralSingularChains X).X n) :
    integralSingularSubdivisionHomotopy n ((integralSingularChainMap f).f n c) =
      (integralSingularChainMap f).f (n + 1) (integralSingularSubdivisionHomotopy n c) := by
  have h : (integralSingularSubdivisionHomotopy n).comp ((integralSingularChainMap f).f n).hom =
      ((integralSingularChainMap f).f (n + 1)).hom.comp (integralSingularSubdivisionHomotopy n) := by
    apply (integralSingularChainBasis n X).ext
    intro σ
    rw [integralSingularChainBasis_apply]
    simp only [LinearMap.comp_apply]
    change integralSingularSubdivisionHomotopy n
      ((integralSingularChainMap f).f n (integralSimplexChain n σ)) = _
    rw [integralSimplexChain_map, integralSingularSubdivisionHomotopy_simplex,
      singularSimplexChainPush_map, integralSingularSubdivisionHomotopy_simplex]
  exact LinearMap.congr_fun h c

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SingularSubdivisionNaturality.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SubdivisionCarriers.lean ======
section


/-! # Subdivision and its homotopy preserve the same original carriers -/

noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module

universe u v

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X] {ι : Type v}

/-- Full singular subdivision preserves every actual subspace carrier. -/
theorem integralSingularSubdivision_mem (n : ℕ) (A : Set X)
    {c : (integralSingularChains X).X n} (hc : c ∈ integralSingularChainsIn n A) :
    integralSingularSubdivision n c ∈ integralSingularChainsIn n A := by
  rw [integralSingularChainsIn_eq_range] at hc ⊢
  obtain ⟨b, rfl⟩ := hc
  exact ⟨integralSingularSubdivision n b, (integralSingularSubdivision_map n _ b).symm⟩

/-- The SAME full homotopy preserves every actual subspace carrier. -/
theorem integralSingularSubdivisionHomotopy_mem (n : ℕ) (A : Set X)
    {c : (integralSingularChains X).X n} (hc : c ∈ integralSingularChainsIn n A) :
    integralSingularSubdivisionHomotopy n c ∈ integralSingularChainsIn (n + 1) A := by
  rw [integralSingularChainsIn_eq_range] at hc ⊢
  obtain ⟨b, rfl⟩ := hc
  exact ⟨integralSingularSubdivisionHomotopy n b, (integralSingularSubdivisionHomotopy_map n _ b).symm⟩

/-- Subdivision of an original small chain is small for the same family. -/
theorem integralSingularSubdivision_small (n : ℕ) (U : ι → Set X)
    {c : (integralSingularChains X).X n} (hc : c ∈ integralSingularSmallChains n U) :
    integralSingularSubdivision n c ∈ integralSingularSmallChains n U := by
  have h : integralSingularSmallChains n U ≤
      Submodule.comap (integralSingularSubdivision n) (integralSingularSmallChains n U) := by
    apply iSup_le
    intro i b hb
    exact Submodule.mem_iSup_of_mem i (integralSingularSubdivision_mem n (U i) hb)
  exact h hc

/-- The SAME homotopy on an original small chain is small for the same family. -/
theorem integralSingularSubdivisionHomotopy_small (n : ℕ) (U : ι → Set X)
    {c : (integralSingularChains X).X n} (hc : c ∈ integralSingularSmallChains n U) :
    integralSingularSubdivisionHomotopy n c ∈ integralSingularSmallChains (n + 1) U := by
  have h : integralSingularSmallChains n U ≤
      Submodule.comap (integralSingularSubdivisionHomotopy n) (integralSingularSmallChains (n + 1) U) := by
    apply iSup_le
    intro i b hb
    exact Submodule.mem_iSup_of_mem i (integralSingularSubdivisionHomotopy_mem n (U i) hb)
  exact h hc

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SubdivisionCarriers.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SubdivisionAffineAgreement.lean ======
section


/-! # The full subdivision agrees with the geometrically shrinking affine one -/

noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module

universe u

namespace DifferentialGeometry.Topology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The original barycentric affine parametrization extends linearly to
the lifted coordinate space; this extension retains every original vertex. -/
def liftedAffineSimplexLinearMap (n : ℕ) (v : Fin (n + 1) → E) :
    liftedSimplexSpace.{u} n →L[ℝ] E where
  toFun x := ∑ i, x.down i • v i
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.smul_sum, smul_smul]
  cont := continuous_finsetSum _ (fun i _ =>
    ((continuous_apply i).comp Homeomorph.ulift.continuous).smul continuous_const)

/-- The same linear extension takes each original vertex to its prescribed value. -/
theorem liftedAffineSimplexLinearMap_vertex (n : ℕ) (v : Fin (n + 1) → E) (i : Fin (n + 1)) :
    liftedAffineSimplexLinearMap n v (liftedSimplexVertex n i) = v i := by
  change ∑ j, (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) j • v j = v i
  simp [Pi.single_apply]

/-- On the original body, this extension is exactly evaluation through
the SAME original affine singular simplex. -/
theorem singularSimplexEvaluation_affine (n : ℕ) (v : Fin (n + 1) → E) :
    singularSimplexEvaluation n (affineSingularSimplex n v) =
      (⟨liftedAffineSimplexLinearMap n v, (liftedAffineSimplexLinearMap n v).continuous⟩ :
        C(liftedSimplexSpace n, E)).comp (singularSubspaceInclusion (liftedSimplexBody n)) := by
  unfold singularSimplexEvaluation affineSingularSimplex
  rw [Equiv.apply_symm_apply]
  apply ContinuousMap.ext
  intro z
  obtain ⟨t, rfl⟩ := (liftedSimplexHomeomorph.{u} n).surjective z
  change affineSimplexMap v
      ((liftedSimplexHomeomorph.{u} n).symm (liftedSimplexHomeomorph.{u} n t)) =
    affineSimplexMap v t
  rw [Homeomorph.symm_apply_apply]

/-- Pushing any original carrier chain through that affine simplex is
the original ambient chain map of its same linear extension. -/
theorem singularSimplexChainPush_affine (n k : ℕ) (v : Fin (n + 1) → E)
    (c : integralSingularChainsIn k (liftedSimplexBody.{u} n)) :
    singularSimplexChainPush n k (affineSingularSimplex n v) c =
      (integralSingularChainMap ⟨liftedAffineSimplexLinearMap n v,
        (liftedAffineSimplexLinearMap n v).continuous⟩).f k c.val := by
  unfold singularSimplexChainPush
  rw [singularSimplexEvaluation_affine, integralSingularChainMap_comp]
  change (integralSingularChainMap _).f k
    ((integralSingularChainMap (singularSubspaceInclusion (liftedSimplexBody n))).f k
      (integralSingularChainRestriction k (liftedSimplexBody n) c)) = _
  rw [integralSingularChainRestriction_inclusion]

/-- Full singular subdivision agrees with the original geometric affine
subdivision on every original affine simplex, including degenerate ones. -/
theorem integralSingularSubdivision_affine_simplex (n : ℕ) (v : Fin (n + 1) → E) :
    integralSingularSubdivision n (affineSingularChain n v) =
      affineSingularSubdivision n (affineSingularChain n v) := by
  change integralSingularSubdivision n (integralSimplexChain n (affineSingularSimplex n v)) = _
  rw [integralSingularSubdivision_simplex, singularSimplexChainPush_affine]
  change (integralSingularChainMap _).f n
    (affineSingularSubdivision n (affineSingularChain n (liftedSimplexVertex n))) = _
  rw [affineSingularSubdivision_linear n _ (convex_liftedSimplexBody n) (liftedSimplexChain_mem n),
    affineSingularChain_linear]
  have hv : liftedAffineSimplexLinearMap n v ∘ liftedSimplexVertex n = v :=
    funext (liftedAffineSimplexLinearMap_vertex n v)
  rw [hv]

/-- The two actual operators coincide on every original affine carrier chain. -/
theorem integralSingularSubdivision_affine (n : ℕ) (A : Set E)
    {c : (integralSingularChains E).X n} (hc : c ∈ affineSingularChainsIn n A) :
    integralSingularSubdivision n c = affineSingularSubdivision n c := by
  have h : affineSingularChainsIn n A ≤
      LinearMap.ker (integralSingularSubdivision n - affineSingularSubdivision n) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v, _, rfl⟩
    exact sub_eq_zero.mpr (integralSingularSubdivision_affine_simplex n v)
  exact sub_eq_zero.mp (h hc)

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SubdivisionAffineAgreement.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SingularSubdivisionIteration.lean ======
section


/-! # Iteration on the same original singular chains -/

noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module

universe u v

namespace DifferentialGeometry.Topology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {ι : Type v}

/-- Powers of the actual full subdivision operator. -/
def integralSingularSubdivisionIterate (n k : ℕ) :
    (integralSingularChains X).X n →ₗ[ℤ] (integralSingularChains X).X n :=
  (integralSingularSubdivision n) ^ k

/-- One further subdivision of the SAME original chain. -/
theorem integralSingularSubdivisionIterate_succ (n k : ℕ) (c : (integralSingularChains X).X n) :
    integralSingularSubdivisionIterate n (k + 1) c =
      integralSingularSubdivision n (integralSingularSubdivisionIterate n k c) := by
  unfold integralSingularSubdivisionIterate
  rw [pow_succ']
  rfl

/-- Every iterate commutes with the original continuous-map chain image. -/
theorem integralSingularSubdivisionIterate_map (n k : ℕ) (f : C(X, Y))
    (c : (integralSingularChains X).X n) :
    integralSingularSubdivisionIterate n k ((integralSingularChainMap f).f n c) =
      (integralSingularChainMap f).f n (integralSingularSubdivisionIterate n k c) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [integralSingularSubdivisionIterate_succ, ih, integralSingularSubdivision_map,
      integralSingularSubdivisionIterate_succ]

/-- Every iterate commutes with the actual original boundary. -/
theorem integralSingularSubdivisionIterate_boundary (n k : ℕ)
    (c : (integralSingularChains X).X (n + 1)) :
    (integralSingularChains X).d (n + 1) n (integralSingularSubdivisionIterate (n + 1) k c) =
      integralSingularSubdivisionIterate n k ((integralSingularChains X).d (n + 1) n c) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [integralSingularSubdivisionIterate_succ]
    have h := LinearMap.congr_fun (integralSingularSubdivision_boundary n)
      (integralSingularSubdivisionIterate (n + 1) k c)
    change (integralSingularChains X).d (n + 1) n
      (integralSingularSubdivision (n + 1) (integralSingularSubdivisionIterate (n + 1) k c)) =
        integralSingularSubdivision n ((integralSingularChains X).d (n + 1) n
          (integralSingularSubdivisionIterate (n + 1) k c)) at h
    rw [h, ih, integralSingularSubdivisionIterate_succ]

/-- Iteration retains every original subspace carrier. -/
theorem integralSingularSubdivisionIterate_mem (n k : ℕ) (A : Set X)
    {c : (integralSingularChains X).X n} (hc : c ∈ integralSingularChainsIn n A) :
    integralSingularSubdivisionIterate n k c ∈ integralSingularChainsIn n A := by
  induction k with
  | zero => exact hc
  | succ k ih =>
    rw [integralSingularSubdivisionIterate_succ]
    exact integralSingularSubdivision_mem n A ih

/-- Iteration retains original smallness for the SAME family. -/
theorem integralSingularSubdivisionIterate_small (n k : ℕ) (U : ι → Set X)
    {c : (integralSingularChains X).X n} (hc : c ∈ integralSingularSmallChains n U) :
    integralSingularSubdivisionIterate n k c ∈ integralSingularSmallChains n U := by
  induction k with
  | zero => exact hc
  | succ k ih =>
    rw [integralSingularSubdivisionIterate_succ]
    exact integralSingularSubdivision_small n U ih

/-- On original affine chains in a convex carrier, the full iterate is
exactly the SAME geometrically shrinking affine iterate. -/
theorem integralSingularSubdivisionIterate_affine {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (n k : ℕ) {A : Set E} (hA : Convex ℝ A)
    {c : (integralSingularChains E).X n} (hc : c ∈ affineSingularChainsIn n A) :
    integralSingularSubdivisionIterate n k c = affineSubdivisionIterate n k c := by
  obtain ⟨δ, _, hcδ⟩ := affineSingularChainsIn_exists_mesh n A hc
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [integralSingularSubdivisionIterate_succ, ih, affineSubdivisionIterate_succ]
    exact integralSingularSubdivision_affine n A
      (affineSingularMesh_le n A _ (affineSubdivisionIterate_mesh n k hA δ hcδ))

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SingularSubdivisionIteration.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SubdivisionIterationHomotopy.lean ======
section


/-! # The same explicit homotopy for every subdivision iterate -/

noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module

universe u v

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X] {ι : Type v}

/-- The finite telescoping sum of the SAME subdivision homotopy on
successive original subdivisions. -/
def integralSingularSubdivisionIterateHomotopy (n k : ℕ) :
    (integralSingularChains X).X n →ₗ[ℤ] (integralSingularChains X).X (n + 1) :=
  match k with
  | 0 => 0
  | k + 1 => integralSingularSubdivisionIterateHomotopy n k +
      (integralSingularSubdivisionHomotopy n).comp (integralSingularSubdivisionIterate n k)

/-- The explicit telescoping boundary equation on every original chain. -/
theorem integralSingularSubdivisionIterateHomotopy_boundary (n k : ℕ)
    (c : (integralSingularChains X).X (n + 1)) :
    (integralSingularChains X).d (n + 2) (n + 1)
      (integralSingularSubdivisionIterateHomotopy (n + 1) k c) =
        c - integralSingularSubdivisionIterate (n + 1) k c -
          integralSingularSubdivisionIterateHomotopy n k ((integralSingularChains X).d (n + 1) n c) := by
  induction k with
  | zero =>
    change (integralSingularChains X).d (n + 2) (n + 1) 0 = c - c - 0
    simp only [map_zero, sub_self]
  | succ k ih =>
    simp only [integralSingularSubdivisionIterateHomotopy, LinearMap.add_apply, LinearMap.comp_apply,
      map_add] at ih ⊢
    rw [ih]
    have h := LinearMap.congr_fun (integralSingularSubdivisionHomotopy_boundary n)
      (integralSingularSubdivisionIterate (n + 1) k c)
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply] at h
    rw [h, integralSingularSubdivisionIterate_boundary, integralSingularSubdivisionIterate_succ]
    abel

/-- Each original cycle is homologous to its SAME k-fold subdivision
by this specified bounding chain. -/
theorem integralSingularSubdivisionIterateHomotopy_cycle (n k : ℕ)
    (c : (integralSingularChains X).X (n + 1)) (hc : (integralSingularChains X).d (n + 1) n c = 0) :
    (integralSingularChains X).d (n + 2) (n + 1)
      (integralSingularSubdivisionIterateHomotopy (n + 1) k c) =
        c - integralSingularSubdivisionIterate (n + 1) k c := by
  rw [integralSingularSubdivisionIterateHomotopy_boundary, hc, map_zero, sub_zero]

/-- This SAME iterated homotopy retains each actual subspace carrier. -/
theorem integralSingularSubdivisionIterateHomotopy_mem (n k : ℕ) (A : Set X)
    {c : (integralSingularChains X).X n} (hc : c ∈ integralSingularChainsIn n A) :
    integralSingularSubdivisionIterateHomotopy n k c ∈ integralSingularChainsIn (n + 1) A := by
  induction k with
  | zero => exact Submodule.zero_mem _
  | succ k ih =>
    exact Submodule.add_mem _ ih (integralSingularSubdivisionHomotopy_mem n A
      (integralSingularSubdivisionIterate_mem n k A hc))

/-- For an original small cycle, its explicit comparison chain is itself
small for the SAME family, at every iteration. -/
theorem integralSingularSubdivisionIterateHomotopy_small (n k : ℕ) (U : ι → Set X)
    {c : (integralSingularChains X).X n} (hc : c ∈ integralSingularSmallChains n U) :
    integralSingularSubdivisionIterateHomotopy n k c ∈ integralSingularSmallChains (n + 1) U := by
  induction k with
  | zero => exact Submodule.zero_mem _
  | succ k ih =>
    exact Submodule.add_mem _ ih (integralSingularSubdivisionHomotopy_small n U
      (integralSingularSubdivisionIterate_small n k U hc))

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SubdivisionIterationHomotopy.lean ======
