-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/External/CanonicalTopology/Topology/Homology/AffineSimplex.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homology/AffineChains.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homology/AffineCones.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homology/AffineCarriers.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homology/AffineZeroCone.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homology/AffineSubdivision.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Normed.Module.Convex
import Submission.DG.External.CanonicalTopology.Topology.Homology.SimplexMaps
import Mathlib.Data.Fin.Tuple.Basic
import Submission.DG.External.CanonicalTopology.Topology.Homology.ChainSupport
import Submission.DG.External.CanonicalTopology.Topology.Homology.Augmentation

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/AffineSimplex.lean ======
section


/-! # Actual affine singular simplices and their original faces -/

noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module
open scoped Simplicial

universe u

namespace DifferentialGeometry.Topology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual barycentric affine simplex with the specified ordered vertices. -/
def affineSimplexMap {ι : Type*} [Fintype ι] (v : ι → E) : C(Convexity.StdSimplex ℝ ι, E) :=
  ⟨fun t => ∑ i, t.weights i • v i,
    continuous_finsetSum _ (fun i _ =>
      (Convexity.StdSimplex.continuous_weights_apply ℝ i).smul continuous_const)⟩

/-- Its original barycentric vertex evaluates to the specified vertex. -/
theorem affineSimplexMap_vertex {ι : Type*} [Fintype ι]
    (v : ι → E) (i : ι) : affineSimplexMap v (Convexity.StdSimplex.single i) = v i := by
  classical
  change ∑ j, (Finsupp.single i (1 : ℝ)) j • v j = v i
  simp [Finsupp.single_apply]

/-- Every point of the actual affine simplex lies in the convex hull of
its original vertices. -/
theorem affineSimplexMap_mem_convexHull {ι : Type*} [Fintype ι] (v : ι → E)
    (t : Convexity.StdSimplex ℝ ι) : affineSimplexMap v t ∈ convexHull ℝ (range v) :=
  (convex_convexHull ℝ (range v)).sum_mem (fun i _ => t.weights_nonneg i) t.total_of_fintype
    (fun i _ => subset_convexHull ℝ (range v) ⟨i, rfl⟩)

/-- The affine simplex respects the original barycentric pushforward for
every map of its finite vertex sets. -/
theorem affineSimplexMap_map {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : ι → κ) (v : κ → E) (t : Convexity.StdSimplex ℝ ι) :
    affineSimplexMap v (Convexity.StdSimplex.map f t) = affineSimplexMap (v ∘ f) t := by
  classical
  change (∑ j, (t.weights.mapDomain f) j • v j) = ∑ i, t.weights i • v (f i)
  calc
    (∑ j, (t.weights.mapDomain f) j • v j) =
        (t.weights.mapDomain f).sum (fun j r => r • v j) :=
      (Finsupp.sum_fintype (t.weights.mapDomain f) (fun j r => r • v j)
        (fun _ => zero_smul ℝ _)).symm
    _ = t.weights.sum (fun i r => r • v (f i)) :=
      Finsupp.sum_mapDomain_index (fun _ => zero_smul ℝ _) (fun _ _ _ => add_smul _ _ _)
    _ = ∑ i, t.weights i • v (f i) := Finsupp.sum_fintype _ _ (by simp)

/-- The same affine map as an original singular simplex. -/
def affineSingularSimplex (n : ℕ) (v : Fin (n + 1) → E) : integralSingularSimplex n E :=
  (integralSingularSimplexEquiv n E).symm (affineSimplexMap v)

/-- Its original ordered face deletes exactly that same vertex. -/
theorem affineSingularSimplex_face (n : ℕ) (v : Fin (n + 2) → E) (i : Fin (n + 2)) :
    (TopCat.toSSet.obj (TopCat.of E)).δ i (affineSingularSimplex (n + 1) v) =
      affineSingularSimplex n (v ∘ i.succAbove) := by
  apply (integralSingularSimplexEquiv n E).injective
  apply ContinuousMap.ext
  intro t
  change (TopCat.of E).toSSetObjEquiv _ ((TopCat.toSSet.obj (TopCat.of E)).δ i
    (affineSingularSimplex (n + 1) v)) t = _
  rw [TopCat.toSSetObjEquiv_δ_apply]
  change integralSingularSimplexEquiv (n + 1) E
    ((integralSingularSimplexEquiv (n + 1) E).symm (affineSimplexMap v))
      (Convexity.StdSimplex.map i.succAbove t) =
    integralSingularSimplexEquiv n E ((integralSingularSimplexEquiv n E).symm
      (affineSimplexMap (v ∘ i.succAbove))) t
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact affineSimplexMap_map i.succAbove v t

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/AffineSimplex.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/AffineChains.lean ======
section


/-! # Original affine chains and the ordered cone boundary -/

noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module
open scoped Simplicial

universe u

namespace DifferentialGeometry.Topology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Ordered vertices determine their actual coefficient-one affine chain. -/
def affineSingularChain (n : ℕ) (v : Fin (n + 1) → E) : (integralSingularChains E).X n :=
  integralSimplexChain n (affineSingularSimplex n v)

/-- The original alternating boundary deletes each ordered vertex. -/
theorem affineSingularChain_boundary (n : ℕ) (v : Fin (n + 2) → E) :
    (integralSingularChains E).d (n + 1) n (affineSingularChain (n + 1) v) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • affineSingularChain n (v ∘ i.succAbove) := by
  unfold affineSingularChain
  rw [integralSimplexChain_boundary]
  simp only [affineSingularSimplex_face]

/-- Distinct ordered vertex lists give distinct actual affine simplices. -/
theorem affineSingularSimplex_injective (n : ℕ) :
    Function.Injective (affineSingularSimplex (E := E) n) := by
  intro v w h
  have he := congrArg (integralSingularSimplexEquiv n E) h
  change integralSingularSimplexEquiv n E ((integralSingularSimplexEquiv n E).symm
    (affineSimplexMap v)) = integralSingularSimplexEquiv n E
      ((integralSingularSimplexEquiv n E).symm (affineSimplexMap w)) at he
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at he
  funext i
  simpa only [affineSimplexMap_vertex] using congrArg
    (fun F : C(Convexity.StdSimplex ℝ (Fin (n + 1)), E) => F (Convexity.StdSimplex.single i)) he

/-- The actual cone with a new first vertex has the original face as its
zeroth face and the negatively signed cones of the original remaining faces. -/
theorem affineSingularChain_cone_boundary (n : ℕ) (a : E) (v : Fin (n + 2) → E) :
    (integralSingularChains E).d (n + 2) (n + 1)
        (affineSingularChain (n + 2) (Fin.cons a v)) =
      affineSingularChain (n + 1) v -
        ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
          affineSingularChain (n + 1) (Fin.cons a (v ∘ i.succAbove)) := by
  rw [affineSingularChain_boundary, Fin.sum_univ_succ]
  have hzero : Fin.cons a v ∘ (0 : Fin (n + 3)).succAbove = v := by
    funext i
    simp
  rw [hzero]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ,
    Fin.cons_comp_succ_succAbove, pow_succ, mul_neg_one]
  have hn (k : ℤ) (c : (integralSingularChains E).X (n + 1)) : (-k) • c = -(k • c) :=
    neg_zsmul c k
  simp only [hn]
  rw [Finset.sum_neg_distrib, sub_eq_add_neg]
  rfl

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/AffineChains.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/AffineCones.lean ======
section


/-! # Linear cones on actual affine singular chains -/

noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module
open scoped Simplicial

universe u

namespace DifferentialGeometry.Topology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Cone an original simplex when it is affine. The ordered vertex list
is determined by that actual simplex; other basis elements are sent to zero. -/
def affineSingularConeBasis (n : ℕ) (a : E) (σ : integralSingularSimplex n E) :
    (integralSingularChains E).X (n + 1) := by
  classical
  exact if h : ∃ v, affineSingularSimplex n v = σ then
    affineSingularChain (n + 1) (Fin.cons a h.choose) else 0

/-- On an affine simplex the cone uses its SAME original ordered vertices. -/
theorem affineSingularConeBasis_affine (n : ℕ) (a : E) (v : Fin (n + 1) → E) :
    affineSingularConeBasis n a (affineSingularSimplex n v) =
      affineSingularChain (n + 1) (Fin.cons a v) := by
  classical
  unfold affineSingularConeBasis
  let h : ∃ w, affineSingularSimplex n w = affineSingularSimplex n v := ⟨v, rfl⟩
  rw [dite_eq_left h, affineSingularSimplex_injective n h.choose_spec]

/-- Extend the actual affine cones linearly on the original singular basis. -/
def affineSingularCone (n : ℕ) (a : E) :
    (integralSingularChains E).X n →ₗ[ℤ] (integralSingularChains E).X (n + 1) :=
  (integralSingularChainBasis n E).constr (M' := (integralSingularChains E).X (n + 1)) ℕ
    (affineSingularConeBasis n a)

/-- The linear extension agrees exactly on every original affine generator. -/
theorem affineSingularCone_affine (n : ℕ) (a : E) (v : Fin (n + 1) → E) :
    affineSingularCone n a (affineSingularChain n v) =
      affineSingularChain (n + 1) (Fin.cons a v) := by
  change affineSingularCone n a (integralSimplexChain n (affineSingularSimplex n v)) = _
  rw [← integralSingularChainBasis_apply]
  exact ((integralSingularChainBasis n E).constr_basis ℕ _ (affineSingularSimplex n v)).trans
    (affineSingularConeBasis_affine n a v)

/-- The cone identity on each original positive-dimensional affine generator. -/
theorem affineSingularCone_boundary_affine (n : ℕ) (a : E) (v : Fin (n + 2) → E) :
    (integralSingularChains E).d (n + 2) (n + 1)
      (affineSingularCone (n + 1) a (affineSingularChain (n + 1) v)) =
        affineSingularChain (n + 1) v - affineSingularCone n a
          ((integralSingularChains E).d (n + 1) n (affineSingularChain (n + 1) v)) := by
  rw [affineSingularCone_affine, affineSingularChain_cone_boundary,
    affineSingularChain_boundary, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul, affineSingularCone_affine]

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/AffineCones.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/AffineCarriers.lean ======
section


/-! # Affine chain carriers inside the original singular complex -/

noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module
open scoped Simplicial

universe u

namespace DifferentialGeometry.Topology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Original affine chains with ordered vertices in A. -/
def affineSingularChainsIn (n : ℕ) (A : Set E) :
    Submodule ℤ ((integralSingularChains E).X n) :=
  Submodule.span ℤ {c | ∃ v : Fin (n + 1) → E,
    (∀ i, v i ∈ A) ∧ c = affineSingularChain n v}

/-- Every original affine generator with those vertices belongs to its carrier. -/
theorem affineSingularChain_mem (n : ℕ) (A : Set E) (v : Fin (n + 1) → E)
    (hv : ∀ i, v i ∈ A) : affineSingularChain n v ∈ affineSingularChainsIn n A :=
  Submodule.subset_span ⟨v, hv, rfl⟩

/-- In a convex carrier, the original affine chain is an actual singular
chain carried by that same subspace. -/
theorem affineSingularChainsIn_le (n : ℕ) {A : Set E} (hA : Convex ℝ A) :
    affineSingularChainsIn n A ≤ integralSingularChainsIn n A := by
  apply Submodule.span_le.mpr
  rintro c ⟨v, hv, rfl⟩
  apply Submodule.subset_span
  refine ⟨affineSingularSimplex n v, ?_, rfl⟩
  rintro _ ⟨t, rfl⟩
  change integralSingularSimplexEquiv n E ((integralSingularSimplexEquiv n E).symm
    (affineSimplexMap v)) t ∈ A
  rw [Equiv.apply_symm_apply]
  exact (convexHull_min (range_subset_iff.mpr hv) hA) (affineSimplexMap_mem_convexHull v t)

/-- The original boundary preserves the specified vertex carrier. -/
theorem affineSingularChainsIn_boundary (n : ℕ) (A : Set E)
    {c : (integralSingularChains E).X (n + 1)} (hc : c ∈ affineSingularChainsIn (n + 1) A) :
    (integralSingularChains E).d (n + 1) n c ∈ affineSingularChainsIn n A := by
  have h : affineSingularChainsIn (n + 1) A ≤
      Submodule.comap ((integralSingularChains E).d (n + 1) n).hom (affineSingularChainsIn n A) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v, hv, rfl⟩
    change (integralSingularChains E).d (n + 1) n (affineSingularChain (n + 1) v) ∈ affineSingularChainsIn n A
    rw [affineSingularChain_boundary]
    exact Submodule.sum_mem (affineSingularChainsIn n A) (fun i _ =>
      (affineSingularChainsIn n A).toAddSubgroup.zsmul_mem
        (affineSingularChain_mem n A (v ∘ i.succAbove) (fun j => hv _)) _)
  exact h hc

/-- Coning to a vertex in A preserves the SAME original affine carrier. -/
theorem affineSingularCone_mem (n : ℕ) {A : Set E} {a : E} (ha : a ∈ A)
    {c : (integralSingularChains E).X n} (hc : c ∈ affineSingularChainsIn n A) :
    affineSingularCone n a c ∈ affineSingularChainsIn (n + 1) A := by
  have h : affineSingularChainsIn n A ≤
      Submodule.comap (affineSingularCone n a) (affineSingularChainsIn (n + 1) A) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v, hv, rfl⟩
    change affineSingularCone n a (affineSingularChain n v) ∈ affineSingularChainsIn (n + 1) A
    rw [affineSingularCone_affine]
    exact affineSingularChain_mem (n + 1) A (Fin.cons a v) (Fin.cases ha hv)
  exact h hc

/-- The exact cone identity extends to every original affine chain in
positive degrees by linearity. -/
theorem affineSingularCone_boundary (n : ℕ) (a : E) (A : Set E)
    {c : (integralSingularChains E).X (n + 1)} (hc : c ∈ affineSingularChainsIn (n + 1) A) :
    (integralSingularChains E).d (n + 2) (n + 1) (affineSingularCone (n + 1) a c) =
      c - affineSingularCone n a ((integralSingularChains E).d (n + 1) n c) := by
  let F := ((integralSingularChains E).d (n + 2) (n + 1)).hom.comp (affineSingularCone (n + 1) a) -
    (LinearMap.id - (affineSingularCone n a).comp ((integralSingularChains E).d (n + 1) n).hom)
  have h : affineSingularChainsIn (n + 1) A ≤ LinearMap.ker F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v, _, rfl⟩
    change F (affineSingularChain (n + 1) v) = 0
    exact sub_eq_zero.mpr (affineSingularCone_boundary_affine n a v)
  exact sub_eq_zero.mp (h hc)

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/AffineCarriers.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/AffineZeroCone.lean ======
section


/-! # The augmented degree-zero identity for the original affine cone -/

noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module
open scoped Simplicial

universe u

namespace DifferentialGeometry.Topology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The original augmentation times the original vertex at a. -/
def affineSingularAugmentationChain (a : E) :
    (integralSingularChains E).X 0 →ₗ[ℤ] (integralSingularChains E).X 0 where
  toFun c := integralSingularAugmentation c • affineSingularChain 0 (fun _ => a)
  map_add' c d := by rw [map_add, add_zsmul]
  map_smul' k c := by
    have hε := integralSingularAugmentation.map_smul k c
    change integralSingularAugmentation _ = k * integralSingularAugmentation c at hε
    rw [hε]
    exact (mul_zsmul _ _ _).trans
      (int_smul_eq_zsmul ((integralSingularChains E).X 0).isModule k _).symm


/-- On each original vertex this is the same unit vertex at a. -/
theorem affineSingularAugmentationChain_affine (a : E) (v : Fin 1 → E) :
    affineSingularAugmentationChain a (affineSingularChain 0 v) =
      affineSingularChain 0 (fun _ => a) := by
  change integralSingularAugmentation (integralSimplexChain 0 (affineSingularSimplex 0 v)) •
    affineSingularChain 0 (fun _ => a) = _
  rw [integralSingularAugmentation_simplex, one_zsmul]

/-- The actual edge from a to the original vertex has boundary vertex minus a. -/
theorem affineSingularCone_boundary_zero_affine (a : E) (v : Fin 1 → E) :
    (integralSingularChains E).d 1 0 (affineSingularCone 0 a (affineSingularChain 0 v)) =
      affineSingularChain 0 v - affineSingularAugmentationChain a (affineSingularChain 0 v) := by
  rw [affineSingularAugmentationChain_affine, affineSingularCone_affine,
    affineSingularChain_boundary, Fin.sum_univ_two]
  have h0 : Fin.cons a v ∘ (0 : Fin 2).succAbove = v := by funext i; simp
  have h1 : Fin.cons a v ∘ (1 : Fin 2).succAbove = fun _ : Fin 1 => a := by
    funext i
    fin_cases i
    rfl
  rw [h0, h1]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_one_zsmul,
    sub_eq_add_neg]

/-- The actual augmented cone identity on every affine zero-chain. -/
theorem affineSingularCone_boundary_zero (a : E) (A : Set E)
    {c : (integralSingularChains E).X 0} (hc : c ∈ affineSingularChainsIn 0 A) :
    (integralSingularChains E).d 1 0 (affineSingularCone 0 a c) =
      c - affineSingularAugmentationChain a c := by
  let F := ((integralSingularChains E).d 1 0).hom.comp (affineSingularCone 0 a) -
    (LinearMap.id - affineSingularAugmentationChain a)
  have h : affineSingularChainsIn 0 A ≤ LinearMap.ker F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v, _, rfl⟩
    change F (affineSingularChain 0 v) = 0
    exact sub_eq_zero.mpr (affineSingularCone_boundary_zero_affine a v)
  exact sub_eq_zero.mp (h hc)

/-- An affine zero-chain of total coefficient zero bounds its same cone. -/
theorem affineSingularCone_bounds_zero (a : E) (A : Set E)
    {c : (integralSingularChains E).X 0} (hc : c ∈ affineSingularChainsIn 0 A)
    (hε : integralSingularAugmentation c = 0) :
    (integralSingularChains E).d 1 0 (affineSingularCone 0 a c) = c := by
  rw [affineSingularCone_boundary_zero a A hc]
  have h : affineSingularAugmentationChain a c = 0 := by
    change integralSingularAugmentation c • affineSingularChain 0 (fun _ => a) = 0
    rw [hε, zero_zsmul]
  rw [h, sub_zero]

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/AffineZeroCone.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/AffineSubdivision.lean ======
section


/-! # Barycentric subdivision of the original affine singular chains -/

noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module
open scoped Simplicial

universe u

namespace DifferentialGeometry.Topology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual barycenter of the specified original ordered vertices. -/
def affineSimplexBarycenter (n : ℕ) (v : Fin (n + 1) → E) : E :=
  affineSimplexMap v Convexity.StdSimplex.barycenter

/-- This barycenter lies in every convex carrier of the original vertices. -/
theorem affineSimplexBarycenter_mem (n : ℕ) (v : Fin (n + 1) → E)
    {A : Set E} (hA : Convex ℝ A) (hv : ∀ i, v i ∈ A) : affineSimplexBarycenter n v ∈ A :=
  convexHull_min (range_subset_iff.mpr hv) hA (affineSimplexMap_mem_convexHull v _)

/-- Recursive barycentric subdivision: cone the subdivided original
boundary to the same simplex's actual barycenter. It acts on the original
chain groups and sends nonaffine basis simplices to zero in positive degrees. -/
def affineSingularSubdivision (n : ℕ) :
    (integralSingularChains E).X n →ₗ[ℤ] (integralSingularChains E).X n :=
  match n with
  | 0 => LinearMap.id
  | n + 1 => by
    classical
    exact (integralSingularChainBasis (n + 1) E).constr
      (M' := (integralSingularChains E).X (n + 1)) ℕ (fun σ =>
        if h : ∃ v, affineSingularSimplex (n + 1) v = σ then
          affineSingularCone n (affineSimplexBarycenter (n + 1) h.choose)
            (affineSingularSubdivision n ((integralSingularChains E).d (n + 1) n
              (integralSimplexChain (n + 1) σ))) else 0)

/-- Degree-zero subdivision is the original identity. -/
theorem affineSingularSubdivision_zero (c : (integralSingularChains E).X 0) :
    affineSingularSubdivision 0 c = c := rfl

/-- The recursion on an affine generator uses its exact original vertices
and boundary, independently of the proof that it is affine. -/
theorem affineSingularSubdivision_succ (n : ℕ) (v : Fin (n + 2) → E) :
    affineSingularSubdivision (n + 1) (affineSingularChain (n + 1) v) =
      affineSingularCone n (affineSimplexBarycenter (n + 1) v)
        (affineSingularSubdivision n ((integralSingularChains E).d (n + 1) n
          (affineSingularChain (n + 1) v))) := by
  classical
  rw [affineSingularSubdivision]
  change ((integralSingularChainBasis (n + 1) E).constr
    (M' := (integralSingularChains E).X (n + 1)) ℕ _)
      (integralSimplexChain (n + 1) (affineSingularSimplex (n + 1) v)) = _
  rw [← integralSingularChainBasis_apply, Basis.constr_basis]
  let h : ∃ w, affineSingularSimplex (n + 1) w = affineSingularSimplex (n + 1) v := ⟨v, rfl⟩
  rw [dite_eq_left h, affineSingularSimplex_injective (n + 1) h.choose_spec]
  rfl

/-- Subdivision preserves the same actual convex carrier in every degree. -/
theorem affineSingularSubdivision_mem (n : ℕ) {A : Set E} (hA : Convex ℝ A)
    {c : (integralSingularChains E).X n} (hc : c ∈ affineSingularChainsIn n A) :
    affineSingularSubdivision n c ∈ affineSingularChainsIn n A := by
  induction n with
  | zero => exact hc
  | succ n ih =>
    have h : affineSingularChainsIn (n + 1) A ≤
        Submodule.comap (affineSingularSubdivision (n + 1)) (affineSingularChainsIn (n + 1) A) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨v, hv, rfl⟩
      change affineSingularSubdivision (n + 1) (affineSingularChain (n + 1) v) ∈
        affineSingularChainsIn (n + 1) A
      rw [affineSingularSubdivision_succ]
      exact affineSingularCone_mem n (affineSimplexBarycenter_mem (n + 1) v hA hv)
        (ih (affineSingularChainsIn_boundary n A (affineSingularChain_mem (n + 1) A v hv)))
    exact h hc

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/AffineSubdivision.lean ======
