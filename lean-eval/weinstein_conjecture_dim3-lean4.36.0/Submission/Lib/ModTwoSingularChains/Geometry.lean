/-
Copyright (c) 2026 Boris Alexeev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

-- Adapted from: lean-pool:HopfProblem

/-!
Coordinate simplices and affine singular simplices.

Adapted from the private simplex and subdivision development in
`LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris`
(LeanPool/HopfProblem/HomologyTheory/SingularMayerVietoris.lean).
-/

noncomputable section

namespace Submission.Lib.ModTwoSingularChains

open Set Function Filter Topology

section SimplexSet

variable (S : Type*) (ι : Type*) [Semiring S] [PartialOrder S] [Fintype ι]

/-- The vectors of `ι → S` with nonnegative coordinates summing to `1`. -/
def SimplexSet : Set (ι → S) :=
  { f | (∀ x, 0 ≤ f x) ∧ ∑ x, f x = 1 }

theorem SimplexSet.convex [IsOrderedRing S] : Convex S (SimplexSet S ι) := by
  refine fun f hf g hg a b ha hb hab => ⟨fun x => ?_, ?_⟩
  · apply_rules [add_nonneg, mul_nonneg, hf.1, hg.1]
  · simp_rw [Pi.add_apply, Pi.smul_apply]
    rwa [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, hf.2, hg.2, smul_eq_mul,
      smul_eq_mul, mul_one, mul_one]

variable {S ι}

theorem SimplexSet.mem_Icc [IsOrderedAddMonoid S] {f : ι → S} (hf : f ∈ SimplexSet S ι)
    (x : ι) : f x ∈ Set.Icc (0 : S) 1 :=
  ⟨hf.1 x, hf.2 ▸ Finset.single_le_sum (fun y _ => hf.1 y) (Finset.mem_univ x)⟩

theorem SimplexSet.single_mem [DecidableEq ι] [ZeroLEOneClass S] (i : ι) :
    Pi.single i 1 ∈ SimplexSet S ι :=
  ⟨le_update_iff.2 ⟨zero_le_one, fun _ _ => le_rfl⟩, by simp⟩

namespace SimplexSet

scoped instance : FunLike (SimplexSet S ι) ι S where
  coe s := s.val
  coe_injective := Subtype.val_injective

@[local ext high]
theorem ext {s t : SimplexSet S ι} (h : (s : ι → S) = t) : s = t :=
  Subtype.ext h

@[local simp]
theorem zero_le (s : SimplexSet S ι) (x : ι) : 0 ≤ s x :=
  s.2.1 x

@[local simp]
theorem sum_eq_one (s : SimplexSet S ι) : ∑ x, s x = 1 :=
  s.2.2

@[local simp]
theorem add_eq_one (s : SimplexSet S (Fin 2)) : s 0 + s 1 = 1 := by
  simpa only [Fin.sum_univ_two] using sum_eq_one s

section OrderedRing

variable [IsOrderedRing S] {κ : Type*} [Fintype κ]

@[local simp]
theorem le_one (s : SimplexSet S ι) (x : ι) : s x ≤ 1 := by
  rw [← sum_eq_one s]
  exact Finset.single_le_sum (by simp) (by simp)

theorem image_linearMap (f : ι → κ) :
    Set.image (FunOnFinite.linearMap S S f) (SimplexSet S ι) ⊆ SimplexSet S κ := by
  classical
  rintro _ ⟨s, ⟨hs₀, hs₁⟩, rfl⟩
  refine ⟨fun y => ?_, ?_⟩
  · rw [FunOnFinite.linearMap_apply_apply]
    exact Finset.sum_nonneg (by aesop)
  · simp only [FunOnFinite.linearMap_apply_apply, ← hs₁]
    exact Finset.sum_fiberwise Finset.univ f s

/-- The map of simplices induced by a map of index types. -/
noncomputable def map (f : ι → κ) (s : SimplexSet S ι) : SimplexSet S κ :=
  ⟨FunOnFinite.linearMap S S f s, image_linearMap f (by aesop)⟩

@[local simp]
theorem map_coe (f : ι → κ) (s : SimplexSet S ι) :
    ⇑(map f s) = FunOnFinite.linearMap S S f s :=
  rfl

theorem map_comp_apply {μ : Type*} [Fintype μ] (f : ι → κ) (g : κ → μ)
    (x : SimplexSet S ι) : map g (map f x) = map (g.comp f) x := by
  ext
  simp [FunOnFinite.linearMap_comp]

/-- The vertex of the simplex at index `x`. -/
abbrev vertex [DecidableEq ι] (x : ι) : SimplexSet S ι :=
  ⟨Pi.single x 1, single_mem x⟩

@[local simp]
theorem vertex_coe [DecidableEq ι] (x : ι) : ⇑(vertex (S := S) x) = Pi.single x 1 :=
  rfl

@[local simp]
theorem map_vertex [DecidableEq ι] [DecidableEq κ] (f : ι → κ) (x : ι) :
    map (S := S) f (vertex x) = vertex (f x) := by
  aesop

theorem continuous_map [TopologicalSpace S] [IsTopologicalSemiring S] (f : ι → κ) :
    Continuous (map (S := S) f) :=
  Continuous.subtype_mk ((FunOnFinite.continuous_linearMap S S f).comp continuous_induced_dom) _

theorem vertex_injective [Nontrivial S] [DecidableEq ι] :
    Function.Injective (vertex (S := S) (ι := ι)) := by
  intro x y h
  replace h := DFunLike.congr_fun h x
  by_contra!
  simp [Pi.single_eq_of_ne this] at h

scoped instance [Nonempty ι] : Nonempty (SimplexSet S ι) := by
  classical
  exact ⟨vertex (Classical.arbitrary _)⟩

scoped instance [Subsingleton ι] : Subsingleton (SimplexSet S ι) where
  allEq s t := by
    ext i
    have (u : SimplexSet S ι) : u i = 1 := by
      rw [← sum_eq_one u, Finset.sum_eq_single i _ (by simp)]
      intro j _ hj
      exact (hj (Subsingleton.elim j i)).elim
    simp [this]

scoped instance [Unique ι] : Unique (SimplexSet S ι) where
  default := ⟨1, by simp, by simp⟩
  uniq := by subsingleton

@[local simp]
theorem eq_one_of_unique [Unique ι] (s : SimplexSet S ι) (x : ι) : s x = 1 := by
  obtain rfl : s = default := by subsingleton
  rfl

end OrderedRing

section Real

variable (ι)

theorem isClosed : IsClosed (SimplexSet ℝ ι) := by
  have : SimplexSet ℝ ι = (⋂ x, { f | 0 ≤ f x }) ∩ { f | ∑ x, f x = 1 } := by
    ext f
    simp only [SimplexSet, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [this]
  apply IsClosed.inter
  · apply isClosed_iInter
    exact fun i => isClosed_le continuous_const (continuous_apply i)
  · exact isClosed_eq (by fun_prop) continuous_const

theorem subset_Icc : SimplexSet ℝ ι ⊆ Set.Icc 0 1 := by
  intro f h
  rw [← Set.pi_univ_Icc, Set.univ_pi_eq_iInter, Set.mem_iInter]
  simpa using fun i => mem_Icc h i

scoped instance : CompactSpace (SimplexSet ℝ ι) :=
  isCompact_iff_compactSpace.mp <|
    IsCompact.of_isClosed_subset isCompact_Icc (isClosed ι) (subset_Icc ι)

theorem subset_closedBall : SimplexSet ℝ ι ⊆ Metric.closedBall 0 1 := fun f hf => by
  rw [Metric.mem_closedBall, dist_pi_le_iff zero_le_one]
  intro x
  rw [Pi.zero_apply, Real.dist_0_eq_abs, abs_of_nonneg <| hf.1 x]
  exact (mem_Icc hf x).2

theorem isBounded : Bornology.IsBounded (SimplexSet ℝ ι) :=
  (Metric.isBounded_iff_subset_closedBall 0).2 ⟨1, subset_closedBall ι⟩

scoped instance [Nonempty ι] : PathConnectedSpace (SimplexSet ℝ ι) :=
  isPathConnected_iff_pathConnectedSpace.1 <|
    (convex ℝ ι).isPathConnected (by
      classical
      exact ⟨_, single_mem (Classical.arbitrary ι)⟩)

variable {ι}

theorem diam_le : Metric.diam (SimplexSet ℝ ι) ≤ 1 :=
  Metric.diam_le_of_forall_dist_le zero_le_one fun x hx y hy =>
    (dist_pi_le_iff zero_le_one).2 fun i => by
      have hx := mem_Icc hx i
      have hy := mem_Icc hy i
      grind [Real.dist_eq]

/-- The barycenter of the simplex. -/
noncomputable def barycenter [Nonempty ι] : SimplexSet ℝ ι :=
  ⟨fun _ => (Fintype.card ι : ℝ)⁻¹, by simp [SimplexSet]⟩

@[local simp]
theorem barycenter_apply [Nonempty ι] (x : ι) :
    (barycenter : SimplexSet ℝ ι).val x = (Fintype.card ι : ℝ)⁻¹ :=
  rfl

end Real
end SimplexSet
end SimplexSet
open scoped SimplexSet
abbrev Simplex (n : ℕ) :=
  SimplexSet ℝ (Fin (n + 1))

def simplexFace (n : ℕ) (i : Fin (n + 2)) : C(Simplex n, Simplex (n + 1)) :=
  ⟨SimplexSet.map (SimplexCategory.δ i).toOrderHom,
    SimplexSet.continuous_map (SimplexCategory.δ i).toOrderHom⟩

theorem simplexFace_apply (n : ℕ) (i : Fin (n + 2)) (s : Simplex n) :
    simplexFace n i s = SimplexSet.map i.succAbove s :=
  rfl


@[local simp]
theorem simplexFace_apply_self (n : ℕ) (i : Fin (n + 2)) (s : Simplex n) :
    simplexFace n i s i = 0 := by
  change FunOnFinite.linearMap ℝ ℝ i.succAbove (s : Fin (n + 1) → ℝ) i = 0
  rw [FunOnFinite.linearMap_apply_apply]
  apply Finset.sum_eq_zero
  intro k hk
  exact False.elim (Fin.succAbove_ne i k (Finset.mem_filter.mp hk).2)

@[local simp]
theorem simplexFace_apply_succAbove (n : ℕ) (i : Fin (n + 2)) (s : Simplex n)
    (k : Fin (n + 1)) : simplexFace n i s (i.succAbove k) = s k := by
  change FunOnFinite.linearMap ℝ ℝ i.succAbove (s : Fin (n + 1) → ℝ) (i.succAbove k) = s k
  simp [FunOnFinite.linearMap_apply_apply, Fin.succAbove_right_injective.eq_iff,
    Finset.sum_filter]

def
    affineSimplex {n p : ℕ} (v : Fin (n + 1) → Simplex p) :
    C(Simplex n, Simplex p)
    where
  toFun
    t :=
    ⟨∑ i, t i • (v i : Fin (p + 1) → ℝ),
      (SimplexSet.convex ℝ (Fin (p + 1))).sum_mem (fun i _ => SimplexSet.zero_le t i)
        (SimplexSet.sum_eq_one t) (fun i _ => (v i).property)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact
      continuous_finsetSum _
        (fun i _ => ((continuous_apply i).comp continuous_subtype_val).smul continuous_const)

@[local simp]
theorem affineSimplex_coordinate {n p : ℕ}
    (v : Fin (n + 1) → Simplex p) (t : Simplex n) (j : Fin (p + 1)) :
    affineSimplex v t j = ∑ i, t i * v i j := by
  change (∑ i, t i • (v i : Fin (p + 1) → ℝ)) j = _
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

@[local simp]
theorem affineSimplex_vertex {n p : ℕ}
    (v : Fin (n + 1) → Simplex p) (i : Fin (n + 1)) :
    affineSimplex v (SimplexSet.vertex (S := ℝ) i) = v i := by
  apply Subtype.ext
  change
    (∑ j : Fin (n + 1), ((Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) j) • (v j : Fin (p + 1) → ℝ)) =
      (v i : Fin (p + 1) → ℝ)
  simp [Pi.single_apply]

def stdVertices (n : ℕ) : Fin (n + 1) → Simplex n :=
  SimplexSet.vertex

@[local simp]
theorem affineSimplex_stdVertices (n : ℕ) :
    affineSimplex (stdVertices n) = ContinuousMap.id (Simplex n) := by
  apply ContinuousMap.ext
  intro t
  apply Subtype.ext
  funext j
  change (∑ i, t i • Pi.single i (1 : ℝ)) j = t j
  simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]

theorem affineSimplex_face {n p : ℕ}
    (v : Fin (n + 2) → Simplex p) (i : Fin (n + 2)) :
    (affineSimplex v).comp (simplexFace n i) =
      affineSimplex (fun j => v (i.succAbove j)) := by
  apply ContinuousMap.ext
  intro t
  apply Subtype.ext
  change
    (∑ j : Fin (n + 2), simplexFace n i t j • (v j : Fin (p + 1) → ℝ)) =
      ∑ j : Fin (n + 1), t j • (v (i.succAbove j) : Fin (p + 1) → ℝ)
  rw [Fin.sum_univ_succAbove _ i]
  simp only [simplexFace_apply_self, zero_smul,
    simplexFace_apply_succAbove, zero_add]

theorem affineSimplex_comp {m n p : ℕ}
    (v : Fin (n + 1) → Simplex p) (w : Fin (m + 1) → Simplex n) :
    (affineSimplex v).comp (affineSimplex w) = affineSimplex (fun j => affineSimplex v (w j)) := by
  apply ContinuousMap.ext
  intro t
  apply Subtype.ext
  funext k
  change
    affineSimplex v (affineSimplex w t) k = affineSimplex (fun j => affineSimplex v (w j)) t k
  simp only [affineSimplex_coordinate, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem affineSimplex_mem_convexHull {n p : ℕ}
    (v : Fin (n + 1) → Simplex p) (t : Simplex n) :
    (affineSimplex v t : Fin (p + 1) → ℝ) ∈
      convexHull ℝ (Set.range fun i => (v i : Fin (p + 1) → ℝ)) := by
  change (∑ i, t i • (v i : Fin (p + 1) → ℝ)) ∈ _
  apply (convex_convexHull ℝ _).sum_mem
  · intro i _
    exact SimplexSet.zero_le t i
  · exact SimplexSet.sum_eq_one t
  · intro i _
    exact subset_convexHull ℝ _ (Set.mem_range_self i)

def simplexBarycenter {n p : ℕ}
    (v : Fin (n + 1) → Simplex p) : Simplex p :=
  affineSimplex v (SimplexSet.barycenter : Simplex n)

theorem simplexBarycenter_coe {n p : ℕ}
    (v : Fin (n + 1) → Simplex p) :
    (simplexBarycenter v : Fin (p + 1) → ℝ) =
      ((n + 1 : ℕ) : ℝ)⁻¹ • ∑ i, (v i : Fin (p + 1) → ℝ) := by
  change (∑ i, (Fintype.card (Fin (n + 1)) : ℝ)⁻¹ • (v i : Fin (p + 1) → ℝ)) = _
  simp only [Fintype.card_fin, Finset.smul_sum]

theorem affineSimplex_simplexBarycenter {m n p : ℕ}
    (v : Fin (n + 1) → Simplex p) (w : Fin (m + 1) → Simplex n) :
    affineSimplex v (simplexBarycenter w) = simplexBarycenter (fun j => affineSimplex v (w j)) :=
  ContinuousMap.congr_fun (affineSimplex_comp v w)
    (SimplexSet.barycenter : Simplex m)

end Submission.Lib.ModTwoSingularChains
