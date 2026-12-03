module

public import Mathlib
public import LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris

/-!
# Alexander–Spanier cochains evaluated on integral singular chains

An arity-`n + 1` Alexander–Spanier cochain on `X` is an arbitrary function
`φ : (Fin (n + 1) → X) → ℚ`.  It is evaluated on an integral singular `n`-simplex by
evaluating it on the ordered tuple of the simplex's vertices, and extended linearly.

The integral singular chains are those of `LeanPool.HopfProblem`
(`FirstHurewicz.Chains`, Mathlib's singular chain complex with coefficients in `ℤ`); the
private API of `LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris` is used through
`import all`.

Main facts:
* `asEval_coboundary`: evaluation of a coboundary is evaluation on the boundary;
* `asEval_comp`: evaluation of a pulled back cochain is evaluation on the pushed forward chain;
* `asEval_eq_zero_of_mem_smallChains`: a cochain vanishing on all tuples taken in the sets of a
  family `U` vanishes on chains made of simplices each lying in some `U x`.
-/

public section

set_option autoImplicit false

open Mathoverflow1973

noncomputable section

namespace Submission.Obl.hs304_as_sphere_homology_detection

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The Alexander–Spanier coboundary of an arity-`n + 1` cochain: the alternating sum over the
deleted coordinate. -/
def asCoboundary {n : ℕ} (u : (Fin (n + 1) → X) → ℚ) : (Fin (n + 2) → X) → ℚ :=
  fun v => ∑ i : Fin (n + 2), (-1 : ℚ) ^ i.val * u (v ∘ i.succAbove)

/-- Evaluation of an Alexander–Spanier cochain on integral singular chains: a simplex is sent to
the value of the cochain on its ordered vertex tuple. -/
def asEval (n : ℕ) (φ : (Fin (n + 1) → X) → ℚ) : FirstHurewicz.Chains X n →ₗ[ℤ] ℚ :=
  FirstHurewicz.chainLift X n (fun σ => φ (fun i => σ (SimplexSet.vertex i)))

/-- The ordered vertex tuple of a singular simplex. -/
private def vertices {n : ℕ} (σ : FirstHurewicz.SingularSimplex X n) : Fin (n + 1) → X :=
  fun i => σ (SimplexSet.vertex i)

private theorem asEval_simplex (n : ℕ) (φ : (Fin (n + 1) → X) → ℚ)
    (σ : FirstHurewicz.SingularSimplex X n) :
    asEval n φ (FirstHurewicz.simplexChain X n σ) = φ (vertices σ) :=
  FirstHurewicz.chainLift_simplex X n _ σ

private theorem vertices_face {n : ℕ} (σ : FirstHurewicz.SingularSimplex X (n + 1))
    (i : Fin (n + 2)) :
    vertices (σ.comp (FirstHurewicz.simplexFace n i)) = vertices σ ∘ i.succAbove := by
  funext j
  change σ (FirstHurewicz.simplexFace n i (SimplexSet.vertex j)) =
    σ (SimplexSet.vertex (i.succAbove j))
  congr 1
  rw [FirstHurewicz.simplexFace_apply, SimplexSet.map_vertex]

/-- Evaluating a coboundary is evaluating on the boundary. -/
theorem asEval_coboundary (n : ℕ) (u : (Fin (n + 1) → X) → ℚ)
    (c : FirstHurewicz.Chains X (n + 1)) :
    asEval (n + 1) (asCoboundary u) c =
      asEval n u (((FirstHurewicz.singularComplex X).d (n + 1) n).hom c) := by
  have h : asEval (n + 1) (asCoboundary u) =
      (asEval n u).comp ((FirstHurewicz.singularComplex X).d (n + 1) n).hom := by
    apply FirstHurewicz.chainMap_ext X (n + 1)
    intro σ
    rw [LinearMap.comp_apply, asEval_simplex]
    change asCoboundary u (vertices σ) = asEval n u
      ((FirstHurewicz.singularComplex X).d (n + 1) n (FirstHurewicz.simplexChain X (n + 1) σ))
    rw [FirstHurewicz.boundary_simplex, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul, asEval_simplex, vertices_face, zsmul_eq_mul]
    push_cast
    rfl
  exact LinearMap.congr_fun h c

/-- Evaluating a pulled back cochain is evaluating on the pushed forward chain. -/
theorem asEval_comp (n : ℕ) (g : C(X, Y)) (φ : (Fin (n + 1) → Y) → ℚ)
    (c : FirstHurewicz.Chains X n) :
    asEval n (fun v => φ (g ∘ v)) c =
      asEval n φ (((FirstHurewicz.singularChainMap g).f n).hom c) := by
  have h : asEval n (fun v => φ (g ∘ v)) =
      (asEval n φ).comp ((FirstHurewicz.singularChainMap g).f n).hom := by
    apply FirstHurewicz.chainMap_ext X n
    intro σ
    rw [LinearMap.comp_apply, asEval_simplex]
    change φ (g ∘ vertices σ) = asEval n φ
      (FirstHurewicz.inducedChain g n (FirstHurewicz.simplexChain X n σ))
    rw [FirstHurewicz.inducedChain_simplex, asEval_simplex]
    rfl
  exact LinearMap.congr_fun h c

/-- Integral chains made of simplices each of which lies in one of the sets `U x`. -/
def smallChains (U : X → Set X) (n : ℕ) : Submodule ℤ (FirstHurewicz.Chains X n) :=
  Submodule.span ℤ
    (FirstHurewicz.simplexChain X n ''
      {σ : FirstHurewicz.SingularSimplex X n | ∃ x, Set.range σ ⊆ U x})

private theorem simplexChain_mem_smallChains (U : X → Set X) (n : ℕ)
    (σ : FirstHurewicz.SingularSimplex X n) (x : X) (hσ : Set.range σ ⊆ U x) :
    FirstHurewicz.simplexChain X n σ ∈ smallChains U n :=
  Submodule.subset_span ⟨σ, ⟨x, hσ⟩, rfl⟩

/-- Membership in `smallChains` is checked on small simplices. -/
private theorem smallChains_le_comap {M : Type} [AddCommGroup M] [Module ℤ M] (U : X → Set X)
    (n : ℕ) (f : FirstHurewicz.Chains X n →ₗ[ℤ] M) (P : Submodule ℤ M)
    (hf : ∀ (σ : FirstHurewicz.SingularSimplex X n) (x : X), Set.range σ ⊆ U x →
      f (FirstHurewicz.simplexChain X n σ) ∈ P) :
    smallChains U n ≤ P.comap f := by
  apply Submodule.span_le.mpr
  rintro _ ⟨σ, ⟨x, hσ⟩, rfl⟩
  exact hf σ x hσ

/-- A cochain vanishing on all tuples from each `U x` vanishes on chains subordinate to `U`. -/
theorem asEval_eq_zero_of_mem_smallChains (U : X → Set X) (n : ℕ)
    (φ : (Fin (n + 1) → X) → ℚ)
    (hφ : ∀ (x : X) (v : Fin (n + 1) → X), (∀ i, v i ∈ U x) → φ v = 0)
    (c : FirstHurewicz.Chains X n) (hc : c ∈ smallChains U n) : asEval n φ c = 0 := by
  have h := smallChains_le_comap U n (asEval n φ) ⊥ (fun σ x hσ => by
    rw [Submodule.mem_bot, asEval_simplex]
    exact hφ x _ (fun i => hσ ⟨_, rfl⟩)) hc
  simpa using h

/-- Pushing forward along `g` maps chains subordinate to `U` to chains subordinate to `V`
when each `g '' U x` lies in some `V y`. -/
theorem singularChainMap_mem_smallChains (g : C(X, Y)) (U : X → Set X) (V : Y → Set Y)
    (hUV : ∀ x, ∃ y, g '' U x ⊆ V y) (n : ℕ) (c : FirstHurewicz.Chains X n)
    (hc : c ∈ smallChains U n) :
    ((FirstHurewicz.singularChainMap g).f n).hom c ∈ smallChains V n := by
  refine smallChains_le_comap U n _ (smallChains V n) (fun σ x hσ => ?_) hc
  obtain ⟨y, hy⟩ := hUV x
  change FirstHurewicz.inducedChain g n (FirstHurewicz.simplexChain X n σ) ∈ _
  rw [FirstHurewicz.inducedChain_simplex]
  refine simplexChain_mem_smallChains V n _ y ?_
  rintro _ ⟨t, rfl⟩
  exact hy ⟨σ t, hσ ⟨t, rfl⟩, rfl⟩

/-- The boundary of a chain subordinate to `U` is subordinate to `U`. -/
theorem boundary_mem_smallChains (U : X → Set X) (n : ℕ) (c : FirstHurewicz.Chains X (n + 1))
    (hc : c ∈ smallChains U (n + 1)) :
    ((FirstHurewicz.singularComplex X).d (n + 1) n).hom c ∈ smallChains U n := by
  refine smallChains_le_comap U (n + 1) _ (smallChains U n) (fun σ x hσ => ?_) hc
  change (FirstHurewicz.singularComplex X).d (n + 1) n (FirstHurewicz.simplexChain X (n + 1) σ)
    ∈ smallChains U n
  rw [FirstHurewicz.boundary_simplex]
  apply Submodule.sum_mem
  intro i _
  apply (smallChains U n).toAddSubgroup.zsmul_mem
  refine simplexChain_mem_smallChains U n _ x ?_
  rintro _ ⟨t, rfl⟩
  exact hσ ⟨_, rfl⟩

end Submission.Obl.hs304_as_sphere_homology_detection
