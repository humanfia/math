-- HS port (seed package oai_304_hilbert_smith, 2026-10-19). Source: our own LOT tree
-- hilbert_smith_padic_dimension_three, lib 73afa41051ce, obligation o001 `hs_newman` (accepted at 7a6a378dc46f),
-- file Submission/Obl/hs_newman/Cyclic/LocalContributions.lean. Proved there under the same toolchain and pins (Lean v4.35.0-rc3,
-- Mathlib 5e0c4e5, lean-pool e9d53e9c). Changes: names and module paths renamed
-- Submission.Obl.* -> Submission.Seed.HSPort.*, Submission.Seed.HilbertSmith ->
-- Submission.Seed.HSPort.HilbertSmith, Submission.<obligation> ->
-- Submission.Seed.HSPort.<obligation>; nothing else. Authors: the LOT sessions of that
-- tree (<team>); license: ours.
module

/- Adapted from this tree’s o008 branch, commit ced747d, LocalContributions.lean.
   Namespace/import paths are changed; legacy files use public module exports. -/

public import Submission.Seed.HSPort.hs_newman.Cyclic.Disjoint

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Topology

noncomputable section

namespace Submission.Seed.HSPort.hs_newman.Cyclic.Relative

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {ι : Type} [Fintype ι]

/-- A disjoint union of open subspaces is a topological sum. This is the
construction used in `LeanPool.HopfProblem.Recognition.Smale11`,
`Smale.DisjointOpenHomology.unionHomeomorph`. -/
@[expose] def disjointUnionHomeomorph (V : ι → Set X) (hV : ∀ i, IsOpen (V i))
    (hd : Pairwise (Disjoint on V)) : (Σ i, V i) ≃ₜ ↥(⋃ i, V i) :=
  (Equiv.ofBijective (Set.sigmaToiUnion V) (Set.sigmaToiUnion_bijective V hd)).toHomeomorphOfContinuousOpen
    (continuous_sigma fun _ => continuous_subtype_val.subtype_mk _)
    (isOpenMap_sigma.mpr fun i =>
      (hV i).isOpenMap_inclusion (Set.subset_iUnion V i))

/-- The relative homology of an excisive disjoint family splits into the
relative homologies of its members. -/
@[expose] def disjointHomologyEquiv (U : Set X) (V : ι → Set X)
    (hU : IsOpen U) (hV : ∀ i, IsOpen (V i)) (hd : Pairwise (Disjoint on V))
    (hc : U ∪ (⋃ i, V i) = univ) (n : ℕ) :
    homology U n ≃ₗ[ℤ] (∀ i, homology ((Subtype.val : V i → X) ⁻¹' U) n) :=
  (excisionEquiv U (⋃ i, V i) hU (isOpen_iUnion hV) hc n).symm.trans
    ((homeomorphEquiv (disjointUnionHomeomorph V hV hd)
        (sigmaSubspace (fun i => V i) (fun i => (Subtype.val : V i → X) ⁻¹' U))
        ((Subtype.val : (⋃ i, V i) → X) ⁻¹' U) (fun _ => Iff.rfl) n).symm.trans
      (sigmaHomologyEquiv (fun i => V i)
        (fun i => (Subtype.val : V i → X) ⁻¹' U) n))

theorem disjointHomologyEquiv_symm_apply (U : Set X) (V : ι → Set X)
    (hU : IsOpen U) (hV : ∀ i, IsOpen (V i)) (hd : Pairwise (Disjoint on V))
    (hc : U ∪ (⋃ i, V i) = univ) (n : ℕ)
    (a : ∀ i, homology ((Subtype.val : V i → X) ⁻¹' U) n) :
    (disjointHomologyEquiv U V hU hV hd hc n).symm a =
      ∑ i, homologyMap (subtypeMap (V i)) ((Subtype.val : V i → X) ⁻¹' U)
        U (fun _ h => h) n (a i) := by
  change (excisionEquiv U (⋃ i, V i) hU (isOpen_iUnion hV) hc n)
    ((homeomorphEquiv (disjointUnionHomeomorph V hV hd)
      (sigmaSubspace (fun i => V i) (fun i => (Subtype.val : V i → X) ⁻¹' U))
      ((Subtype.val : (⋃ i, V i) → X) ⁻¹' U) (fun _ => Iff.rfl) n)
      ((sigmaHomologyEquiv (fun i => V i)
        (fun i => (Subtype.val : V i → X) ⁻¹' U) n).symm a)) = _
  rw [sigmaHomologyEquiv_symm_apply, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change homologyMap (subtypeMap (⋃ i, V i)) _ U (excisionMapsTo U (⋃ i, V i)) n
    (homologyMap (disjointUnionHomeomorph V hV hd : C(_, _)) _ _ _ n
      (homologyMap (sigmaInclusion (fun i => V i) i) _ _ _ n (a i))) = _
  rw [← LinearMap.comp_apply, homologyMap_comp, ← LinearMap.comp_apply, homologyMap_comp]
  rfl

/-- Decomposition of a relative class into classes on finitely many disjoint
open neighborhoods of its support. -/
theorem disjointHomology_decomposition (U : Set X) (V : ι → Set X)
    (hU : IsOpen U) (hV : ∀ i, IsOpen (V i)) (hd : Pairwise (Disjoint on V))
    (hc : U ∪ (⋃ i, V i) = univ) (n : ℕ) (a : homology U n) :
    a = ∑ i, homologyMap (subtypeMap (V i)) ((Subtype.val : V i → X) ⁻¹' U)
      U (fun _ h => h) n (disjointHomologyEquiv U V hU hV hd hc n a i) := by
  have h := disjointHomologyEquiv_symm_apply U V hU hV hd hc n
    (disjointHomologyEquiv U V hU hV hd hc n a)
  rwa [LinearEquiv.symm_apply_apply] at h

/-- The homomorphism induced by a map is the sum of its contributions on an
excisive disjoint family. -/
theorem homologyMap_sum_of_disjoint (f : C(X, Y)) (U : Set X) (T : Set Y)
    (hf : MapsTo f U T) (V : ι → Set X) (hU : IsOpen U)
    (hV : ∀ i, IsOpen (V i)) (hd : Pairwise (Disjoint on V))
    (hc : U ∪ (⋃ i, V i) = univ) (n : ℕ) (a : homology U n) :
    homologyMap f U T hf n a =
      ∑ i, homologyMap (f.comp (subtypeMap (V i)))
        ((Subtype.val : V i → X) ⁻¹' U) T (fun _ h => hf h) n
        (disjointHomologyEquiv U V hU hV hd hc n a i) := by
  calc
    _ = homologyMap f U T hf n
        (∑ i, homologyMap (subtypeMap (V i)) ((Subtype.val : V i → X) ⁻¹' U)
          U (fun _ h => h) n (disjointHomologyEquiv U V hU hV hd hc n a i)) :=
      congrArg _ (disjointHomology_decomposition U V hU hV hd hc n a)
    _ = _ := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← LinearMap.comp_apply, homologyMap_comp]

/-- Localizing a class at a point in one member of the disjoint family kills
all the other components. -/
theorem disjointHomology_component_localize (U : Set X) (V : ι → Set X)
    (hU : IsOpen U) (hV : ∀ i, IsOpen (V i)) (hd : Pairwise (Disjoint on V))
    (hc : U ∪ (⋃ i, V i) = univ) (i : ι) (x : X) (hx : x ∈ V i) (hxU : x ∉ U)
    (n : ℕ) (a : homology U n) :
    homologyMap (ContinuousMap.id X) U ({x}ᶜ) (fun _ hy hyx => hxU (hyx ▸ hy)) n a =
      homologyMap (subtypeMap (V i)) ((Subtype.val : V i → X) ⁻¹' U) ({x}ᶜ)
        (fun _ hy hyx => hxU (hyx ▸ hy)) n
        (disjointHomologyEquiv U V hU hV hd hc n a i) := by
  classical
  rw [homologyMap_sum_of_disjoint (ContinuousMap.id X) U ({x}ᶜ)
    (fun _ hy hyx => hxU (hyx ▸ hy)) V hU hV hd hc]
  rw [Finset.sum_eq_single i]
  · rfl
  · intro j _ hji
    have hzero := homologyMap_eq_zero_of_range_subset
      ((ContinuousMap.id X).comp (subtypeMap (V j)))
      ((Subtype.val : V j → X) ⁻¹' U) ({x}ᶜ)
      (fun _ hy hyx => hxU (hyx ▸ hy)) (fun y => ?_) n
    · rw [hzero, LinearMap.zero_apply]
    · change y.val ≠ x
      intro heq
      exact Set.disjoint_left.mp (hd hji) (heq ▸ y.property) hx
  · simp

end Submission.Seed.HSPort.hs_newman.Cyclic.Relative
