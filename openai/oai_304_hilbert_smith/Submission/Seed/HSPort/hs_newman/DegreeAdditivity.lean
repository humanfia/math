-- HS port (seed package oai_304_hilbert_smith, 2026-10-19). Source: our own LOT tree
-- hilbert_smith_padic_dimension_three, lib 73afa41051ce, obligation o001 `hs_newman` (accepted at 7a6a378dc46f),
-- file Submission/Obl/hs_newman/DegreeAdditivity.lean. Proved there under the same toolchain and pins (Lean v4.35.0-rc3,
-- Mathlib 5e0c4e5, lean-pool e9d53e9c). Changes: names and module paths renamed
-- Submission.Obl.* -> Submission.Seed.HSPort.*, Submission.Seed.HilbertSmith ->
-- Submission.Seed.HSPort.HilbertSmith, Submission.<obligation> ->
-- Submission.Seed.HSPort.<obligation>; nothing else. Authors: the LOT sessions of that
-- tree (<team>); license: ours.
module

public import Submission.Seed.HSPort.hs_newman.Degree
import all LeanPool.HopfProblem.Recognition.Smale13

/-!
# Additivity over disjoint neighborhoods of a fiber

This packages the Mayer--Vietoris contribution formula from
`LeanPool.HopfProblem.Recognition.Smale11` and its enlargement naturality from
`Smale13`. The fibers and the neighborhoods need not be finite or smooth.
-/

public section

namespace Submission.Seed.HSPort.hs_newman

open Set Function
open Mathoverflow1973 SingularMayerVietoris
open scoped BigOperators

variable {X E : Type} [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {ι : Type} [Fintype ι]

/-- The homology map is the sum of the maps obtained by retaining disjoint
pieces of one fiber and agreeing near those pieces. -/
theorem homologyMap_sum_of_disjoint_fiber_neighborhoods
    (f : C(X, OnePoint E)) (g : ι → C(X, OnePoint E))
    (V : ι → Set X) (hV : ∀ i, IsOpen (V i)) (hd : Pairwise (Disjoint on V))
    (hcover : ∀ x, f x = ((0 : E) : OnePoint E) → ∃ i, x ∈ V i)
    (hfinite : ∀ i x, x ∈ V i → f x ≠ OnePoint.infty)
    (heq : ∀ i x, x ∈ V i → g i x = f x)
    (hfiber : ∀ i x, g i x = ((0 : E) : OnePoint E) ↔
      x ∈ V i ∧ f x = ((0 : E) : OnePoint E)) (k : ℕ) :
    singularHomologyMap f (k + 1) = ∑ i, singularHomologyMap (g i) (k + 1) := by
  classical
  let U : Set X := (f ⁻¹' {((0 : E) : OnePoint E)})ᶜ
  let U₁ : ι → Set X := fun i => (g i ⁻¹' {((0 : E) : OnePoint E)})ᶜ
  have hU : IsOpen U := (isClosed_singleton.preimage f.continuous).isOpen_compl
  have hU₁ : ∀ i, IsOpen (U₁ i) := fun i =>
    (isClosed_singleton.preimage (g i).continuous).isOpen_compl
  have hc : U ∪ (⋃ i, V i) = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : f x = ((0 : E) : OnePoint E)
    · exact Or.inr (mem_iUnion.mpr (hcover x hx))
    · exact Or.inl hx
  have hsub : ∀ i, U ⊆ U₁ i := by
    intro i x hx hzero
    exact hx ((hfiber i x).mp hzero).2
  have hc₁ : ∀ i, U₁ i ∪ V i = univ := by
    intro i
    apply eq_univ_of_forall
    intro x
    by_cases hx : g i x = ((0 : E) : OnePoint E)
    · exact Or.inr ((hfiber i x).mp hx).1
    · exact Or.inl hx
  let A : Set (OnePoint E) := Smale.OnePointCover.oldPatch
  let B : Set (OnePoint E) := Smale.OnePointCover.finitePatch
  have hfU : MapsTo f U A := fun _ hx => hx
  have hfV : ∀ i, MapsTo f (V i) B := hfinite
  have hgU : ∀ i, MapsTo (g i) (U₁ i) A := fun _ _ hx => hx
  have hgV : ∀ i, MapsTo (g i) (V i) B := by
    intro i x hx
    change g i x ≠ OnePoint.infty
    rw [heq i x hx]
    exact hfinite i x hx
  apply LinearMap.ext
  intro a
  have hconn := Smale.CoverLocalContributions.connecting_sum U V hU hV hd hc
    A B f hfU hfV Smale.OnePointCover.oldPatch_open Smale.OnePointCover.finitePatch_open
    Smale.OnePointCover.cover k a
  have hterm : ∀ i,
      singularHomologyMap (Smale.CoverLocalContributions.localMap U V A B f hfU hfV i) k
        (Smale.CoverLocalContributions.componentConnecting U V hU hV hd hc k a i) =
      connectingHomomorphism A B Smale.OnePointCover.oldPatch_open
        Smale.OnePointCover.finitePatch_open Smale.OnePointCover.cover k
          (singularHomologyMap (g i) (k + 1) a) := by
    intro i
    have hm : Smale.CoverLocalContributions.localMap U V A B f hfU hfV i =
        (Smale.CoverNaturality.mapOn (g i) (U₁ i ∩ V i) (A ∩ B)
          (Smale.CoverNaturality.map_intersection (U₁ i) (V i) A B (g i) (hgU i) (hgV i))).comp
          (Smale.CoverOverlapHomology.componentMap U V (U₁ i) V (ContinuousMap.id X)
            (hsub i) (fun _ _ hx => hx) i) := by
      ext x
      exact (heq i x.val x.property.2).symm
    rw [hm, PeriodTorusHigherHomology.singularHomologyMap_comp, LinearMap.comp_apply,
      Smale.CoverLocalContributions.componentConnecting_enlarge U (U₁ i) V hU (hU₁ i)
        hV hd hc (hsub i) i (hc₁ i) k a,
      Smale.CoverNaturality.connecting_naturality_apply (U₁ i) (V i) A B (g i)
        (hgU i) (hgV i) (hU₁ i) (hV i) (hc₁ i)
        Smale.OnePointCover.oldPatch_open Smale.OnePointCover.finitePatch_open
        Smale.OnePointCover.cover k a]
  simp_rw [hterm] at hconn
  apply Smale.OnePointCover.sphereConnecting_injective (N := E) 1 zero_lt_one k
  change (Smale.OnePointCover.overlapHomologyEquiv (N := E) 1 zero_lt_one k).symm _ =
    (Smale.OnePointCover.overlapHomologyEquiv (N := E) 1 zero_lt_one k).symm _
  congr 1
  simpa only [LinearMap.sum_apply, map_sum] using hconn

/-- The corresponding integer degrees add. -/
theorem homologicalDegree_sum_of_disjoint_fiber_neighborhoods
    (f : C(X, OnePoint E)) (g : ι → C(X, OnePoint E))
    (V : ι → Set X) (hV : ∀ i, IsOpen (V i)) (hd : Pairwise (Disjoint on V))
    (hcover : ∀ x, f x = ((0 : E) : OnePoint E) → ∃ i, x ∈ V i)
    (hfinite : ∀ i x, x ∈ V i → f x ≠ OnePoint.infty)
    (heq : ∀ i x, x ∈ V i → g i x = f x)
    (hfiber : ∀ i x, g i x = ((0 : E) : OnePoint E) ↔
      x ∈ V i ∧ f x = ((0 : E) : OnePoint E)) (k : ℕ)
    (eX : HomologyCoordinate X (k + 1)) (eE : HomologyCoordinate (OnePoint E) (k + 1)) :
    homologicalDegree eX eE f = ∑ i, homologicalDegree eX eE (g i) := by
  unfold homologicalDegree
  rw [homologyMap_sum_of_disjoint_fiber_neighborhoods f g V hV hd hcover hfinite heq hfiber k,
    LinearMap.sum_apply, map_sum]

/-- A version using open supports: each summand agrees with the map on its
own open set and is infinity elsewhere. -/
theorem homologicalDegree_sum_of_disjoint_open_supports
    (f : C(X, OnePoint E)) (g : ι → C(X, OnePoint E))
    (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hd : Pairwise (Disjoint on U))
    (hcover : ∀ x, f x = ((0 : E) : OnePoint E) → ∃ i, x ∈ U i)
    (heq : ∀ i x, x ∈ U i → g i x = f x)
    (hoff : ∀ i x, x ∉ U i → g i x = OnePoint.infty) (k : ℕ)
    (eX : HomologyCoordinate X (k + 1)) (eE : HomologyCoordinate (OnePoint E) (k + 1)) :
    homologicalDegree eX eE f = ∑ i, homologicalDegree eX eE (g i) := by
  let V : ι → Set X := fun i => U i ∩ f ⁻¹' ({OnePoint.infty}ᶜ : Set (OnePoint E))
  have hV : ∀ i, IsOpen (V i) := fun i =>
    (hU i).inter (isClosed_singleton.isOpen_compl.preimage f.continuous)
  have hdV : Pairwise (Disjoint on V) := fun i j hij =>
    (hd hij).mono inter_subset_left inter_subset_left
  have hcV : ∀ x, f x = ((0 : E) : OnePoint E) → ∃ i, x ∈ V i := by
    intro x hx
    obtain ⟨i, hi⟩ := hcover x hx
    refine ⟨i, hi, ?_⟩
    change f x ≠ OnePoint.infty
    rw [hx]
    exact OnePoint.coe_ne_infty _
  apply homologicalDegree_sum_of_disjoint_fiber_neighborhoods f g V hV hdV hcV
    (fun _ _ hx => hx.2) (fun i x hx => heq i x hx.1) _ k eX eE
  intro i x
  constructor
  · intro hx
    have hxi : x ∈ U i := by
      by_contra hnot
      exact OnePoint.infty_ne_coe _ ((hoff i x hnot).symm.trans hx)
    have hfx : f x = ((0 : E) : OnePoint E) := (heq i x hxi).symm.trans hx
    refine ⟨⟨hxi, ?_⟩, hfx⟩
    change f x ≠ OnePoint.infty
    rw [hfx]
    exact OnePoint.coe_ne_infty _
  · rintro ⟨hxi, hfx⟩
    exact (heq i x hxi.1).trans hfx

end Submission.Seed.HSPort.hs_newman
