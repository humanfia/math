-- HS port (seed package oai_304_hilbert_smith, 2026-10-19). Source: our own LOT tree
-- hilbert_smith_padic_dimension_three, lib 73afa41051ce, obligation o001 `hs_newman` (accepted at 7a6a378dc46f),
-- file Submission/Obl/hs_newman/Cyclic/Good.lean. Proved there under the same toolchain and pins (Lean v4.35.0-rc3,
-- Mathlib 5e0c4e5, lean-pool e9d53e9c). Changes: names and module paths renamed
-- Submission.Obl.* -> Submission.Seed.HSPort.*, Submission.Seed.HilbertSmith ->
-- Submission.Seed.HSPort.HilbertSmith, Submission.<obligation> ->
-- Submission.Seed.HSPort.<obligation>; nothing else. Authors: the LOT sessions of that
-- tree (<team>); license: ours.
module

/- Adapted from this tree’s root branch, commit b89cee2, Good.lean.
   Namespace/import paths are changed; legacy files use public module exports. -/

public import Submission.Seed.HSPort.hs_newman.Cyclic.RelMV
public import Submission.Seed.HSPort.hs_newman.Cyclic.ConvexLocal

/-!
# Good subspaces (Hatcher, Lemma 3.27)

A subspace `U ⊆ X` is *good* when `H_n(X, U) = 0` for `n > 3` and a class in `H_3(X, U)` vanishes
as soon as it vanishes in `H_3(X, X ∖ x)` for every `x ∉ U`. For `U = Kᶜ` this is Hatcher's
Lemma 3.27(a) for the compact set `K`. Goodness passes from `U`, `V`, `U ∪ V` to `U ∩ V` for open
`U, V` (relative Mayer–Vietoris), and complements of compact convex sets in three-space are good.

(Root session x0003, for o008.)
-/

public section

set_option autoImplicit false

open CategoryTheory Set Function

noncomputable section

namespace Submission.Seed.HSPort.hs_newman.Cyclic.Relative

variable {X : Type} [TopologicalSpace X]

theorem subset_compl_singleton_of_notMem {U : Set X} {x : X} (hx : x ∉ U) :
    U ⊆ ({x}ᶜ : Set X) := fun _ hy hyx => hx (hyx ▸ hy)

/-- Restriction of a class of `(X, U)` to the local homology at a point outside `U`. -/
@[expose] def atPoint {U : Set X} {x : X} (hx : x ∉ U) (n : ℕ) :
    homology U n →ₗ[ℤ] homology ({x}ᶜ : Set X) n :=
  res (subset_compl_singleton_of_notMem hx) n

theorem atPoint_res {U V : Set X} (h : U ⊆ V) {x : X} (hx : x ∉ V) (n : ℕ) (a : homology U n) :
    atPoint hx n (res h n a) = atPoint (fun hxU => hx (h hxU)) n a := by
  unfold atPoint
  rw [res_res]

theorem toPoint_eq_atPoint {K : Set X} {x : X} (hx : x ∈ K) (n : ℕ) :
    toPoint hx n = atPoint (U := Kᶜ) (fun h => h hx) n := rfl

/-- Hatcher's Lemma 3.27(a) property of `U = Kᶜ`. -/
@[expose] def Good (U : Set X) : Prop :=
  (∀ n, 3 < n → Subsingleton (homology U n)) ∧
    ∀ a : homology U 3, (∀ x (hx : x ∉ U), atPoint hx 3 a = 0) → a = 0

/-- **Mayer–Vietoris step.** -/
theorem Good.inter {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hGU : Good U) (hGV : Good V)
    (hGUV : Good (U ∪ V)) : Good (U ∩ V) := by
  refine ⟨fun n hn => ⟨fun a b => ?_⟩, fun a ha => ?_⟩
  · have key : ∀ c : homology (U ∩ V) n, c = 0 := by
      intro c
      apply mv_injective hU hV n (hGUV.1 (n + 1) (by omega)) c
      · exact (hGU.1 n hn).elim _ _
      · exact (hGV.1 n hn).elim _ _
    rw [key a, key b]
  · apply mv_injective hU hV 3 (hGUV.1 4 (by omega)) a
    · apply hGU.2
      intro x hx
      rw [atPoint_res]
      exact ha x (fun h => hx h.1)
    · apply hGV.2
      intro x hx
      rw [atPoint_res]
      exact ha x (fun h => hx h.2)

/-- `H(X, X) = 0`. -/
theorem homology_univ_subsingleton (n : ℕ) : Subsingleton (homology (univ : Set X) n) := by
  -- the inclusion of `univ` is the homeomorphism `univ ≃ₜ X`, so its chain map is an iso and
  -- its cokernel `complex univ` is zero
  have hsub : subtypeMap (univ : Set X) =
      ((Homeomorph.Set.univ X : (univ : Set X) ≃ₜ X) : C((univ : Set X), X)) := by
    ext x; rfl
  have hiso : IsIso (inclusion (univ : Set X)) := by
    change IsIso (chainMap (subtypeMap (univ : Set X)))
    rw [hsub]
    exact chainMap_homeomorph_isIso (Homeomorph.Set.univ X)
  have hzero : Limits.IsZero (complex (univ : Set X)) := by
    unfold complex
    exact Limits.isZero_cokernel_of_epi _
  have hh : Limits.IsZero (homology (univ : Set X) n) :=
    (HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) n).map_isZero hzero
  exact ModuleCat.isZero_iff_subsingleton.mp hh

theorem good_univ : Good (univ : Set X) :=
  ⟨fun n _ => homology_univ_subsingleton n, fun a _ => (homology_univ_subsingleton 3).elim _ _⟩

/-- Complements of nonempty compact convex sets in three-space are good. -/
theorem good_compl_convex {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : Convex ℝ K)
    (hKc : IsCompact K) : Good Kᶜ := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · rw [compl_empty]; exact good_univ
  · refine ⟨fun n hn => ?_, fun a ha => ?_⟩
    · have hb := convex_toPoint_bijective hK hKc hx n
      have := point_homology_subsingleton x (n := n) (by omega)
      exact hb.1.subsingleton
    · have hb := convex_toPoint_bijective hK hKc hx 3
      apply hb.1
      rw [map_zero, toPoint_eq_atPoint]
      exact ha x (fun h => h hx)

end Submission.Seed.HSPort.hs_newman.Cyclic.Relative
