-- HS port (seed package oai_304_hilbert_smith, 2026-10-19). Source: our own LOT tree
-- hilbert_smith_padic_dimension_three, lib 73afa41051ce, obligation o001 `hs_newman` (accepted at 7a6a378dc46f),
-- file Submission/Obl/hs_newman/Cyclic/Restrict.lean. Proved there under the same toolchain and pins (Lean v4.35.0-rc3,
-- Mathlib 5e0c4e5, lean-pool e9d53e9c). Changes: names and module paths renamed
-- Submission.Obl.* -> Submission.Seed.HSPort.*, Submission.Seed.HilbertSmith ->
-- Submission.Seed.HSPort.HilbertSmith, Submission.<obligation> ->
-- Submission.Seed.HSPort.<obligation>; nothing else. Authors: the LOT sessions of that
-- tree (<team>); license: ours.
module

/- Adapted from this tree’s root branch, commit b89cee2, Restrict.lean.
   Namespace/import paths are changed; legacy files use public module exports. -/

public import Submission.Seed.HSPort.hs_newman.Cyclic.PairMaps

/-!
# Restriction maps of relative homology

For subspaces `U ⊆ V` of `X`, the identity of `X` is a map of pairs
`(X, U) → (X, V)`. With `U = Lᶜ` and `V = Kᶜ` for `K ⊆ L` this is restriction of local
homology `H(X | L) → H(X | K)`.

(Written by root session x0003 for o008; same namespace as x0017's files.)
-/

public section

set_option autoImplicit false

open CategoryTheory Set Function

noncomputable section

namespace Submission.Seed.HSPort.hs_newman.Cyclic.Relative

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Restriction of relative homology along an inclusion of subspaces (`res`, to avoid the
existing `restrict` of continuous maps). -/
@[expose] def res {U V : Set X} (h : U ⊆ V) (n : ℕ) : homology U n →ₗ[ℤ] homology V n :=
  homologyMap (ContinuousMap.id X) U V (show MapsTo (ContinuousMap.id X) U V from fun _ hx => h hx) n

theorem res_comp {U V W : Set X} (h₁ : U ⊆ V) (h₂ : V ⊆ W) (n : ℕ) :
    (res h₂ n).comp (res h₁ n) = res (h₁.trans h₂) n := by
  unfold res
  rw [homologyMap_comp]
  rfl

theorem res_res {U V W : Set X} (h₁ : U ⊆ V) (h₂ : V ⊆ W) (n : ℕ)
    (a : homology U n) : res h₂ n (res h₁ n a) = res (h₁.trans h₂) n a :=
  LinearMap.congr_fun (res_comp h₁ h₂ n) a

theorem res_refl (U : Set X) (n : ℕ) : res (subset_refl U) n = LinearMap.id :=
  homologyMap_id U n

/-- Restriction commutes with maps of pairs. -/
theorem res_naturality (f : C(X, Y)) {U V : Set X} {U' V' : Set Y} (h : U ⊆ V)
    (h' : U' ⊆ V') (hU : MapsTo f U U') (hV : MapsTo f V V') (n : ℕ) :
    (homologyMap f V V' hV n).comp (res h n) =
      (res h' n).comp (homologyMap f U U' hU n) := by
  unfold res
  rw [homologyMap_comp, homologyMap_comp]
  rfl

/-- The restriction to a point of a compact-set class. -/
@[expose] def toPoint {K : Set X} {x : X} (hx : x ∈ K) (n : ℕ) :
    homology Kᶜ n →ₗ[ℤ] homology ({x}ᶜ : Set X) n :=
  res (compl_subset_compl.mpr (singleton_subset_iff.mpr hx)) n

end Submission.Seed.HSPort.hs_newman.Cyclic.Relative
