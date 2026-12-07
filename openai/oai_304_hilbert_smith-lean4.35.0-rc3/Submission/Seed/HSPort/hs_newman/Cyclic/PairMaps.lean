-- HS port (seed package oai_304_hilbert_smith, 2026-10-19). Source: our own LOT tree
-- hilbert_smith_padic_dimension_three, lib 73afa41051ce, obligation o001 `hs_newman` (accepted at 7a6a378dc46f),
-- file Submission/Obl/hs_newman/Cyclic/PairMaps.lean. Proved there under the same toolchain and pins (Lean v4.35.0-rc3,
-- Mathlib 5e0c4e5, lean-pool e9d53e9c). Changes: names and module paths renamed
-- Submission.Obl.* -> Submission.Seed.HSPort.*, Submission.Seed.HilbertSmith ->
-- Submission.Seed.HSPort.HilbertSmith, Submission.<obligation> ->
-- Submission.Seed.HSPort.<obligation>; nothing else. Authors: the LOT sessions of that
-- tree (<team>); license: ours.
module

/- Adapted from this tree’s o008 branch, commit ced747d, PairMaps.lean.
   Namespace/import paths are changed; legacy files use public module exports. -/

public import Submission.Seed.HSPort.hs_newman.Cyclic.Excision

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open Set Function

noncomputable section

namespace Submission.Seed.HSPort.hs_newman.Cyclic.Relative

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Maps-to data in the forward direction of a homeomorphism of pairs. -/
theorem homeomorphMapsTo (e : X ≃ₜ Y) {U : Set X} {V : Set Y}
    (h : ∀ x, x ∈ U ↔ e x ∈ V) : MapsTo (e : C(X, Y)) U V :=
  fun x hx => (h x).mp hx

/-- Maps-to data in the reverse direction of a homeomorphism of pairs. -/
theorem homeomorphSymmMapsTo (e : X ≃ₜ Y) {U : Set X} {V : Set Y}
    (h : ∀ x, x ∈ U ↔ e x ∈ V) : MapsTo (e.symm : C(Y, X)) V U := by
  intro y hy
  exact (h (e.symm y)).mpr (by simpa using hy)

theorem homologyMap_homeomorph_left (e : X ≃ₜ Y) {U : Set X} {V : Set Y}
    (h : ∀ x, x ∈ U ↔ e x ∈ V) (n : ℕ) :
    (homologyMap (e.symm : C(Y, X)) V U (homeomorphSymmMapsTo e h) n).comp
        (homologyMap (e : C(X, Y)) U V (homeomorphMapsTo e h) n) = LinearMap.id := by
  rw [homologyMap_comp]
  have he : (e.symm : C(Y, X)).comp (e : C(X, Y)) = ContinuousMap.id X := by
    ext x
    exact e.symm_apply_apply x
  simp only [he, homologyMap_id]

theorem homologyMap_homeomorph_right (e : X ≃ₜ Y) {U : Set X} {V : Set Y}
    (h : ∀ x, x ∈ U ↔ e x ∈ V) (n : ℕ) :
    (homologyMap (e : C(X, Y)) U V (homeomorphMapsTo e h) n).comp
        (homologyMap (e.symm : C(Y, X)) V U (homeomorphSymmMapsTo e h) n) = LinearMap.id := by
  rw [homologyMap_comp]
  have he : (e : C(X, Y)).comp (e.symm : C(Y, X)) = ContinuousMap.id Y := by
    ext y
    exact e.apply_symm_apply y
  simp only [he, homologyMap_id]

/-- Homeomorphism invariance for relative homology. -/
@[expose] def homeomorphEquiv (e : X ≃ₜ Y) (U : Set X) (V : Set Y)
    (h : ∀ x, x ∈ U ↔ e x ∈ V) (n : ℕ) : homology U n ≃ₗ[ℤ] homology V n :=
  LinearEquiv.ofLinearMap (homologyMap (e : C(X, Y)) U V (homeomorphMapsTo e h) n)
    (homologyMap (e.symm : C(Y, X)) V U (homeomorphSymmMapsTo e h) n)
    (homologyMap_homeomorph_right e h n) (homologyMap_homeomorph_left e h n)

/-- A homeomorphism transports the local homology at its source point to local
homology at its image. -/
@[expose] def homeomorphPointEquiv (e : X ≃ₜ Y) (x : X) (n : ℕ) :
    homology ({x}ᶜ : Set X) n ≃ₗ[ℤ] homology ({e x}ᶜ : Set Y) n :=
  homeomorphEquiv e _ _ (fun y => by simp) n

/-- Equality of subspaces transports relative homology. -/
@[expose] def setCongr {U V : Set X} (h : U = V) (n : ℕ) : homology U n ≃ₗ[ℤ] homology V n :=
  h ▸ LinearEquiv.refl ℤ (homology U n)

/-- Inclusion of an open subspace on local homology. -/
@[expose] def openPointMap (V : Set X) (x : X) (hx : x ∈ V) (n : ℕ) :
    homology ({(⟨x, hx⟩ : V)}ᶜ : Set V) n →ₗ[ℤ] homology ({x}ᶜ : Set X) n :=
  homologyMap (subtypeMap V) ({(⟨x, hx⟩ : V)}ᶜ) ({x}ᶜ)
    (fun _ h he => h (Subtype.ext he)) n

theorem openPointMap_bijective [T1Space X] (V : Set X) (hV : IsOpen V)
    (x : X) (hx : x ∈ V) (n : ℕ) : Bijective (openPointMap V x hx n) := by
  have hc : ({x}ᶜ : Set X) ∪ V = univ := by
    ext y
    simp only [mem_union, mem_compl_iff, mem_singleton_iff, mem_univ, iff_true]
    by_cases hy : y = x
    · exact Or.inr (hy ▸ hx)
    · exact Or.inl hy
  have hs : ({(⟨x, hx⟩ : V)}ᶜ : Set V) = (Subtype.val : V → X) ⁻¹' ({x}ᶜ : Set X) := by
    ext y
    simp only [mem_preimage, mem_compl_iff, mem_singleton_iff, Subtype.ext_iff]
  unfold openPointMap
  generalize_proofs hm
  revert hm
  rw [hs]
  intros
  exact excision_bijective ({x}ᶜ) V isClosed_singleton.isOpen_compl hV hc n

/-- The local homology of an open subspace agrees with that of the ambient space. -/
@[expose] def openPointEquiv [T1Space X] (V : Set X) (hV : IsOpen V) (x : X) (hx : x ∈ V) (n : ℕ) :
    homology ({(⟨x, hx⟩ : V)}ᶜ : Set V) n ≃ₗ[ℤ] homology ({x}ᶜ : Set X) n :=
  LinearEquiv.ofBijective (openPointMap V x hx n) (openPointMap_bijective V hV x hx n)

theorem openPointEquiv_apply [T1Space X] (V : Set X) (hV : IsOpen V)
    (x : X) (hx : x ∈ V) (n : ℕ) (a : homology ({(⟨x, hx⟩ : V)}ᶜ : Set V) n) :
    openPointEquiv V hV x hx n a = openPointMap V x hx n a := rfl

end Submission.Seed.HSPort.hs_newman.Cyclic.Relative
