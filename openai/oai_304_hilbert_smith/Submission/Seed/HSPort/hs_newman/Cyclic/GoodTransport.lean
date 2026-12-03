-- HS port (seed package oai_304_hilbert_smith, 2026-10-19). Source: our own LOT tree
-- hilbert_smith_padic_dimension_three, lib 73afa41051ce, obligation o001 `hs_newman` (accepted at 7a6a378dc46f),
-- file Submission/Obl/hs_newman/Cyclic/GoodTransport.lean. Proved there under the same toolchain and pins (Lean v4.35.0-rc3,
-- Mathlib 5e0c4e5, lean-pool e9d53e9c). Changes: names and module paths renamed
-- Submission.Obl.* -> Submission.Seed.HSPort.*, Submission.Seed.HilbertSmith ->
-- Submission.Seed.HSPort.HilbertSmith, Submission.<obligation> ->
-- Submission.Seed.HSPort.<obligation>; nothing else. Authors: the LOT sessions of that
-- tree (<team>); license: ours.
module

/- Adapted from this tree’s root branch, commit b89cee2, GoodTransport.lean.
   Namespace/import paths are changed; legacy files use public module exports. -/

public import Submission.Seed.HSPort.hs_newman.Cyclic.Good

/-!
# Transport of goodness

Goodness (`Good`, Hatcher 3.27(a)) is invariant under homeomorphisms of the ambient space and
under excision to an open subspace containing the closed set.

(Root session x0003, for o008.)
-/

public section

set_option autoImplicit false

open CategoryTheory Set Function

noncomputable section

namespace Submission.Seed.HSPort.hs_newman.Cyclic.Relative

/-- Excision (`excision_bijective`), with the subspace of the open member `V` of the cover given
only up to equality with `Subtype.val ⁻¹' U`. -/
theorem excision_bijective_of_eq {X : Type} [TopologicalSpace X] (U V : Set X) (hU : IsOpen U)
    (hV : IsOpen V) (hc : U ∪ V = univ) (S : Set V) (hS : S = Subtype.val ⁻¹' U)
    (hm : MapsTo (subtypeMap V) S U) (n : ℕ) :
    Bijective (homologyMap (subtypeMap V) S U hm n) := by
  subst hS
  exact excision_bijective U V hU hV hc n

/-- Goodness is invariant under homeomorphisms. -/
theorem Good.of_homeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    {U : Set X} {V : Set Y} (h : ∀ x, x ∈ U ↔ e x ∈ V) (hV : Good V) : Good U := by
  -- the map of pairs induced by `e` is injective in every degree (`e.symm` is a left inverse)
  have hinj : ∀ n, Injective (homologyMap (e : C(X, Y)) U V (homeomorphMapsTo e h) n) :=
    fun n => Function.LeftInverse.injective
      (g := homologyMap (e.symm : C(Y, X)) V U (homeomorphSymmMapsTo e h) n)
      (fun a => LinearMap.congr_fun (homologyMap_homeomorph_left e h n) a)
  refine ⟨fun n hn => ?_, fun a ha => ?_⟩
  · have := hV.1 n hn
    exact (hinj n).subsingleton
  · apply hinj 3
    rw [map_zero]
    apply hV.2
    intro y hy
    obtain ⟨x, rfl⟩ := e.surjective y
    have hx : x ∉ U := fun hxU => hy ((h x).mp hxU)
    have hm : MapsTo (e : C(X, Y)) ({x}ᶜ : Set X) ({e x}ᶜ : Set Y) :=
      fun z hz hez => hz (e.injective hez)
    -- the point restrictions at `x` and at `e x` commute with the maps induced by `e`
    have key := LinearMap.congr_fun (res_naturality (e : C(X, Y))
      (subset_compl_singleton_of_notMem hx) (subset_compl_singleton_of_notMem hy)
      (homeomorphMapsTo e h) hm 3) a
    simp only [LinearMap.comp_apply] at key
    unfold atPoint
    rw [← key]
    change homologyMap _ _ _ hm 3 (atPoint hx 3 a) = 0
    rw [ha x hx, map_zero]

/-- **Excision invariance.** For an open subspace `O` containing a closed set `F`, goodness of
`Fᶜ` in `X` is equivalent to goodness of the complement of `F` inside `O`. -/
theorem good_iff_subtype {X : Type} [TopologicalSpace X] [T1Space X] {O : Set X} (hO : IsOpen O)
    {F : Set X} (hF : IsClosed F) (hFO : F ⊆ O) :
    Good Fᶜ ↔ Good ((Subtype.val ⁻¹' F : Set O)ᶜ) := by
  have hm : MapsTo (subtypeMap O) ((Subtype.val ⁻¹' F : Set O)ᶜ) Fᶜ := fun p hp => hp
  have hc : Fᶜ ∪ O = univ := by
    ext y
    simp only [mem_union, mem_compl_iff, mem_univ, iff_true]
    by_cases hy : y ∈ F
    · exact Or.inr (hFO hy)
    · exact Or.inl hy
  -- excision `H(O, O ∖ F) ≅ H(X, X ∖ F)`
  have hE : ∀ n, Bijective (homologyMap (subtypeMap O) ((Subtype.val ⁻¹' F : Set O)ᶜ) Fᶜ hm n) :=
    fun n => excision_bijective_of_eq Fᶜ O hF.isOpen_compl hO hc _ preimage_compl.symm hm n
  have hmp : ∀ p : O, MapsTo (subtypeMap O) ({p}ᶜ : Set O) ({p.val}ᶜ : Set X) :=
    fun p q hq hqp => hq (Subtype.ext hqp)
  -- the excision commutes with the restrictions to a point of `F`
  have hsq : ∀ (p : O) (hp : p ∉ ((Subtype.val ⁻¹' F : Set O)ᶜ)) (hx : p.val ∉ Fᶜ)
      (a : homology ((Subtype.val ⁻¹' F : Set O)ᶜ) 3),
      atPoint hx 3 (homologyMap (subtypeMap O) _ Fᶜ hm 3 a) =
        homologyMap (subtypeMap O) ({p}ᶜ : Set O) ({p.val}ᶜ : Set X) (hmp p) 3
          (atPoint hp 3 a) := by
    intro p hp hx a
    exact (LinearMap.congr_fun (res_naturality (subtypeMap O)
      (subset_compl_singleton_of_notMem hp) (subset_compl_singleton_of_notMem hx) hm
      (hmp p) 3) a).symm
  -- excision for the local homology at a point of `O`
  have hP : ∀ (p : O) (n : ℕ),
      Bijective (homologyMap (subtypeMap O) ({p}ᶜ : Set O) ({p.val}ᶜ : Set X) (hmp p) n) := by
    intro p n
    have hcp : ({p.val}ᶜ : Set X) ∪ O = univ := by
      ext y
      simp only [mem_union, mem_compl_iff, mem_singleton_iff, mem_univ, iff_true]
      by_cases hy : y = p.val
      · exact Or.inr (hy ▸ p.property)
      · exact Or.inl hy
    refine excision_bijective_of_eq _ O isClosed_singleton.isOpen_compl hO hcp _ ?_ (hmp p) n
    ext q
    simp only [mem_compl_iff, mem_singleton_iff, mem_preimage, Subtype.ext_iff]
  constructor
  · intro hG
    refine ⟨fun n hn => ?_, fun a ha => ?_⟩
    · have := hG.1 n hn
      exact (hE n).1.subsingleton
    · apply (hE 3).1
      rw [map_zero]
      apply hG.2
      intro x hx
      have hxF : x ∈ F := notMem_compl_iff.mp hx
      have hp : (⟨x, hFO hxF⟩ : O) ∉ ((Subtype.val ⁻¹' F : Set O)ᶜ) :=
        notMem_compl_iff.mpr hxF
      rw [hsq ⟨x, hFO hxF⟩ hp hx a, ha _ hp, map_zero]
  · intro hG
    refine ⟨fun n hn => ?_, fun b hb => ?_⟩
    · have := hG.1 n hn
      exact (hE n).2.subsingleton
    · obtain ⟨a, rfl⟩ := (hE 3).2 b
      have ha : a = 0 := by
        apply hG.2
        intro p hp
        have hx : p.val ∉ Fᶜ := notMem_compl_iff.mpr (notMem_compl_iff.mp hp)
        apply (hP p 3).1
        rw [map_zero, ← hsq p hp hx a]
        exact hb _ hx
      rw [ha, map_zero]

end Submission.Seed.HSPort.hs_newman.Cyclic.Relative
