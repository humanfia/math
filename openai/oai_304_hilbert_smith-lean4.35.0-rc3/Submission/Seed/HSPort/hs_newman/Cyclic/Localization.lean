-- HS port (seed package oai_304_hilbert_smith, 2026-10-19). Source: our own LOT tree
-- hilbert_smith_padic_dimension_three, lib 73afa41051ce, obligation o001 `hs_newman` (accepted at 7a6a378dc46f),
-- file Submission/Obl/hs_newman/Cyclic/Localization.lean. Proved there under the same toolchain and pins (Lean v4.35.0-rc3,
-- Mathlib 5e0c4e5, lean-pool e9d53e9c). Changes: names and module paths renamed
-- Submission.Obl.* -> Submission.Seed.HSPort.*, Submission.Seed.HilbertSmith ->
-- Submission.Seed.HSPort.HilbertSmith, Submission.<obligation> ->
-- Submission.Seed.HSPort.<obligation>; nothing else. Authors: the LOT sessions of that
-- tree (<team>); license: ours.
module

/- Adapted from this tree’s o008 branch, commit ced747d, Localization.lean.
   Namespace/import paths are changed; legacy files use public module exports. -/

public import Submission.Seed.HSPort.hs_newman.Cyclic.PairMaps

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open Set Function CategoryTheory CategoryTheory.Limits

noncomputable section

namespace Submission.Seed.HSPort.hs_newman.Cyclic.Relative

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Restriction of a relative class to a smaller support. -/
@[expose] def localize {K L : Set X} (h : L ⊆ K) (n : ℕ) :
    homology Kᶜ n →ₗ[ℤ] homology Lᶜ n :=
  homologyMap (ContinuousMap.id X) Kᶜ Lᶜ (compl_subset_compl.mpr h) n

theorem localize_refl (K : Set X) (n : ℕ) :
    localize (Subset.refl K) n = LinearMap.id := homologyMap_id _ _

theorem localize_trans {K L M : Set X} (hKL : L ⊆ K) (hLM : M ⊆ L) (n : ℕ) :
    (localize hLM n).comp (localize hKL n) = localize (hLM.trans hKL) n := by
  exact homologyMap_comp _ _ _ _ _ _ _ _

/-- Evaluation of a supported class at a point in its support. -/
@[expose] def localizePoint {K : Set X} (x : X) (hx : x ∈ K) (n : ℕ) :
    homology Kᶜ n →ₗ[ℤ] homology ({x}ᶜ : Set X) n :=
  localize (singleton_subset_iff.mpr hx) n

theorem localizePoint_trans {K L : Set X} (h : L ⊆ K) (x : X) (hx : x ∈ L) (n : ℕ) :
    (localizePoint x hx n).comp (localize h n) = localizePoint x (h hx) n :=
  localize_trans _ _ _

/-- A map sends a supported class forward when all preimages of the target
support are contained in the source support. -/
@[expose] def supportMap (f : C(X, Y)) (K : Set X) (L : Set Y)
    (h : f ⁻¹' L ⊆ K) (n : ℕ) : homology Kᶜ n →ₗ[ℤ] homology Lᶜ n :=
  homologyMap f Kᶜ Lᶜ (fun _ hx hy => hx (h hy)) n

theorem supportMap_comp (f : C(X, Y)) (g : C(Y, Z))
    (K : Set X) (L : Set Y) (M : Set Z)
    (hf : f ⁻¹' L ⊆ K) (hg : g ⁻¹' M ⊆ L) (n : ℕ) :
    (supportMap g L M hg n).comp (supportMap f K L hf n) =
      supportMap (g.comp f) K M (fun _ h => hf (hg h)) n :=
  homologyMap_comp _ _ _ _ _ _ _ _

theorem supportMap_localize (f : C(X, Y)) {K K' : Set X} {L L' : Set Y}
    (hf : f ⁻¹' L ⊆ K) (hf' : f ⁻¹' L' ⊆ K')
    (hK : K' ⊆ K) (hL : L' ⊆ L) (n : ℕ) :
    (localize hL n).comp (supportMap f K L hf n) =
      (supportMap f K' L' hf' n).comp (localize hK n) := by
  unfold supportMap localize
  rw [homologyMap_comp, homologyMap_comp]
  rfl

/-- A map whose whole image lies in the target subspace induces the zero
relative chain map. -/
theorem map_eq_zero_of_range_subset (f : C(X, Y)) (U : Set X) (V : Set Y)
    (hf : MapsTo f U V) (h : ∀ x, f x ∈ V) : map f U V hf = 0 := by
  let f' : C(X, V) := ⟨fun x => ⟨f x, h x⟩, f.continuous.subtype_mk _⟩
  have hfac : f = (subtypeMap V).comp f' := rfl
  apply (cancel_epi (cokernel.π (inclusion U))).mp
  change projection U ≫ _ = projection U ≫ _
  rw [projection_map, comp_zero]
  have hc : chainMap f = chainMap f' ≫ inclusion V := by
    rw [chainMap_comp]
    rfl
  rw [hc, Category.assoc]
  change chainMap f' ≫ (inclusion V ≫ cokernel.π (inclusion V)) = 0
  rw [cokernel.condition, comp_zero]

theorem homologyMap_eq_zero_of_range_subset (f : C(X, Y)) (U : Set X) (V : Set Y)
    (hf : MapsTo f U V) (h : ∀ x, f x ∈ V) (n : ℕ) :
    homologyMap f U V hf n = 0 := by
  simp only [homologyMap, map_eq_zero_of_range_subset f U V hf h,
    HomologicalComplex.homologyMap_zero, ModuleCat.hom_zero]

/-- Two maps of pairs that agree on an open neighborhood of the remaining
support induce the same relative homology homomorphism. -/
theorem homologyMap_eq_of_eqOn (f g : C(X, Y)) (U V : Set X) (T : Set Y)
    (hU : IsOpen U) (hV : IsOpen V) (hc : U ∪ V = univ)
    (hf : MapsTo f U T) (hg : MapsTo g U T) (he : EqOn f g V) (n : ℕ) :
    homologyMap f U T hf n = homologyMap g U T hg n := by
  have hm : f.comp (subtypeMap V) = g.comp (subtypeMap V) := by
    ext x
    exact he x.property
  have hh := homologyMap_comp (subtypeMap V) f
    ((Subtype.val : V → X) ⁻¹' U) U T (excisionMapsTo U V) hf n
  have hh' := homologyMap_comp (subtypeMap V) g
    ((Subtype.val : V → X) ⁻¹' U) U T (excisionMapsTo U V) hg n
  simp only [hm] at hh
  ext a
  obtain ⟨b, rfl⟩ := (excision_bijective U V hU hV hc n).surjective a
  change (homologyMap f U T hf n).comp
    (homologyMap (subtypeMap V) _ U (excisionMapsTo U V) n) b = _
  rw [hh, ← hh']
  rfl

/-- An identity germ induces the identity on local homology. -/
theorem homologyMap_eq_id_of_identity_near [T1Space X] (f : C(X, X)) (x : X)
    (hf : MapsTo f ({x}ᶜ) ({x}ᶜ)) (V : Set X) (hV : IsOpen V) (hx : x ∈ V)
    (he : ∀ y ∈ V, f y = y) (n : ℕ) :
    homologyMap f ({x}ᶜ) ({x}ᶜ) hf n = LinearMap.id := by
  have hc : ({x}ᶜ : Set X) ∪ V = univ := by
    ext y
    simp only [mem_union, mem_compl_iff, mem_singleton_iff, mem_univ, iff_true]
    by_cases hy : y = x
    · exact Or.inr (hy ▸ hx)
    · exact Or.inl hy
  calc
    _ = homologyMap (ContinuousMap.id X) ({x}ᶜ) ({x}ᶜ) (fun _ h => h) n :=
      homologyMap_eq_of_eqOn f (ContinuousMap.id X) _ V _
        isClosed_singleton.isOpen_compl hV hc hf (fun _ h => h) he n
    _ = _ := homologyMap_id _ _

end Submission.Seed.HSPort.hs_newman.Cyclic.Relative
