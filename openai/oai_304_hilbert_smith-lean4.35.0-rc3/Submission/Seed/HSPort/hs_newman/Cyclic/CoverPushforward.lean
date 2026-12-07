-- HS port (seed package oai_304_hilbert_smith, 2026-10-19). Source: our own LOT tree
-- hilbert_smith_padic_dimension_three, lib 73afa41051ce, obligation o001 `hs_newman` (accepted at 7a6a378dc46f),
-- file Submission/Obl/hs_newman/Cyclic/CoverPushforward.lean. Proved there under the same toolchain and pins (Lean v4.35.0-rc3,
-- Mathlib 5e0c4e5, lean-pool e9d53e9c). Changes: names and module paths renamed
-- Submission.Obl.* -> Submission.Seed.HSPort.*, Submission.Seed.HilbertSmith ->
-- Submission.Seed.HSPort.HilbertSmith, Submission.<obligation> ->
-- Submission.Seed.HSPort.<obligation>; nothing else. Authors: the LOT sessions of that
-- tree (<team>); license: ours.
module

/- Adapted from this tree’s o008 branch, commit ced747d, CoverPushforward.lean.
   Namespace/import paths are changed; legacy files use public module exports. -/

public import Submission.Seed.HSPort.hs_newman.Cyclic.CoverCharts
public import Submission.Seed.HSPort.hs_newman.Cyclic.LocalContributions
public import Submission.Seed.HSPort.hs_newman.Cyclic.LocalMaps

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Topology

noncomputable section

namespace Submission.Seed.HSPort.hs_newman.Cyclic

namespace CoverChart

open Relative

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {ι : Type} {f : C(X, Y)} {y : Y} (c : CoverChart f y ι)

theorem sheet_complement_fiber (i : ι) :
    (Subtype.val : c.sheet i → X) ⁻¹' (f ⁻¹' {y})ᶜ =
      (Subtype.val : c.sheet i → X) ⁻¹' ({c.point i}ᶜ : Set X) := by
  ext x
  simp only [mem_preimage, mem_compl_iff, mem_singleton_iff]
  constructor
  · intro h he
    exact h (he ▸ c.point_maps i)
  · intro h he
    have hh : x.val ∈ ({c.point i} : Set X) := c.sheet_fiber i ▸
      (show x.val ∈ c.sheet i ∩ f ⁻¹' {y} from ⟨x.property, he⟩)
    exact h hh

theorem sheet_source_mapsTo (i : ι) :
    MapsTo (subtypeMap (c.sheet i))
      ((Subtype.val : c.sheet i → X) ⁻¹' (f ⁻¹' {y})ᶜ) ({c.point i}ᶜ) := by
  intro x hx
  exact (congrArg (fun S => x ∈ S) (c.sheet_complement_fiber i)).mp hx

theorem sheet_source_bijective [T1Space X] (i : ι) (n : ℕ) :
    Bijective (homologyMap (subtypeMap (c.sheet i))
      ((Subtype.val : c.sheet i → X) ⁻¹' (f ⁻¹' {y})ᶜ)
      ({c.point i}ᶜ) (c.sheet_source_mapsTo i) n) := by
  have hc : ({c.point i}ᶜ : Set X) ∪ c.sheet i = univ := by
    apply Set.eq_univ_of_forall
    intro x
    by_cases hx : x = c.point i
    · exact Or.inr (hx ▸ c.point_mem_sheet i)
    · exact Or.inl hx
  generalize_proofs hmaps
  revert hmaps
  rw [c.sheet_complement_fiber i]
  intro hmaps
  exact excision_bijective ({c.point i}ᶜ) (c.sheet i) isClosed_singleton.isOpen_compl
      (c.open_sheet i) hc n

/-- The class on a sheet is the local class at its unique fiber point. -/
@[expose] def sheetSourceEquiv [T1Space X] (i : ι) (n : ℕ) :
    homology ((Subtype.val : c.sheet i → X) ⁻¹' (f ⁻¹' {y})ᶜ) n ≃ₗ[ℤ]
      homology ({c.point i}ᶜ : Set X) n :=
  LinearEquiv.ofBijective (homologyMap (subtypeMap (c.sheet i))
    ((Subtype.val : c.sheet i → X) ⁻¹' (f ⁻¹' {y})ᶜ)
    ({c.point i}ᶜ) (c.sheet_source_mapsTo i) n) (c.sheet_source_bijective i n)

theorem sheet_target_mapsTo (i : ι) :
    MapsTo (f.comp (subtypeMap (c.sheet i)))
      ((Subtype.val : c.sheet i → X) ⁻¹' (f ⁻¹' {y})ᶜ) ({y}ᶜ) := fun _ h => h

theorem sheetHomeomorph_fst (i : ι) (x : c.sheet i) :
    ((c.sheetHomeomorph i).symm x).val = f x.val := by
  have h := c.proj_lift i ((c.sheetHomeomorph i).symm x)
  have he : c.lift i ((c.sheetHomeomorph i).symm x) = x.val :=
    congrArg Subtype.val ((c.sheetHomeomorph i).apply_symm_apply x)
  exact h.symm.trans (congrArg f he)

theorem sheet_target_bijective [T1Space Y] (i : ι) (n : ℕ) :
    Bijective (homologyMap (f.comp (subtypeMap (c.sheet i)))
      ((Subtype.val : c.sheet i → X) ⁻¹' (f ⁻¹' {y})ᶜ)
      ({y}ᶜ) (c.sheet_target_mapsTo i) n) := by
  let D := (Subtype.val : c.sheet i → X) ⁻¹' (f ⁻¹' {y})ᶜ
  let T := (Subtype.val : c.base → Y) ⁻¹' ({y}ᶜ : Set Y)
  have he : ∀ x : c.sheet i, x ∈ D ↔ (c.sheetHomeomorph i).symm x ∈ T := by
    intro x
    change (f x.val ≠ y) ↔ ((c.sheetHomeomorph i).symm x).val ≠ y
    rw [c.sheetHomeomorph_fst]
  have hc : ({y}ᶜ : Set Y) ∪ c.base = univ := by
    apply Set.eq_univ_of_forall
    intro z
    by_cases hz : z = y
    · exact Or.inr (hz ▸ c.mem_base)
    · exact Or.inl hz
  let e := (homeomorphEquiv (c.sheetHomeomorph i).symm D T he n).trans
    (excisionEquiv ({y}ᶜ) c.base isClosed_singleton.isOpen_compl c.open_base hc n)
  have hmap : e.toLinearMap = homologyMap (f.comp (subtypeMap (c.sheet i)))
      D ({y}ᶜ) (c.sheet_target_mapsTo i) n := by
    change (homologyMap (subtypeMap c.base) T ({y}ᶜ) _ n).comp
      (homologyMap (c.sheetHomeomorph i).symm D T _ n) = _
    rw [homologyMap_comp]
    have hfun : (subtypeMap c.base).comp (c.sheetHomeomorph i).symm =
        f.comp (subtypeMap (c.sheet i)) := by
      ext x
      exact c.sheetHomeomorph_fst i x
    congr 1
  exact hmap ▸ e.bijective

/-- A sheet maps isomorphically onto the target local homology. -/
@[expose] def sheetTargetEquiv [T1Space Y] (i : ι) (n : ℕ) :
    homology ((Subtype.val : c.sheet i → X) ⁻¹' (f ⁻¹' {y})ᶜ) n ≃ₗ[ℤ]
      homology ({y}ᶜ : Set Y) n :=
  LinearEquiv.ofBijective (homologyMap (f.comp (subtypeMap (c.sheet i)))
    ((Subtype.val : c.sheet i → X) ⁻¹' (f ⁻¹' {y})ᶜ)
    ({y}ᶜ) (c.sheet_target_mapsTo i) n) (c.sheet_target_bijective i n)

/-- Transport of a local class through one sheet of a covering. -/
@[expose] def pointEquiv [T1Space X] [T1Space Y] (i : ι) (n : ℕ) :
    homology ({c.point i}ᶜ : Set X) n ≃ₗ[ℤ] homology ({y}ᶜ : Set Y) n :=
  (c.sheetSourceEquiv i n).symm.trans (c.sheetTargetEquiv i n)

theorem pointEquiv_sheetSourceEquiv [T1Space X] [T1Space Y] (i : ι) (n : ℕ)
    (a : homology ((Subtype.val : c.sheet i → X) ⁻¹' (f ⁻¹' {y})ᶜ) n) :
    c.pointEquiv i n (c.sheetSourceEquiv i n a) = c.sheetTargetEquiv i n a := by
  simp only [pointEquiv, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

theorem sheet_unique_fiber (i : ι) :
    ∀ x ∈ c.sheet i, f x = y → x = c.point i := by
  intro x hx hfx
  have h : x ∈ ({c.point i} : Set X) := c.sheet_fiber i ▸
    (show x ∈ c.sheet i ∩ f ⁻¹' {y} from ⟨hx, hfx⟩)
  exact h

/-- The sheet transport is the neighborhood-independent local pushforward. -/
theorem pointEquiv_eq_localPushOn [T1Space X] [T1Space Y] (i : ι) (n : ℕ) :
    (c.pointEquiv i n).toLinearMap =
      localPushOn f (c.point i) y (c.sheet i) (c.open_sheet i)
        (c.point_mem_sheet i) (c.sheet_unique_fiber i) n := by
  have hD : (Subtype.val : c.sheet i → X) ⁻¹' (f ⁻¹' {y})ᶜ =
      ({(⟨c.point i, c.point_mem_sheet i⟩ : c.sheet i)}ᶜ : Set (c.sheet i)) := by
    rw [c.sheet_complement_fiber i]
    ext z
    simp only [mem_preimage, mem_compl_iff, mem_singleton_iff, Subtype.ext_iff]
  have hcomp := localPushOn_comp_of_subspace_eq f (c.point i) y (c.sheet i)
    (c.open_sheet i) (c.point_mem_sheet i) (c.sheet_unique_fiber i) n _ hD
    (c.sheet_source_mapsTo i) (c.sheet_target_mapsTo i)
  ext a
  obtain ⟨b, rfl⟩ := (c.sheetSourceEquiv i n).surjective a
  rw [LinearEquiv.coe_coe, pointEquiv_sheetSourceEquiv]
  exact (congrArg (fun k => k b) hcomp).symm

/-- The local pushforward of a covering is the sum of the local pushforwards
at the points of its fiber. -/
theorem pushforward_eq_sum [T1Space X] [T1Space Y] [Fintype ι] (n : ℕ)
    (a : homology (f ⁻¹' {y})ᶜ n) :
    supportMap f (f ⁻¹' {y}) {y} Subset.rfl n a =
      ∑ i, c.pointEquiv i n (localizePoint (c.point i) (c.point_maps i) n a) := by
  have hU : IsOpen (f ⁻¹' {y})ᶜ := (isClosed_singleton.preimage f.continuous).isOpen_compl
  rw [supportMap, homologyMap_sum_of_disjoint f (f ⁻¹' {y})ᶜ ({y}ᶜ)
    (fun _ h => h) c.sheet hU c.open_sheet c.disjoint c.complement_fiber_cover]
  apply Finset.sum_congr rfl
  intro i _
  have hloc := disjointHomology_component_localize (f ⁻¹' {y})ᶜ c.sheet
    hU c.open_sheet c.disjoint c.complement_fiber_cover i (c.point i)
    (c.point_mem_sheet i) (not_not.mpr (c.point_maps i)) n a
  change c.sheetTargetEquiv i n _ = c.pointEquiv i n _
  have hs : localizePoint (c.point i) (c.point_maps i) n a =
      c.sheetSourceEquiv i n
        (disjointHomologyEquiv (f ⁻¹' {y})ᶜ c.sheet hU c.open_sheet
          c.disjoint c.complement_fiber_cover n a i) := hloc
  rw [hs, pointEquiv_sheetSourceEquiv]

end CoverChart

namespace Relative

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable [T1Space X] [T1Space Y] {ι : Type} [Fintype ι]

/-- Compact fundamental-class uniqueness turns the local sheet formula into
the global multiplication formula. The hypotheses here are precisely the
local detection and compatible orientation properties supplied by compact
manifold fundamental classes. -/
theorem coverPushforward_eq_card_smul (f : C(X, Y)) (L : Set Y) (n : ℕ)
    (c : ∀ y ∈ L, CoverChart f y ι)
    (μ : homology (f ⁻¹' L)ᶜ n) (ν : homology Lᶜ n)
    (hlocal : ∀ y (hy : y ∈ L) i,
      (c y hy).pointEquiv i n
        (localizePoint ((c y hy).point i)
          (show (c y hy).point i ∈ f ⁻¹' L from
            (congrArg (fun z => z ∈ L) ((c y hy).point_maps i)).mpr hy) n μ) =
        localizePoint y hy n ν)
    (hdetect : ∀ a b : homology Lᶜ n,
      (∀ y (hy : y ∈ L), localizePoint y hy n a = localizePoint y hy n b) → a = b) :
    supportMap f (f ⁻¹' L) L Subset.rfl n μ = Fintype.card ι • ν := by
  apply hdetect
  intro y hy
  have hfiber : f ⁻¹' {y} ⊆ f ⁻¹' L := preimage_mono (singleton_subset_iff.mpr hy)
  have hnat := supportMap_localize f (K := f ⁻¹' L) (K' := f ⁻¹' {y})
    (L := L) (L' := {y}) Subset.rfl Subset.rfl hfiber (singleton_subset_iff.mpr hy) n
  have he := congrArg (fun k => k μ) hnat
  change localizePoint y hy n (supportMap f (f ⁻¹' L) L Subset.rfl n μ) =
    supportMap f (f ⁻¹' {y}) {y} Subset.rfl n (localize hfiber n μ) at he
  rw [he, (c y hy).pushforward_eq_sum]
  calc
    _ = ∑ _i : ι, localizePoint y hy n ν := by
      apply Finset.sum_congr rfl
      intro i _
      have hcomp := localizePoint_trans hfiber ((c y hy).point i)
        ((c y hy).point_maps i) n
      rw [← LinearMap.comp_apply, hcomp]
      exact hlocal y hy i
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, map_nsmul]

end Relative

end Submission.Seed.HSPort.hs_newman.Cyclic
