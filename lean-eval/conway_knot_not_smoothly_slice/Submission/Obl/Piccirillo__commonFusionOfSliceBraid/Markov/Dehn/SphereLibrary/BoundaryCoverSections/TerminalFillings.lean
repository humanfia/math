-- Adapted from this LOT tree, o022/x0272 at 891cb6e, Submission/Lib/BoundaryCoverSections/TerminalFillings.lean.
-- Adapted from: here:o022
module
public import Mathlib
import all Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.BoundaryCoverSections.ExcisionBasic
import all Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.BoundaryCoverSections.FillingChains
import all Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.BoundaryCoverSections.LocalFillingAlgebra
import all Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.BoundaryCoverSections.PuncturedHomology
import all Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.BoundaryCoverSections.SupportDetection

noncomputable section
namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.BoundaryCoverSections.BoundaryHomology

section
open CategoryTheory Set Function HomologicalComplex
open OpenPair
namespace SupportedHomology
namespace SupportedFillings
attribute [local instance] Fillings.quotientModule Fillings.submoduleModule
variable (A : ModuleCat.{0} ℤ) {X : Type} [TopologicalSpace X]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.SupportedFillings.chains, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/SupportedFillings.lean:27-27, lib 73afa41051ce.
abbrev chains (K : Set X) := RelativeChains.complex A Kᶜ

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.SupportedFillings.value, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/SupportedFillings.lean:28-29, lib 73afa41051ce.
abbrev value (c : (CompactChains.chains A X).X 2) (K : Set X) :=
  ((RelativeChains.projection A Kᶜ).f 2).hom c

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.SupportedFillings.Filling, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/SupportedFillings.lean:30-31, lib 73afa41051ce.
abbrev Filling (c : (CompactChains.chains A X).X 2) (K : Set X) :=
  Fillings.Filling (chains A K) (value A c K)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.SupportedFillings.restriction, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/SupportedFillings.lean:33-34, lib 73afa41051ce.
abbrev restriction {K L : Set X} (h : L ⊆ K) :=
  RelativeChains.restriction A (compl_subset_compl.mpr h)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.SupportedFillings.restriction_comp, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/SupportedFillings.lean:36-40, lib 73afa41051ce.
theorem restriction_comp {K L M : Set X} (h : L ⊆ K) (g : M ⊆ L) :
    restriction A h ≫ restriction A g = restriction A (g.trans h) := by
  apply (cancel_epi (RelativeChains.projection A Kᶜ)).mp
  erw [← Category.assoc, RelativeChains.projection_restriction,
    RelativeChains.projection_restriction, RelativeChains.projection_restriction]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.SupportedFillings.restrict, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/SupportedFillings.lean:46-48, lib 73afa41051ce.
def restrict {c : (CompactChains.chains A X).X 2} {K L : Set X}
    (h : L ⊆ K) : Filling A c K → Filling A c L :=
  Fillings.map (restriction A h) (RelativeChains.restriction_projection A _ 2 c)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.SupportedFillings.restrict_val, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/SupportedFillings.lean:50-52, lib 73afa41051ce.
@[local simp] theorem restrict_val {c : (CompactChains.chains A X).X 2} {K L : Set X}
    (h : L ⊆ K) (b : Filling A c K) :
    (restrict A h b).val = Fillings.mapOpchains (restriction A h) b.val := rfl

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.SupportedFillings.restrict_trans, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/SupportedFillings.lean:54-58, lib 73afa41051ce.
@[local simp] theorem restrict_trans {c : (CompactChains.chains A X).X 2} {K L M : Set X}
    (h : L ⊆ K) (g : M ⊆ L) (b : Filling A c K) :
    restrict A g (restrict A h b) = restrict A (g.trans h) b := by
  apply Subtype.ext
  simp only [restrict_val, Fillings.mapOpchains_comp, restriction_comp]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.SupportedFillings.atPoint, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/SupportedFillings.lean:65-67, lib 73afa41051ce.
def atPoint {c : (CompactChains.chains A X).X 2} {K : Set X}
    {x : X} (hx : x ∈ K) : Filling A c K → Filling A c {x} :=
  restrict A (singleton_subset_iff.mpr hx)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.SupportedFillings.atPoint_restrict, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/SupportedFillings.lean:69-72, lib 73afa41051ce.
@[local simp] theorem atPoint_restrict {c : (CompactChains.chains A X).X 2} {K L : Set X}
    (h : L ⊆ K) {x : X} (hx : x ∈ L) (b : Filling A c K) :
    atPoint A hx (restrict A h b) = atPoint A (h hx) b :=
  restrict_trans A h _ b

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.SupportedFillings.exists_difference, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/SupportedFillings.lean:74-81, lib 73afa41051ce.
/-- A difference of fillings is canonically a third homology class. -/
theorem exists_difference {c : (CompactChains.chains A X).X 2} {K : Set X}
    (b d : Filling A c K) :
    ∃ a : relativeHomology A Kᶜ 3, Fillings.homologyClass (chains A K) a = b.val - d.val := by
  apply (show b.val - d.val ∈ LinearMap.range (Fillings.homologyClass (chains A K)) from ?_)
  rw [Fillings.range_homologyClass]
  change Fillings.boundary (chains A K) (b.val - d.val) = 0
  rw [map_sub, b.property, d.property, sub_self]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.SupportedFillings.atPoint_eq_iff, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/SupportedFillings.lean:83-103, lib 73afa41051ce.
/-- Equality at a point is equivalent to vanishing of the difference class there. -/
theorem atPoint_eq_iff {c : (CompactChains.chains A X).X 2} {K : Set X}
    (b d : Filling A c K) (a : relativeHomology A Kᶜ 3)
    (ha : Fillings.homologyClass (chains A K) a = b.val - d.val)
    {x : X} (hx : x ∈ K) :
    atPoint A hx b = atPoint A hx d ↔
      OpenPair.atPoint A (notMem_compl_iff.mpr hx) 3 a = 0 := by
  have he : Fillings.homologyClass (chains A {x})
      (OpenPair.atPoint A (notMem_compl_iff.mpr hx) 3 a) =
      (atPoint A hx b).val - (atPoint A hx d).val := by
    rw [← Fillings.homologyClass_natural]
    rw [ha, map_sub]
    rfl
  constructor
  · intro h
    apply Fillings.homologyClass_injective (chains A {x})
    rw [he, h, sub_self, map_zero]
  · intro h
    apply Subtype.ext
    apply sub_eq_zero.mp
    rw [← he, h, map_zero]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.SupportedFillings.eq_near_of_atPoint, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/SupportedFillings.lean:105-121, lib 73afa41051ce.
/-- Equality of two local fillings persists on a neighbourhood of a point. -/
theorem eq_near_of_atPoint [T2Space X]
    {c : (CompactChains.chains A X).X 2} {K : Set X}
    (b d : Filling A c K) {x : X} (hx : x ∈ K)
    (h : atPoint A hx b = atPoint A hx d) :
    ∃ W : Set X, IsOpen W ∧ x ∈ W ∧
      ∀ y (hy : y ∈ K), y ∈ W → atPoint A hy b = atPoint A hy d := by
  obtain ⟨a, ha⟩ := exists_difference A b d
  have hx0 := (atPoint_eq_iff A b d a ha hx).mp h
  obtain ⟨W, hW, hxW, haW⟩ := RelativeLocal.zero_near_point A Kᶜ x
    (notMem_compl_iff.mpr hx) 3 a hx0
  refine ⟨W, hW, hxW, fun y hy hyW => (atPoint_eq_iff A b d a ha hy).mpr ?_⟩
  have hy' : y ∉ Kᶜ ∪ Wᶜ := by simp only [mem_union, mem_compl_iff, hy, hyW, not_true_eq_false, or_self, not_false_eq_true]
  have hn := OpenPair.atPoint_restrict A
    (subset_union_left : Kᶜ ⊆ Kᶜ ∪ Wᶜ) hy' 3 a
  rw [haW, map_zero] at hn
  exact hn.symm

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.SupportedFillings.eq_near_of_atPoint_pair, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/SupportedFillings.lean:123-134, lib 73afa41051ce.
/-- Fillings defined on different supports also have locally persistent equality. -/
theorem eq_near_of_atPoint_pair [T2Space X]
    {c : (CompactChains.chains A X).X 2} {K L : Set X}
    (b : Filling A c K) (d : Filling A c L) {x : X}
    (hxK : x ∈ K) (hxL : x ∈ L) (h : atPoint A hxK b = atPoint A hxL d) :
    ∃ W : Set X, IsOpen W ∧ x ∈ W ∧
      ∀ y (hyK : y ∈ K) (hyL : y ∈ L), y ∈ W →
        atPoint A hyK b = atPoint A hyL d := by
  obtain ⟨W, hW, hxW, hEq⟩ := eq_near_of_atPoint A
    (restrict A inter_subset_left b) (restrict A inter_subset_right d)
    (show x ∈ K ∩ L from ⟨hxK, hxL⟩) (by simpa using h)
  refine ⟨W, hW, hxW, fun y hyK hyL hyW => ?_⟩
  let hy : y ∈ K ∩ L := ⟨hyK, hyL⟩
  exact (atPoint_restrict A inter_subset_left hy b).symm.trans
    ((hEq y hy hyW).trans (atPoint_restrict A inter_subset_right hy d))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.SupportedFillings.ext_compact, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/SupportedFillings.lean:136-153, lib 73afa41051ce.
/-- Pointwise equality detects equality of compactly supported fillings. -/
theorem ext_compact [T2Space X] [ChartedSpace Space X]
    {c : (CompactChains.chains A X).X 2} {K : Set X} (hK : IsCompact K)
    (b d : Filling A c K) (h : ∀ x (hx : x ∈ K), atPoint A hx b = atPoint A hx d) :
    b = d := by
  obtain ⟨a, ha⟩ := exists_difference A b d
  have hz : a = 0 := by
    apply (good_compact A hK).2
    intro x hx
    apply Fillings.homologyClass_injective (chains A {x})
    rw [map_zero]
    change Fillings.homologyClass (chains A {x})
      ((homologyMap (restriction A (singleton_subset_iff.mpr (notMem_compl_iff.mp hx))) 3).hom a) = 0
    rw [← Fillings.homologyClass_natural, ha, map_sub]
    exact sub_eq_zero.mpr (congrArg Subtype.val (h x (notMem_compl_iff.mp hx)))
  apply Subtype.ext
  apply sub_eq_zero.mp
  rw [← ha, hz, map_zero]

end SupportedFillings
end SupportedHomology
end

section
open CategoryTheory Set Function HomologicalComplex
open OpenPair
namespace SupportedHomology
namespace SupportedFillings
attribute [local instance] Fillings.quotientModule Fillings.submoduleModule
variable (A : ModuleCat.{0} ℤ) {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace Space X] {c : (CompactChains.chains A X).X 2}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.SupportedFillings.relative_restriction_comp, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/CompactGluing.lean:27-32, lib 73afa41051ce.
theorem relative_restriction_comp {U V W : Set X} (h : U ⊆ V) (g : V ⊆ W) :
    RelativeChains.restriction A h ≫ RelativeChains.restriction A g =
      RelativeChains.restriction A (h.trans g) := by
  apply (cancel_epi (RelativeChains.projection A U)).mp
  erw [← Category.assoc, RelativeChains.projection_restriction,
    RelativeChains.projection_restriction, RelativeChains.projection_restriction]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.SupportedFillings.glue_compact, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/CompactGluing.lean:34-79, lib 73afa41051ce.
/-- Compatible compactly supported fillings glue over a binary union. -/
theorem glue_compact {K L : Set X} (hK : IsCompact K) (hL : IsCompact L)
    (b : Filling A c K) (d : Filling A c L)
    (hbd : ∀ x (hxK : x ∈ K) (hxL : x ∈ L), atPoint A hxK b = atPoint A hxL d) :
    ∃ a : Filling A c (K ∪ L),
      restrict A subset_union_left a = b ∧ restrict A subset_union_right a = d := by
  have he : restrict A inter_subset_left b = restrict A inter_subset_right d := by
    apply ext_compact A (hK.inter_right hL.isClosed)
    intro x hx
    simpa only [atPoint_restrict] using hbd x hx.1 hx.2
  have hm : (K ∩ L)ᶜ ⊆ Kᶜ ∪ Lᶜ := by rw [compl_inter]
  have hab : Fillings.mapOpchains
      (RelativeChains.restriction A (subset_union_left : Kᶜ ⊆ Kᶜ ∪ Lᶜ)) b.val =
      Fillings.mapOpchains
        (RelativeChains.restriction A (subset_union_right : Lᶜ ⊆ Kᶜ ∪ Lᶜ)) d.val := by
    have h := congrArg (fun q => Fillings.mapOpchains (RelativeChains.restriction A hm)
      q.val) he
    change Fillings.mapOpchains (RelativeChains.restriction A hm)
      (Fillings.mapOpchains (RelativeChains.restriction A _) b.val) =
      Fillings.mapOpchains (RelativeChains.restriction A hm)
        (Fillings.mapOpchains (RelativeChains.restriction A _) d.val) at h
    simpa only [Fillings.mapOpchains_comp, relative_restriction_comp] using h
  let z : (RelativeChains.complex A (Kᶜ ∩ Lᶜ)).X 2 :=
    ((RelativeChains.projection A (Kᶜ ∩ Lᶜ)).f 2).hom c
  have hb : Fillings.boundary (RelativeChains.complex A Kᶜ) b.val =
      ((RelativeChains.restriction A inter_subset_left).f 2).hom z := by
    rw [RelativeChains.restriction_projection]
    exact b.property
  have hd : Fillings.boundary (RelativeChains.complex A Lᶜ) d.val =
      ((RelativeChains.restriction A inter_subset_right).f 2).hom z := by
    rw [RelativeChains.restriction_projection]
    exact d.property
  obtain ⟨a, haK, haL⟩ := RelativeMayerVietoris.glue A Kᶜ Lᶜ
    hK.isClosed.isOpen_compl hL.isClosed.isOpen_compl z ⟨b.val, hb⟩ ⟨d.val, hd⟩ hab
  have hU : Kᶜ ∩ Lᶜ ⊆ (K ∪ L)ᶜ := by rw [compl_union]
  let a' : Filling A c (K ∪ L) := Fillings.map (RelativeChains.restriction A hU)
    (RelativeChains.restriction_projection A hU 2 c) a
  refine ⟨a', Subtype.ext ?_, Subtype.ext ?_⟩
  · change Fillings.mapOpchains (RelativeChains.restriction A _)
      (Fillings.mapOpchains (RelativeChains.restriction A hU) a.val) = b.val
    rw [Fillings.mapOpchains_comp, relative_restriction_comp]
    exact congrArg Subtype.val haK
  · change Fillings.mapOpchains (RelativeChains.restriction A _)
      (Fillings.mapOpchains (RelativeChains.restriction A hU) a.val) = d.val
    rw [Fillings.mapOpchains_comp, relative_restriction_comp]
    exact congrArg Subtype.val haL

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.SupportedFillings.glue_finite, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/CompactGluing.lean:81-116, lib 73afa41051ce.
/-- Local assignments represented on a finite compact cover have a global filling. -/
theorem glue_finite {ι : Type*} (s : Finset ι) (K : ι → Set X) (D : Set X)
    (hK : ∀ i ∈ s, IsCompact (K i)) (hKD : ∀ i ∈ s, K i ⊆ D)
    (p : ∀ x, x ∈ D → Filling A c {x})
    (hfill : ∀ i (hi : i ∈ s), ∃ b : Filling A c (K i),
      ∀ x (hx : x ∈ K i), atPoint A hx b = p x (hKD i hi hx)) :
    ∃ a : Filling A c (⋃ i ∈ s, K i),
      ∀ x (hx : x ∈ ⋃ i ∈ s, K i) (hxD : x ∈ D), atPoint A hx a = p x hxD := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty]
    obtain ⟨T, _, hcT⟩ := RelativeChains.exists_chain_carrier A 2 c
    have h0 : value A c (⋃ i ∈ (∅ : Finset ι), K i) = 0 := by
      apply (RelativeChains.projection_eq_zero_iff A (⋃ i ∈ (∅ : Finset ι), K i)ᶜ 2 c).mpr
      exact CompactChains.support_mono A (by simp) 2 hcT
    refine ⟨⟨0, by rw [map_zero, h0]⟩, ?_⟩
    exact fun x hx => (notMem_empty x hx).elim
  | insert i s hi ih =>
    have hKs : ∀ j ∈ s, IsCompact (K j) := fun j hj => hK j (Finset.mem_insert_of_mem hj)
    have hDs : ∀ j ∈ s, K j ⊆ D := fun j hj => hKD j (Finset.mem_insert_of_mem hj)
    obtain ⟨b, hb⟩ := hfill i (Finset.mem_insert_self i s)
    obtain ⟨d, hd⟩ := ih hKs hDs (fun j hj => hfill j (Finset.mem_insert_of_mem hj))
    have hSD : (⋃ j ∈ s, K j) ⊆ D := iUnion₂_subset hDs
    obtain ⟨a, haK, haS⟩ := glue_compact A (hK i (Finset.mem_insert_self i s))
      (s.isCompact_biUnion hKs) b d
      (fun x hxK hxS => (hb x hxK).trans (hd x hxS (hSD hxS)).symm)
    rw [Finset.set_biUnion_insert]
    refine ⟨a, fun x hx hxD => ?_⟩
    rcases hx with hxK | hxS
    · have := hb x hxK
      rw [← haK, atPoint_restrict] at this
      exact this
    · have := hd x hxS hxD
      rw [← haS, atPoint_restrict] at this
      exact this

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.SupportedFillings.glue_locally, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/CompactGluing.lean:118-146, lib 73afa41051ce.
/-- A pointwise assignment which is locally represented by fillings on a compact
set is represented by a single filling. -/
theorem glue_locally {K : Set X} (hK : IsCompact K)
    (p : ∀ x, x ∈ K → Filling A c {x})
    (hloc : ∀ x (hx : x ∈ K), ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∃ b : Filling A c (K ∩ U),
        ∀ y (hyK : y ∈ K) (hyU : y ∈ U), atPoint A (show y ∈ K ∩ U from ⟨hyK, hyU⟩) b = p y hyK) :
    Nonempty (Filling A c K) := by
  classical
  choose U hU hxU b hb using (fun x : K => hloc x.val x.property)
  have hcover : K ⊆ ⋃ x : K, U x := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hU hcover
  obtain ⟨L, hL, hLU, hKL⟩ := hK.finite_compact_cover s U (fun i _ => hU i) hs
  have hLK : ∀ i ∈ s, L i ⊆ K := by
    intro i hi
    rw [hKL]
    exact subset_biUnion_of_mem hi
  have hfill : ∀ i (hi : i ∈ s), ∃ d : Filling A c (L i),
      ∀ x (hx : x ∈ L i), atPoint A hx d = p x (hLK i hi hx) := by
    intro i hi
    let hin : L i ⊆ K ∩ U i := fun x hx => ⟨hLK i hi hx, hLU i hx⟩
    refine ⟨restrict A hin (b i), fun x hx => ?_⟩
    rw [atPoint_restrict]
    exact hb i x (hLK i hi hx) (hLU i hx)
  obtain ⟨a, _⟩ := glue_finite A s L K (fun i _ => hL i) hLK p hfill
  have hKU : K ⊆ ⋃ i ∈ s, L i := hKL.subset
  exact ⟨restrict A hKU a⟩

end SupportedFillings
end SupportedHomology
end

section
open CategoryTheory Set Function HomologicalComplex
open OpenPair
namespace SupportedHomology
namespace SupportedFillings
attribute [local instance] Fillings.quotientModule Fillings.submoduleModule
variable (A : ModuleCat.{0} ℤ) {X : Type} [TopologicalSpace X]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.SupportedFillings.cycle_of_boundary_supported, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/PatchFillings.lean:19-27, lib 73afa41051ce.
/-- The projected chain is a cycle whenever its boundary is supported off the support. -/
theorem cycle_of_boundary_supported (c : (CompactChains.chains A X).X 2) (K : Set X)
    (hc : ((CompactChains.chains A X).d 2 1).hom c ∈ CompactChains.support A Kᶜ 1) :
    ((chains A K).d 2 1).hom (value A c K) = 0 := by
  have h := congrArg (fun f => f.hom c) ((RelativeChains.projection A Kᶜ).comm 2 1)
  change ((chains A K).d 2 1).hom (value A c K) =
    ((RelativeChains.projection A Kᶜ).f 1).hom (((CompactChains.chains A X).d 2 1).hom c) at h
  rw [h, RelativeChains.projection_eq_zero_iff]
  exact hc

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.SupportedFillings.nonempty_on_patch, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/PatchFillings.lean:29-35, lib 73afa41051ce.
/-- There is a filling on any elementary support where the given chain is a cycle. -/
theorem nonempty_on_patch (c : (CompactChains.chains A X).X 2) (P : SupportPatch A X)
    (hc : ((chains A P.support).d 2 1).hom (value A c P.support) = 0) :
    Nonempty (Filling A c P.support) := by
  have : Subsingleton ((chains A P.support).homology 2) := P.homologyTwo_zero
  exact Fillings.nonempty_of_subsingleton (chains A P.support)
    (Fillings.mkCycle (chains A P.support) 2 (value A c P.support) hc)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.SupportedFillings.atPoint_bijective_on_patch, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/PatchFillings.lean:37-44, lib 73afa41051ce.
/-- On an elementary support, restriction of fillings to each point is bijective. -/
theorem atPoint_bijective_on_patch (c : (CompactChains.chains A X).X 2)
    (P : SupportPatch A X)
    (hc : ((chains A P.support).d 2 1).hom (value A c P.support) = 0)
    (x : X) (hx : x ∈ P.support) : Bijective (atPoint A (c := c) hx) := by
  exact Fillings.map_bijective (restriction A (singleton_subset_iff.mpr hx))
    (RelativeChains.restriction_projection A _ 2 c)
    (P.point_bijective x hx 3) (nonempty_on_patch A c P hc)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.SupportedFillings.nonempty_patch_equiv, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/PatchFillings.lean:46-54, lib 73afa41051ce.
/-- Mod-two fillings on an elementary support form a pair. -/
theorem nonempty_patch_equiv (c : (CompactChains.chains (ModuleCat.of ℤ (ZMod 2)) X).X 2)
    (P : SupportPatch (ModuleCat.of ℤ (ZMod 2)) X)
    (hc : ((chains (ModuleCat.of ℤ (ZMod 2)) P.support).d 2 1).hom
      (value (ModuleCat.of ℤ (ZMod 2)) c P.support) = 0) :
    Nonempty (ZMod 2 ≃ Filling (ModuleCat.of ℤ (ZMod 2)) c P.support) := by
  obtain ⟨b⟩ := nonempty_on_patch (ModuleCat.of ℤ (ZMod 2)) c P hc
  exact ⟨P.homologyThreeEquiv.symm.toEquiv.trans
    (Fillings.equivHomology (chains (ModuleCat.of ℤ (ZMod 2)) P.support) b)⟩

end SupportedFillings
end SupportedHomology
end

section
open CategoryTheory Set Function HomologicalComplex
open OpenPair
namespace SupportedHomology
namespace SupportedFillings
attribute [local instance] Fillings.quotientModule Fillings.submoduleModule

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.SupportedFillings.modTwo, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/GlobalFillings.lean:17-17, lib 73afa41051ce.
abbrev modTwo : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod 2)

end SupportedFillings
end SupportedHomology
end

section
open CategoryTheory Set Function HomologicalComplex
open OpenPair
namespace SupportedHomology
namespace SupportedFillings
attribute [local instance] Fillings.quotientModule Fillings.submoduleModule
variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace Space X]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.SupportedFillings.nonempty_of_patch_cover, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/GlobalFillings.lean:21-71, lib 73afa41051ce.
/-- Local two-element filling systems on a compact support glue when every
double cover of that support has a section. -/
theorem nonempty_of_patch_cover (c : (CompactChains.chains modTwo X).X 2)
    {K : Set X} (hK : IsCompact K) {ι : Type*} (P : ι → SupportPatch modTwo X)
    (hcyc : ∀ i, ((chains modTwo (P i).support).d 2 1).hom
      (value modTwo c (P i).support) = 0)
    (hcover : ∀ x ∈ K, ∃ i, x ∈ (P i).domain)
    (hsec : ∀ (W : Type) [TopologicalSpace W] (p : W → K), IsCoveringMap p →
      (∀ x, Nat.card (p ⁻¹' {x}) = 2) →
      ∃ s : K → W, Continuous s ∧ ∀ x, p (s x) = x) :
    Nonempty (Filling modTwo c K) := by
  classical
  let ep (i : ι) : ZMod 2 ≃ Filling modTwo c (P i).support :=
    Classical.choice (nonempty_patch_equiv c (P i) (hcyc i))
  let U (i : ι) : Set K := Subtype.val ⁻¹' (P i).domain
  let F (x : K) := Filling modTwo c {x.val}
  let e (i : ι) (x : K) (hx : x ∈ U i) : ZMod 2 ≃ F x :=
    (ep i).trans (Equiv.ofBijective
      (atPoint modTwo ((P i).domain_subset hx))
      (atPoint_bijective_on_patch modTwo c (P i) (hcyc i) x.val ((P i).domain_subset hx)))
  have hlocal : ∀ i j x (hi : x ∈ U i) (hj : x ∈ U j) a b,
      e i x hi a = e j x hj b →
      ∃ W : Set K, IsOpen W ∧ x ∈ W ∧
        ∀ y (hyI : y ∈ U i) (hyJ : y ∈ U j), y ∈ W →
          e i y hyI a = e j y hyJ b := by
    intro i j x hi hj a b hab
    obtain ⟨W, hW, hxW, hEq⟩ := eq_near_of_atPoint_pair modTwo
      (ep i a) (ep j b) ((P i).domain_subset hi) ((P j).domain_subset hj) hab
    exact ⟨Subtype.val ⁻¹' W, hW.preimage continuous_subtype_val, hxW,
      fun y hyI hyJ hyW => hEq y.val ((P i).domain_subset hyI)
        ((P j).domain_subset hyJ) hyW⟩
  obtain ⟨s, hs⟩ := LocalDoubleSystems.exists_section F U
    (fun i => (P i).isOpen_domain.preimage continuous_subtype_val)
    (fun x => hcover x.val x.property) e hlocal hsec
  apply glue_locally modTwo hK (fun x hx => s ⟨x, hx⟩)
  intro x hx
  obtain ⟨i, a, W, hW, hxW, hWI, hsW⟩ := hs ⟨x, hx⟩
  obtain ⟨O, hO, hOW⟩ := isOpen_induced_iff.mp hW
  have hKO : K ∩ O ⊆ (P i).support := by
    intro y hy
    apply (P i).domain_subset
    have hyW : (⟨y, hy.1⟩ : K) ∈ W := by rw [← hOW]; exact hy.2
    exact hWI hyW
  have hxO : x ∈ O := by
    change (⟨x, hx⟩ : K) ∈ Subtype.val ⁻¹' O
    rw [hOW]
    exact hxW
  refine ⟨O, hO, hxO, restrict modTwo hKO (ep i a), fun y hyK hyO => ?_⟩
  rw [atPoint_restrict]
  have hyW : (⟨y, hyK⟩ : K) ∈ W := by rw [← hOW]; exact hyO
  exact (hsW ⟨y, hyK⟩ hyW).symm

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.SupportedFillings.nonempty_of_compact_boundary_carrier, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/GlobalFillings.lean:73-91, lib 73afa41051ce.
/-- A compactly supported relative cycle bounds if double covers of the support split. -/
theorem nonempty_of_compact_boundary_carrier
    (c : (CompactChains.chains modTwo X).X 2) {K T : Set X}
    (hK : IsCompact K) (hT : IsCompact T) (hTK : T ⊆ Kᶜ)
    (hc : ((CompactChains.chains modTwo X).d 2 1).hom c ∈ CompactChains.support modTwo T 1)
    (hsec : ∀ (W : Type) [TopologicalSpace W] (p : W → K), IsCoveringMap p →
      (∀ x, Nat.card (p ⁻¹' {x}) = 2) →
      ∃ s : K → W, Continuous s ∧ ∀ x, p (s x) = x) :
    Nonempty (Filling modTwo c K) := by
  classical
  have hxT (x : K) : x.val ∈ Tᶜ := fun hx => hTK hx x.property
  choose P hxP hPT using (fun x : K =>
    exists_supportPatch modTwo x.val Tᶜ hT.isClosed.isOpen_compl (hxT x))
  apply nonempty_of_patch_cover c hK P _ (fun x hx => ⟨⟨x, hx⟩, hxP ⟨x, hx⟩⟩) hsec
  intro i
  apply cycle_of_boundary_supported
  apply CompactChains.support_mono modTwo _ 1 hc
  intro y hy hyP
  exact hPT i hyP hy

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_region_boundary_mod_two_vanishing.SupportedFillings.homologyTwo_subsingleton_of_doubleCover_sections, obligation o361, Submission/Obl/hs_corner_region_boundary_mod_two_vanishing/GlobalFillings.lean:93-119, lib 73afa41051ce.
/-- A compact subset of a Hausdorff three-manifold with no nontrivial double
covers has vanishing second ambient supported mod-two homology. -/
theorem homologyTwo_subsingleton_of_doubleCover_sections
    {K : Set X} (hK : IsCompact K)
    (hsec : ∀ (W : Type) [TopologicalSpace W] (p : W → K), IsCoveringMap p →
      (∀ x, Nat.card (p ⁻¹' {x}) = 2) →
      ∃ s : K → W, Continuous s ∧ ∀ x, p (s x) = x) :
    Subsingleton (relativeHomology modTwo Kᶜ 2) := by
  have hz (a : relativeHomology modTwo Kᶜ 2) : a = 0 := by
    obtain ⟨z, rfl⟩ := Fillings.cycleClass_surjective (chains modTwo K) 2 a
    obtain ⟨c, hc⟩ : ∃ c : (CompactChains.chains modTwo X).X 2,
        value modTwo c K = z.val := RelativeChains.projection_surjective modTwo Kᶜ 2 z.val
    have hd : ((CompactChains.chains modTwo X).d 2 1).hom c ∈
        CompactChains.support modTwo Kᶜ 1 := by
      rw [← RelativeChains.projection_eq_zero_iff]
      have h := congrArg (fun f => f.hom c) ((RelativeChains.projection modTwo Kᶜ).comm 2 1)
      change ((chains modTwo K).d 2 1).hom (value modTwo c K) =
        ((RelativeChains.projection modTwo Kᶜ).f 1).hom
          (((CompactChains.chains modTwo X).d 2 1).hom c) at h
      rw [← h, hc]
      exact Fillings.cycle_condition (chains modTwo K) 2 z
    obtain ⟨T, hT, hTK, hdT⟩ := CompactChains.exists_compact_support modTwo Kᶜ 1 _ hd
    have hf := nonempty_of_compact_boundary_carrier c hK hT hTK hdT hsec
    apply Fillings.class_zero_of_nonempty (chains modTwo K) z
    obtain ⟨b⟩ := hf
    exact ⟨⟨b.val, b.property.trans hc⟩⟩
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩

end SupportedFillings
end SupportedHomology
end

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.BoundaryCoverSections.BoundaryHomology
end
