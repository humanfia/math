-- Adapted from this LOT tree, o180, session x0660, commit
-- 14b55e2317c5203dac93e6e253d5756baf8bd198,
-- Submission/Obl/hs304_local_verdier_construction/GlobalPrimitives.lean.
import Submission.Obl.hs304_compact_source_bounded

/-! Glue near-compact primitives along an exhaustion, with one degree of slack. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_compact_source_bounded

noncomputable section

variable {X : TopCat.{0}}

/-- An open set exhausted by compact sets, with specified open neighborhoods. -/
structure ExhaustionWithin (U : Opens X) where
  compact : ℕ → Set X
  region : ℕ → Opens X
  isCompact : ∀ n, IsCompact (compact n)
  region_le : ∀ n, region n ≤ U
  region_subset : ∀ n, (region n : Set X) ⊆ compact n
  subset_succ : ∀ n, compact n ⊆ region (n + 1)
  cover : U ≤ iSup region

/-- The open regions in an exhaustion are increasing. -/
theorem ExhaustionWithin.monotone {U : Opens X} (E : ExhaustionWithin U) : Monotone E.region :=
  monotone_nat_of_le_succ (fun n => (E.region_subset n).trans (E.subset_succ n))

/-- Locally compact second-countable spaces admit such an exhaustion in every open. -/
def exhaustionWithin [LocallyCompactSpace X] [SecondCountableTopology X]
    (U : Opens X) : ExhaustionWithin U := by
  have : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  let K := CompactExhaustion.choice U
  let V : ℕ → Opens X := fun n =>
    ⟨Subtype.val '' interior (K n), U.isOpen.isOpenMap_subtype_val _ isOpen_interior⟩
  refine
    { compact := fun n => Subtype.val '' K n
      region := V
      isCompact := fun n => (K.isCompact n).image continuous_subtype_val
      region_le := ?_
      region_subset := ?_
      subset_succ := ?_
      cover := ?_ }
  · intro n x hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact y.property
  · intro n
    exact Set.image_mono interior_subset
  · intro n
    exact Set.image_mono (K.subset_interior_succ n)
  · intro x hx
    obtain ⟨n, hn⟩ := K.exists_mem (⟨x, hx⟩ : U)
    exact (Opens.mem_iSup).mpr ⟨n + 1, ⟨⟨x, hx⟩, K.subset_interior_succ n hn, rfl⟩⟩

variable (I : CochainComplex (RealSheaf X) ℤ)

/-- Extend a primitive near a compact set using flasqueness, keeping the
primitive equation on a prescribed smaller open neighborhood. -/
theorem global_section_primitive_on_region (p q : ℤ)
    (hcompact : CompactPrimitives I p q) (hfl : (I.X p).IsFlasque)
    (U : Opens X) (s : (I.X q).obj.obj (op U))
    (hs : (I.d q (q + 1)).hom.app (op U) s = 0)
    (K : Set X) (hK : IsCompact K) (hKU : K ⊆ U)
    (V : Opens X) (hVK : (V : Set X) ⊆ K) :
    ∃ t : (I.X p).obj.obj (op U),
      (I.X q).obj.map (homOfLE (hVK.trans hKU)).op
        ((I.d p q).hom.app (op U) t) =
      (I.X q).obj.map (homOfLE (hVK.trans hKU)).op s := by
  obtain ⟨W, hWU, hKW, tW, htW⟩ := hcompact U s hs K hK hKU
  obtain ⟨t, ht⟩ := (ModuleCat.epi_iff_surjective _).mp
    (hfl.epi (homOfLE hWU).op) tW
  refine ⟨t, ?_⟩
  have hVW : V ≤ W := hVK.trans hKW
  have hW : (I.X q).obj.map (homOfLE hWU).op
      ((I.d p q).hom.app (op U) t) =
      (I.X q).obj.map (homOfLE hWU).op s := by
    rw [← d_res, ht, htW]
  have h := congrArg ((I.X q).obj.map (homOfLE hVW).op) hW
  simpa only [res_res] using! h


/-- Primitives near compact sets in two consecutive degrees glue to a
primitive on an exhausted open set. -/
theorem global_primitive_of_compactPrimitives
    (hfl : ∀ n : ℤ, (I.X n).IsFlasque) (q : ℤ)
    (hhi : CompactPrimitives I (q - 1) q)
    (hlo : CompactPrimitives I (q - 2) (q - 1))
    (U : Opens X) (E : ExhaustionWithin U) (s : (I.X q).obj.obj (op U))
    (hs : (I.d q (q + 1)).hom.app (op U) s = 0) :
    ∃ t : (I.X (q - 1)).obj.obj (op U),
      (I.d (q - 1) q).hom.app (op U) t = s := by
  let Stage : ℕ → Type := fun n =>
    { t : (I.X (q - 1)).obj.obj (op U) //
      (I.X q).obj.map (homOfLE (E.region_le (n + 1))).op
          ((I.d (q - 1) q).hom.app (op U) t) =
        (I.X q).obj.map (homOfLE (E.region_le (n + 1))).op s }
  have raw (n : ℕ) : Nonempty (Stage n) := by
    obtain ⟨t, ht⟩ := global_section_primitive_on_region I (q - 1) q hhi (hfl (q - 1))
      U s hs (E.compact (n + 1)) (E.isCompact (n + 1))
      ((E.subset_succ (n + 1)).trans (E.region_le (n + 2)))
      (E.region (n + 1)) (E.region_subset (n + 1))
    exact ⟨⟨t, ht⟩⟩
  have step (n : ℕ) (a : Stage n) :
      ∃ b : Stage (n + 1),
        (I.X (q - 1)).obj.map (homOfLE (E.region_le n)).op b.val =
          (I.X (q - 1)).obj.map (homOfLE (E.region_le n)).op a.val := by
    let b : Stage (n + 1) := Classical.choice (raw (n + 1))
    have hb : (I.X q).obj.map (homOfLE (E.region_le (n + 1))).op
        ((I.d (q - 1) q).hom.app (op U) b.val) =
        (I.X q).obj.map (homOfLE (E.region_le (n + 1))).op s := by
      have h := congrArg ((I.X q).obj.map
        (homOfLE (E.monotone (Nat.le_succ (n + 1)))).op) b.property
      simpa only [res_res] using h
    let delta : (I.X (q - 1)).obj.obj (op (E.region (n + 1))) :=
      (I.X (q - 1)).obj.map (homOfLE (E.region_le (n + 1))).op b.val -
        (I.X (q - 1)).obj.map (homOfLE (E.region_le (n + 1))).op a.val
    have hd : (I.d (q - 1) ((q - 1) + 1)).hom.app (op (E.region (n + 1))) delta = 0 := by
      rw [show q - 1 + 1 = q from by omega]
      dsimp [delta]
      rw [map_sub, d_res, d_res, hb, a.property, sub_self]
    obtain ⟨W, hWR, hKW, uW, huW⟩ :=
      hlo (E.region (n + 1)) delta hd (E.compact n) (E.isCompact n) (E.subset_succ n)
    have hWU : W ≤ U := hWR.trans (E.region_le (n + 1))
    obtain ⟨u, hu⟩ := (ModuleCat.epi_iff_surjective _).mp
      ((hfl (q - 2)).epi (homOfLE hWU).op) uW
    let t := b.val - (I.d (q - 2) (q - 1)).hom.app (op U) u
    have ht : (I.X q).obj.map (homOfLE (E.region_le (n + 2))).op
        ((I.d (q - 1) q).hom.app (op U) t) =
        (I.X q).obj.map (homOfLE (E.region_le (n + 2))).op s := by
      simpa only [t, map_sub, d_d, sub_zero] using b.property
    refine ⟨⟨t, ht⟩, ?_⟩
    have hW : (I.X (q - 1)).obj.map (homOfLE hWU).op
        ((I.d (q - 2) (q - 1)).hom.app (op U) u) =
        (I.X (q - 1)).obj.map (homOfLE hWU).op b.val -
          (I.X (q - 1)).obj.map (homOfLE hWU).op a.val := by
      rw [← d_res, hu, huW]
      simp only [delta, map_sub, res_res]
    have hVW : E.region n ≤ W := (E.region_subset n).trans hKW
    have hV := congrArg ((I.X (q - 1)).obj.map (homOfLE hVW).op) hW
    simp only [map_sub, res_res] at hV
    change (I.X (q - 1)).obj.map (homOfLE (E.region_le n)).op t = _
    simp only [t, map_sub, hV]
    abel
  let a : ∀ n : ℕ, Stage n := fun n =>
    Nat.rec (Classical.choice (raw 0)) (fun n a => (step n a).choose) n
  have ha (n : ℕ) :
      (I.X (q - 1)).obj.map (homOfLE (E.region_le n)).op (a (n + 1)).val =
        (I.X (q - 1)).obj.map (homOfLE (E.region_le n)).op (a n).val :=
    (step n (a n)).choose_spec
  have hle (i j : ℕ) (hij : i ≤ j) :
      (I.X (q - 1)).obj.map (homOfLE (E.region_le i)).op (a j).val =
        (I.X (q - 1)).obj.map (homOfLE (E.region_le i)).op (a i).val := by
    induction j, hij using Nat.le_induction with
    | base => rfl
    | succ j hij ih =>
      have h := congrArg ((I.X (q - 1)).obj.map (homOfLE (E.monotone hij)).op) (ha j)
      simpa only [res_res, ih] using h
  let sf : ∀ n : ℕ, (I.X (q - 1)).obj.obj (op (E.region n)) := fun n =>
    (I.X (q - 1)).obj.map (homOfLE (E.region_le n)).op (a n).val
  have hc : TopCat.Presheaf.IsCompatible (I.X (q - 1)).obj E.region sf := by
    intro i j
    change (I.X (q - 1)).obj.map
        (homOfLE (inf_le_left : E.region i ⊓ E.region j ≤ E.region i)).op (sf i) =
      (I.X (q - 1)).obj.map
        (homOfLE (inf_le_right : E.region i ⊓ E.region j ≤ E.region j)).op (sf j)
    rcases le_total i j with hij | hji
    · have h := congrArg ((I.X (q - 1)).obj.map
        (homOfLE (inf_le_left : E.region i ⊓ E.region j ≤ E.region i)).op) (hle i j hij)
      simpa only [sf, res_res] using h.symm
    · have h := congrArg ((I.X (q - 1)).obj.map
        (homOfLE (inf_le_right : E.region i ⊓ E.region j ≤ E.region j)).op) (hle j i hji)
      simpa only [sf, res_res] using h
  obtain ⟨t, ht, _⟩ := (I.X (q - 1)).existsUnique_gluing' E.region U
    (fun n => homOfLE (E.region_le n)) E.cover sf hc
  refine ⟨t, ?_⟩
  have hloc (n : ℕ) : (I.X q).obj.map (homOfLE (E.region_le n)).op
      ((I.d (q - 1) q).hom.app (op U) t) =
      (I.X q).obj.map (homOfLE (E.region_le n)).op s := by
    rw [← d_res, ht]
    dsimp [sf]
    rw [d_res]
    have h := congrArg ((I.X q).obj.map (homOfLE (E.monotone (Nat.le_succ n))).op)
      (a n).property
    simpa only [res_res] using h
  let F := I.X q
  let sections : ∀ n : ℕ, F.obj.obj (op (E.region n)) := fun n =>
    F.obj.map (homOfLE (E.region_le n)).op s
  have hscompat : TopCat.Presheaf.IsCompatible F.obj E.region sections := by
    intro i j
    change F.obj.map
        (homOfLE (inf_le_left : E.region i ⊓ E.region j ≤ E.region i)).op (sections i) =
      F.obj.map
        (homOfLE (inf_le_right : E.region i ⊓ E.region j ≤ E.region j)).op (sections j)
    simp only [sections, pres_res_res]
  obtain ⟨g, hg, hu⟩ := F.existsUnique_gluing' E.region U
    (fun n => homOfLE (E.region_le n)) E.cover sections hscompat
  exact (hu _ hloc).trans (hu _ (fun _ => rfl)).symm


/-- A loose but uniform finite cohomological bound for ordinary sections
on every open of a locally compact finite-dimensional space. -/
theorem global_primitive_finiteDimension
    [LocallyCompactSpace X] [SecondCountableTopology X]
    (N : ℕ) (φ : X → (Fin N → ℝ)) (hφ : Continuous φ) (hinj : Function.Injective φ)
    (hfl : ∀ n : ℤ, (I.X n).IsFlasque)
    (hex : ∀ q : ℤ, 0 < q → I.ExactAt q)
    (q : ℤ) (hq : (N : ℤ) + 1 < q) (U : Opens X)
    (s : (I.X q).obj.obj (op U))
    (hs : (I.d q (q + 1)).hom.app (op U) s = 0) :
    ∃ t : (I.X (q - 1)).obj.obj (op U),
      (I.d (q - 1) q).hom.app (op U) t = s := by
  apply global_primitive_of_compactPrimitives I hfl q _ _ U (exhaustionWithin U) s hs
  · exact sectionDimension N X φ hφ hinj I hfl hex (q - 1) q (by omega) (by omega)
  · exact sectionDimension N X φ hφ hinj I hfl hex (q - 2) (q - 1) (by omega) (by omega)

/-- The primitive can retain vanishing on a specified open subset, by
solving once more on that open and extending its correction by flasqueness. -/
theorem relative_primitive_finiteDimension
    [LocallyCompactSpace X] [SecondCountableTopology X]
    (N : ℕ) (φ : X → (Fin N → ℝ)) (hφ : Continuous φ) (hinj : Function.Injective φ)
    (hfl : ∀ n : ℤ, (I.X n).IsFlasque)
    (hex : ∀ q : ℤ, 0 < q → I.ExactAt q)
    (q : ℤ) (hq : (N : ℤ) + 2 < q)
    (U V : Opens X) (hVU : V ≤ U) (s : (I.X q).obj.obj (op U))
    (hs : (I.d q (q + 1)).hom.app (op U) s = 0)
    (hsV : (I.X q).obj.map (homOfLE hVU).op s = 0) :
    ∃ t : (I.X (q - 1)).obj.obj (op U),
      (I.d (q - 1) q).hom.app (op U) t = s ∧
      (I.X (q - 1)).obj.map (homOfLE hVU).op t = 0 := by
  obtain ⟨t, ht⟩ := global_primitive_finiteDimension I N φ hφ hinj hfl hex q (by omega) U s hs
  let tV := (I.X (q - 1)).obj.map (homOfLE hVU).op t
  have htV : (I.d (q - 1) (q - 1 + 1)).hom.app (op V) tV = 0 := by
    rw [show q - 1 + 1 = q from by omega]
    dsimp [tV]
    rw [d_res, ht, hsV]
  obtain ⟨uV, huV⟩ : ∃ uV : (I.X (q - 2)).obj.obj (op V),
      (I.d (q - 2) (q - 1)).hom.app (op V) uV = tV := by
    have H := global_primitive_finiteDimension I N φ hφ hinj hfl hex
      (q - 1) (by omega) V tV htV
    rw [show q - 1 - 1 = q - 2 from by omega] at H
    exact H
  obtain ⟨u, hu⟩ := (ModuleCat.epi_iff_surjective _).mp
    ((hfl (q - 2)).epi (homOfLE hVU).op) uV
  refine ⟨t - (I.d (q - 2) (q - 1)).hom.app (op U) u, ?_, ?_⟩
  · rw [map_sub, d_d, sub_zero, ht]
  · rw [map_sub, ← d_res, hu, huV]
    exact sub_self _


/-- High-degree compactly supported cocycles have primitives with the
same compact support. This is the boundedness input for the compact-section dual. -/
theorem compact_supported_primitive_finiteDimension
    [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    (N : ℕ) (φ : X → (Fin N → ℝ)) (hφ : Continuous φ) (hinj : Function.Injective φ)
    (hfl : ∀ n : ℤ, (I.X n).IsFlasque)
    (hex : ∀ q : ℤ, 0 < q → I.ExactAt q)
    (q : ℤ) (hq : (N : ℤ) + 2 < q)
    (U : Opens X) (s : (I.X q).obj.obj (op U))
    (hs : (I.d q (q + 1)).hom.app (op U) s = 0)
    (K : Set X) (hK : IsCompact K)
    (hsK : ∀ (W : Opens X) (hWU : W ≤ U), Disjoint (W : Set X) K →
      (I.X q).obj.map (homOfLE hWU).op s = 0) :
    ∃ t : (I.X (q - 1)).obj.obj (op U),
      (I.d (q - 1) q).hom.app (op U) t = s ∧
      ∀ (W : Opens X) (hWU : W ≤ U), Disjoint (W : Set X) K →
        (I.X (q - 1)).obj.map (homOfLE hWU).op t = 0 := by
  let V : Opens X := ⟨(U : Set X) \ K, U.isOpen.sdiff hK.isClosed⟩
  have hVU : V ≤ U := fun x hx => hx.1
  have hVK : Disjoint (V : Set X) K := Set.disjoint_left.mpr (fun x hx hxK => hx.2 hxK)
  obtain ⟨t, ht, htV⟩ := relative_primitive_finiteDimension I N φ hφ hinj hfl hex q hq
    U V hVU s hs (hsK V hVU hVK)
  refine ⟨t, ht, fun W hWU hWK => ?_⟩
  have hWV : W ≤ V := fun x hx => ⟨hWU hx, fun hxK => Set.disjoint_left.mp hWK hx hxK⟩
  rw [← res_res hVU hWV, htV, map_zero]

end
end Submission.Obl.hs304_local_verdier_theory_exists
