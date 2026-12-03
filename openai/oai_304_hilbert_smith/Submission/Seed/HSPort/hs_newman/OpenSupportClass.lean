-- HS port (seed package oai_304_hilbert_smith, 2026-10-19). Source: our own LOT tree
-- hilbert_smith_padic_dimension_three, lib 73afa41051ce, obligation o001 `hs_newman` (accepted at 7a6a378dc46f),
-- file Submission/Obl/hs_newman/OpenSupportClass.lean. Proved there under the same toolchain and pins (Lean v4.35.0-rc3,
-- Mathlib 5e0c4e5, lean-pool e9d53e9c). Changes: names and module paths renamed
-- Submission.Obl.* -> Submission.Seed.HSPort.*, Submission.Seed.HilbertSmith ->
-- Submission.Seed.HSPort.HilbertSmith, Submission.<obligation> ->
-- Submission.Seed.HSPort.<obligation>; nothing else. Authors: the LOT sessions of that
-- tree (<team>); license: ours.
module

public import Submission.Seed.HSPort.hs_newman.EuclideanOrientation
import all Submission.Seed.HSPort.hs_newman.RelativePairMaps

/-!
# Compact relative classes on open Euclidean domains

Restriction through excision produces the standard local generators on the
open domain. Their pushforward through its inclusion into the one-point
compactification is the absolute-to-relative projection of the original class.
-/

public section

set_option backward.isDefEq.respectTransparency.types false

open Set Function Mathoverflow1973 SingularMayerVietoris

noncomputable section

namespace Submission.Seed.HSPort.hs_newman.Relative

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma support_open_cover (K V : Set E) (hKV : K ⊆ V) : Kᶜ ∪ V = univ := by
  apply eq_univ_of_forall
  intro x
  by_cases hx : x ∈ K
  · exact Or.inr (hKV hx)
  · exact Or.inl hx

/-- A compact-support class restricted to an open neighborhood of its support. -/
@[expose] def openSupportClass (K V : Set E) (hK : IsCompact K) (hV : IsOpen V)
    (hKV : K ⊆ V) (n : ℕ) (a : SingularHomology (OnePoint E) n) :
    homology ((Subtype.val : V → E) ⁻¹' Kᶜ) n :=
  (excisionEquiv Kᶜ V hK.isClosed.isOpen_compl hV (support_open_cover K V hKV) n).symm
    (compactSupportClass K hK n a)

lemma openSupportClass_push (K V : Set E) (hK : IsCompact K) (hV : IsOpen V)
    (hKV : K ⊆ V) (n : ℕ) (a : SingularHomology (OnePoint E) n) :
    homologyMap (subtypeMap V) ((Subtype.val : V → E) ⁻¹' Kᶜ) Kᶜ
      (excisionMapsTo Kᶜ V) n (openSupportClass K V hK hV hKV n a) =
        compactSupportClass K hK n a :=
  (excisionEquiv Kᶜ V hK.isClosed.isOpen_compl hV (support_open_cover K V hKV) n).apply_symm_apply _

@[expose] def finiteOpenInclusion (V : Set E) : C(V, OnePoint E) :=
  finiteInclusion.comp (subtypeMap V)

lemma finiteOpenInclusion_mapsTo (K V : Set E) :
    MapsTo (finiteOpenInclusion V) ((Subtype.val : V → E) ⁻¹' Kᶜ)
      ((OnePoint.some '' K)ᶜ) :=
  (finiteInclusion_mapsTo K).comp (excisionMapsTo Kᶜ V)

/-- The restricted compact-support class still projects to the same absolute class. -/
theorem openSupportClass_push_compactification (K V : Set E) (hK : IsCompact K)
    (hV : IsOpen V) (hKV : K ⊆ V) (n : ℕ) (a : SingularHomology (OnePoint E) n) :
    homologyMap (finiteOpenInclusion V) ((Subtype.val : V → E) ⁻¹' Kᶜ)
      ((OnePoint.some '' K)ᶜ) (finiteOpenInclusion_mapsTo K V) n
      (openSupportClass K V hK hV hKV n a) = toRelative ((OnePoint.some '' K)ᶜ) n a := by
  unfold finiteOpenInclusion
  rw [← homologyMap_comp (subtypeMap V) finiteInclusion _ Kᶜ _
    (excisionMapsTo Kᶜ V) (finiteInclusion_mapsTo K) n, LinearMap.comp_apply,
    openSupportClass_push, compactSupportClass_push]

lemma openPointEquiv_apply (V : Set E) (hV : IsOpen V) (x : V) (n : ℕ)
    (a : homology ({x}ᶜ : Set V) n) :
    openPointEquiv V hV x.val x.property n a =
      homologyMap (subtypeMap V) ({x}ᶜ) ({x.val}ᶜ)
        (fun y hy => Subtype.val_injective.ne hy) n a := by
  unfold openPointEquiv
  dsimp only
  generalize hs : (by ext y; simp only [mem_preimage, mem_compl_iff, mem_singleton_iff,
    Subtype.ext_iff] : (Subtype.val : V → E) ⁻¹' ({x.val}ᶜ : Set E) = ({x}ᶜ : Set V)) = h
  have hmap (U T : Set V) (hUT : U = T) (f : C(V, E)) (R : Set E)
      (hf : MapsTo f T R) (hg : MapsTo f U R) (a : homology U n) :
      homologyMap f T R hf n (setCongr hUT n a) = homologyMap f U R hg n a := by
    cases hUT
    rfl
  exact hmap _ _ _ _ _ _ _ a

lemma openSupport_point_mapsTo (K V : Set E) (x : V) (hx : x.val ∈ K) :
    MapsTo (ContinuousMap.id V) ((Subtype.val : V → E) ⁻¹' Kᶜ) ({x}ᶜ : Set V) := by
  intro y hy hyx
  change y = x at hyx
  exact hy (hyx ▸ hx)

/-- Localizing the restricted class and returning to the ambient local group
agrees with the absolute local class. -/
theorem openSupportClass_localize (K V : Set E) (hK : IsCompact K) (hV : IsOpen V)
    (hKV : K ⊆ V) (x : V) (hx : x.val ∈ K) (k : ℕ)
    (a : SingularHomology (OnePoint E) (k + 2)) :
    openPointEquiv V hV x.val x.property (k + 2)
      (homologyMap (ContinuousMap.id V) ((Subtype.val : V → E) ⁻¹' Kᶜ) ({x}ᶜ)
        (openSupport_point_mapsTo K V x hx) (k + 2)
        (openSupportClass K V hK hV hKV (k + 2) a)) = euclideanAbsoluteEquiv x.val k a := by
  rw [openPointEquiv_apply]
  rw [← compactSupportClass_localize K hK x.val hx k a, ← openSupportClass_push K V hK hV hKV]
  rw [← LinearMap.comp_apply, homologyMap_comp, ← LinearMap.comp_apply, homologyMap_comp]
  rfl

/-- The restricted oriented class has the standard generators on the open domain. -/
theorem openSupportClass_oriented (n : ℕ) (K V : Set (EuclideanSpace ℝ (Fin (n + 2))))
    (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) (x : V) (hx : x.val ∈ K) :
    openPointEquiv V hV x.val x.property (n + 2)
      (homologyMap (ContinuousMap.id V) ((Subtype.val : V → _) ⁻¹' Kᶜ) ({x}ᶜ)
        (openSupport_point_mapsTo K V x hx) (n + 2)
        (openSupportClass K V hK hV hKV (n + 2) ((orientedEuclideanCoordinate n).symm 1))) =
      pointClass n x.val := by
  rw [openSupportClass_localize K V hK hV hKV x hx, euclideanAbsoluteEquiv_generator]

end Submission.Seed.HSPort.hs_newman.Relative
