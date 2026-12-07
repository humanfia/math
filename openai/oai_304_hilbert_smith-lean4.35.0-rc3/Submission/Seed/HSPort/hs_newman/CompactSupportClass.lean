-- HS port (seed package oai_304_hilbert_smith, 2026-10-19). Source: our own LOT tree
-- hilbert_smith_padic_dimension_three, lib 73afa41051ce, obligation o001 `hs_newman` (accepted at 7a6a378dc46f),
-- file Submission/Obl/hs_newman/CompactSupportClass.lean. Proved there under the same toolchain and pins (Lean v4.35.0-rc3,
-- Mathlib 5e0c4e5, lean-pool e9d53e9c). Changes: names and module paths renamed
-- Submission.Obl.* -> Submission.Seed.HSPort.*, Submission.Seed.HilbertSmith ->
-- Submission.Seed.HSPort.HilbertSmith, Submission.<obligation> ->
-- Submission.Seed.HSPort.<obligation>; nothing else. Authors: the LOT sessions of that
-- tree (<team>); license: ours.
module

public import Submission.Seed.HSPort.hs_newman.TranslationOrientation

/-!
# Relative fundamental classes supported on compact Euclidean sets

The finite chart in the one-point compactification identifies compactly
supported relative homology with relative homology in the compactification.
-/

public section

open Set Function Mathoverflow1973 SingularMayerVietoris

noncomputable section

namespace Submission.Seed.HSPort.hs_newman.Relative

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

@[expose] def finiteInclusion : C(E, OnePoint E) := ⟨OnePoint.some, OnePoint.continuous_coe⟩

@[expose] def finiteRangeHomeomorph : E ≃ₜ range (OnePoint.some : E → OnePoint E) :=
  OnePoint.isOpenEmbedding_coe.isEmbedding.toHomeomorph

theorem finiteInclusion_mapsTo (K : Set E) :
    MapsTo (finiteInclusion : C(E, OnePoint E)) Kᶜ ((OnePoint.some '' K)ᶜ) := by
  intro x hx
  change (x : OnePoint E) ∉ OnePoint.some '' K
  simpa only [mem_compl_iff, OnePoint.coe_injective.mem_set_image] using hx

theorem compactSupport_cover (K : Set E) :
    (OnePoint.some '' K)ᶜ ∪ range (OnePoint.some : E → OnePoint E) = univ := by
  apply eq_univ_of_forall
  intro x
  by_cases hx : x ∈ range (OnePoint.some : E → OnePoint E)
  · exact Or.inr hx
  · exact Or.inl (fun h => hx (image_subset_range _ _ h))

/-- Excision through the finite chart in the one-point compactification. -/
def compactSupportEquiv (K : Set E) (hK : IsCompact K) (n : ℕ) :
    homology Kᶜ n ≃ₗ[ℤ] homology ((OnePoint.some '' K)ᶜ : Set (OnePoint E)) n :=
  (homeomorphEquiv (finiteRangeHomeomorph : E ≃ₜ _) Kᶜ
    ((Subtype.val : range (OnePoint.some : E → OnePoint E) → OnePoint E) ⁻¹'
      ((OnePoint.some '' K)ᶜ))
    (fun x => by
      change x ∉ K ↔ (x : OnePoint E) ∉ OnePoint.some '' K
      rw [OnePoint.coe_injective.mem_set_image]) n).trans
    (excisionEquiv ((OnePoint.some '' K)ᶜ) (range (OnePoint.some : E → OnePoint E))
      (hK.image OnePoint.continuous_coe).isClosed.isOpen_compl OnePoint.isOpen_range_coe
      (compactSupport_cover K) n)

lemma compactSupportEquiv_apply (K : Set E) (hK : IsCompact K) (n : ℕ)
    (a : homology Kᶜ n) :
    compactSupportEquiv K hK n a =
      homologyMap (finiteInclusion : C(E, OnePoint E)) Kᶜ ((OnePoint.some '' K)ᶜ)
        (finiteInclusion_mapsTo K) n a := by
  change (homologyMap _ _ _ _ n) ((homologyMap _ _ _ _ n) a) = _
  rw [← LinearMap.comp_apply, homologyMap_comp]
  rfl

/-- Restrict an absolute class to a compact support in Euclidean space. -/
@[expose] def compactSupportClass (K : Set E) (hK : IsCompact K) (n : ℕ)
    (a : SingularHomology (OnePoint E) n) : homology Kᶜ n :=
  (compactSupportEquiv K hK n).symm (toRelative ((OnePoint.some '' K)ᶜ) n a)

lemma compactSupportClass_push (K : Set E) (hK : IsCompact K) (n : ℕ)
    (a : SingularHomology (OnePoint E) n) :
    homologyMap (finiteInclusion : C(E, OnePoint E)) Kᶜ ((OnePoint.some '' K)ᶜ)
      (finiteInclusion_mapsTo K) n (compactSupportClass K hK n a) =
        toRelative ((OnePoint.some '' K)ᶜ) n a := by
  rw [← compactSupportEquiv_apply]
  exact (compactSupportEquiv K hK n).apply_symm_apply _

lemma setCongr_homologyMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (U : Set X) {V T : Set Y} (h : V = T)
    (hf : MapsTo f U V) (hg : MapsTo f U T) (n : ℕ) (a : homology U n) :
    setCongr h n (homologyMap f U V hf n a) = homologyMap f U T hg n a := by
  cases h
  rfl

/-- The finite chart identifies local relative homology at a finite point. -/
def finitePointEquiv (x : E) (n : ℕ) :
    homology ({x}ᶜ : Set E) n ≃ₗ[ℤ] homology ({(x : OnePoint E)}ᶜ : Set (OnePoint E)) n :=
  (compactSupportEquiv {x} isCompact_singleton n).trans (setCongr (by simp) n)

lemma finitePointEquiv_apply (x : E) (n : ℕ) (a : homology ({x}ᶜ : Set E) n) :
    finitePointEquiv x n a =
      homologyMap (finiteInclusion : C(E, OnePoint E)) ({x}ᶜ) ({(x : OnePoint E)}ᶜ)
        (fun y hy => OnePoint.coe_injective.ne hy) n a := by
  change setCongr _ n (compactSupportEquiv {x} isCompact_singleton n a) = _
  rw [compactSupportEquiv_apply]
  exact setCongr_homologyMap _ _ _ _ (fun y hy => OnePoint.coe_injective.ne hy) n a

/-- Absolute and Euclidean local homology in the same coordinates. -/
@[expose] def euclideanAbsoluteEquiv (x : E) (k : ℕ) :
    SingularHomology (OnePoint E) (k + 2) ≃ₗ[ℤ] homology ({x}ᶜ : Set E) (k + 2) :=
  (onePointAbsoluteEquiv (x : OnePoint E) k).trans (finitePointEquiv x (k + 2)).symm

lemma euclideanAbsoluteEquiv_push (x : E) (k : ℕ)
    (a : SingularHomology (OnePoint E) (k + 2)) :
    finitePointEquiv x (k + 2) (euclideanAbsoluteEquiv x k a) =
      toRelative ({(x : OnePoint E)}ᶜ) (k + 2) a := by
  change finitePointEquiv x (k + 2)
    ((finitePointEquiv x (k + 2)).symm (onePointAbsoluteEquiv (x : OnePoint E) k a)) = _
  rw [LinearEquiv.apply_symm_apply, onePointAbsoluteEquiv_apply]

end Submission.Seed.HSPort.hs_newman.Relative
