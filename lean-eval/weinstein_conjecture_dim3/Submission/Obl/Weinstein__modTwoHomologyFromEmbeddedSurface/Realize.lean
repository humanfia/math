import Submission.Obl.Weinstein__modTwoHomologyFromEmbeddedSurface.Neighborhood

namespace Submission.Obl.Weinstein__modTwoHomologyFromEmbeddedSurface

open Set Filter Topology Function Module
open scoped Manifold ContDiff
open Submission.Lib.ModTwoCech

noncomputable section

variable {M : Type*} [TopologicalSpace M]

/-- Splitting the edge cocycle over a compact set moves the given homology class off
that compact set. A splitting is specified by locally constant sheet labels. -/
def ControlsSupport (z : H2 M) {ι : Type*} (U : ι → Set M) (a : ι → ι → ZMod 2) : Prop :=
  ∀ (K : Set M), IsCompact K → ∀ b : ι → M → ZMod 2,
    (∀ i, ∀ x ∈ U i ∩ K, ∀ᶠ y in 𝓝[K] x, b i y = b i x) →
    (∀ i j, ∀ x ∈ U i ∩ U j ∩ K, b j x + b i x = a i j) →
    z ∈ (inclusion Kᶜ).range

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [ChartedSpace H M] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  [IsManifold I ∞ M] [CompactSpace M] [T2Space M]

/-- A sign cocycle controlling the supports of a class supplies its representing surface. -/
theorem surface_of_support_cocycle (hdim : finrank ℝ E = 3) (z : H2 M) {ι : Type*}
    (U : ι → Set M) (ho : ∀ i, IsOpen (U i)) (hu : ∀ x, ∃ i, x ∈ U i)
    (a : ι → ι → ZMod 2)
    (ha : ∀ i j k, (U i ∩ U j ∩ U k).Nonempty → a j k + a i j = a i k)
    (hz : ControlsSupport z U a) :
    ∃ (s : Set M) (_ : ChartedSpace (Fin 2 → ℝ) s) (_ : IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ s)
      (_ : CompactSpace s), ContMDiff 𝓘(ℝ, Fin 2 → ℝ) I ∞ (Subtype.val : s → M) ∧
      (∀ y : s, Injective (mfderiv 𝓘(ℝ, Fin 2 → ℝ) I (Subtype.val : s → M) y)) ∧
      ∃ y : H2 s, inclusion s y = z := by
  obtain ⟨s, C, hC, hcs, hs, hi, _, b, _, _, _, hb, hab⟩ :=
    Submission.Lib.SmoothZeroSurface.exists_surface_trivializing_sign_cocycle (I := I) hdim U ho hu a ha
  let := C
  let := hcs
  obtain ⟨V, hV, hsV, hrange⟩ := exists_neighborhood_range I (S := s)
  have h := hz Vᶜ hV.isClosed_compl.isCompact b
    (fun i x hx => (hb i x ⟨hx.1, fun h => hx.2 (hsV h)⟩).filter_mono nhdsWithin_le_nhds)
    (fun i j x hx => hab i j x ⟨hx.1, fun h => hx.2 (hsV h)⟩)
  rw [compl_compl] at h
  exact ⟨s, C, hC, hcs, hs, hi, hrange h⟩

end

end Submission.Obl.Weinstein__modTwoHomologyFromEmbeddedSurface
