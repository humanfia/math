-- Adapted from LOT tree oai_304_hilbert_smith, obligation o194, session x0692,
-- commit 82d9ccc9b6cdf264ed30d48474226111fc67ce75, file Submission/Obl/hs304_geometric_pole_rows/SemialgebraicSource/SourceModels/AffineSpanParameters.lean.
-- Earlier source attribution is preserved below.
-- Adapted from this LOT tree oai_304_hilbert_smith, obligation o173, session x0756,
-- commit db2b3e7, file Submission/Obl/hs304_semialgebraic_sphere_comparison/SourceModels/AffineSpanParameters.lean.
-- Existing source credits, including x0610 source-model provenance, are retained below.
-- Adapted from LOT tree oai_304_hilbert_smith, obligation o165, session x0610,
-- commit 7f573f3, file Submission/Obl/hs304_concrete_sphere_lattice/AffineSpanParameters.lean.
-- Original attribution comments, where present, are retained below.
import Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels.PolynomialSourceMaps
import Mathlib.Analysis.Convex.Intrinsic

set_option autoImplicit false

namespace Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels

open Set

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

/-- Every nonempty compact convex subset has an affine coordinate
parametrization in which it is compact and has nonempty ambient interior.
The affine parametrization is retained, not only the subspace homeomorphism. -/
theorem compact_convex_affine_parameters {n : ℕ} (T : Set (Fin n → ℝ))
    (hTc : Convex ℝ T) (hTk : IsCompact T) (hTne : T.Nonempty) :
    ∃ (m : ℕ) (A : (Fin m → ℝ) →ᵃ[ℝ] (Fin n → ℝ))
      (h : ↥(A ⁻¹' T) ≃ₜ T),
      (∀ x, (h x).val = A x.val) ∧
      (interior (A ⁻¹' T)).Nonempty ∧ IsCompact (A ⁻¹' T) := by
  classical
  obtain ⟨p, hp⟩ := hTne
  let P := affineSpan ℝ T
  let p' : P := ⟨p, subset_affineSpan ℝ T hp⟩
  let : Nonempty P := ⟨p'⟩
  let φ := AffineIsometryEquiv.constVSub ℝ p'
  let m := Module.finrank ℝ P.direction
  let v : (Fin m → ℝ) ≃L[ℝ] P.direction := (Module.finBasis ℝ P.direction).equivFunL.symm
  let ψ : P ≃ₜ (Fin m → ℝ) := φ.toHomeomorph.trans v.symm.toHomeomorph
  let A : (Fin m → ℝ) →ᵃ[ℝ] (Fin n → ℝ) :=
    P.subtype.comp (φ.symm.toAffineEquiv.toAffineMap.comp v.toLinearEquiv.toAffineMap)
  let t := A ⁻¹' T
  have hA : ∀ x, A x = (ψ.symm x).val := fun _ => rfl
  let h : t ≃ₜ T :=
    { toFun := fun x => ⟨A x.val, x.property⟩
      invFun := fun y => ⟨ψ ⟨y.val, subset_affineSpan ℝ T y.property⟩, by
        change A (ψ ⟨y.val, subset_affineSpan ℝ T y.property⟩) ∈ T
        rw [hA, ψ.symm_apply_apply]
        exact y.property⟩
      left_inv := by
        intro x
        apply Subtype.ext
        change ψ (ψ.symm x.val) = x.val
        exact ψ.apply_symm_apply x.val
      right_inv := by
        intro y
        apply Subtype.ext
        change A (ψ ⟨y.val, subset_affineSpan ℝ T y.property⟩) = y.val
        rw [hA, ψ.symm_apply_apply]
      continuous_toFun := by
        apply Continuous.subtype_mk
        exact A.continuous_of_finiteDimensional.comp continuous_subtype_val
      continuous_invFun := by
        apply Continuous.subtype_mk
        exact ψ.continuous.comp (continuous_subtype_val.subtype_mk _) }
  have himage : ψ '' ((Subtype.val : P → (Fin n → ℝ)) ⁻¹' T) = t := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change A (ψ y) ∈ T
      rw [hA, ψ.symm_apply_apply]
      exact hy
    · intro hx
      exact ⟨ψ.symm x, hx, ψ.apply_symm_apply x⟩
  have htInterior : (interior t).Nonempty := by
    rw [← himage, ← ψ.image_interior, Set.image_nonempty]
    have hi := Set.Nonempty.intrinsicInterior hTc ⟨p, hp⟩
    simpa only [intrinsicInterior, Set.image_nonempty] using hi
  let : CompactSpace T := isCompact_iff_compactSpace.mp hTk
  let : CompactSpace t := h.symm.compactSpace
  exact ⟨m, A, h, fun _ => rfl, htInterior, isCompact_iff_compactSpace.mpr inferInstance⟩

end

end Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels
