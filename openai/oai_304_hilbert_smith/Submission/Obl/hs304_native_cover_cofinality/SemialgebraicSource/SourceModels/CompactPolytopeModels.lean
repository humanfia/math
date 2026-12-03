-- Adapted from LOT tree oai_304_hilbert_smith, obligation o194, session x0692,
-- commit 82d9ccc9b6cdf264ed30d48474226111fc67ce75, file Submission/Obl/hs304_geometric_pole_rows/SemialgebraicSource/SourceModels/CompactPolytopeModels.lean.
-- Earlier source attribution is preserved below.
-- Adapted from this LOT tree oai_304_hilbert_smith, obligation o173, session x0756,
-- commit db2b3e7, file Submission/Obl/hs304_semialgebraic_sphere_comparison/SourceModels/CompactPolytopeModels.lean.
-- Existing source credits, including x0610 source-model provenance, are retained below.
-- Adapted from LOT tree oai_304_hilbert_smith, obligation o165, session x0610,
-- commit 7f573f3, file Submission/Obl/hs304_concrete_sphere_lattice/CompactPolytopeModels.lean.
-- Original attribution comments, where present, are retained below.
import Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels.PolytopeModels
import Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels.AffineSpanParameters

set_option autoImplicit false

namespace Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels

open Set

noncomputable section

/-- Every nonempty compact finite-halfspace intersection, including one
with empty ambient interior, has a finite simplex model and an ambient
parametrization preserving all literal polynomial graph predicates. -/
theorem finite_halfspace_model {ι : Type} [Fintype ι] {n : ℕ}
    (T : Set (Fin n → ℝ)) (a : ι → (Fin n → ℝ) →ₗ[ℝ] ℝ) (c : ι → ℝ)
    (hT : T = {x | ∀ i, a i x ≤ c i}) (hTk : IsCompact T) (hTne : T.Nonempty) :
    ∃ (m : ℕ) (K : Geometry.SimplicialComplex ℝ (Fin m → ℝ)), K.faces.Finite ∧
      ∃ (h : ↥K.space ≃ₜ T) (u : (Fin m → ℝ) → (Fin n → ℝ)),
        (∀ x, (h x).val = u x.val) ∧ PreservesPolynomialGraphs u := by
  have hTc : Convex ℝ T := by
    rw [hT, show {x | ∀ i, a i x ≤ c i} = ⋂ i, {x | a i x ≤ c i} by ext; simp]
    exact convex_iInter fun i => (convex_Iic (c i)).linear_preimage (a i)
  obtain ⟨m, A, hA, hAeq, htInterior, htCompact⟩ :=
    compact_convex_affine_parameters T hTc hTk hTne
  let F : ι → (Fin m → ℝ) →ᵃ[ℝ] ℝ := fun i => (a i).toAffineMap.comp A
  have ht : A ⁻¹' T = {x | ∀ i, (F i).linear x ≤ c i - F i 0} := by
    rw [hT]
    ext x
    change (∀ i, F i x ≤ c i) ↔ ∀ i, (F i).linear x ≤ c i - F i 0
    apply forall_congr'
    intro i
    rw [show F i x = (F i).linear x + F i 0 from congrFun (F i).decomp x]
    exact le_sub_iff_add_le.symm
  obtain ⟨K, hK, h, u, hu, hpoly⟩ := finite_halfspace_model_of_interior
    (A ⁻¹' T) (fun i => (F i).linear) (fun i => c i - F i 0) ht htInterior htCompact
  refine ⟨m, K, hK, h.trans hA, A ∘ u, ?_, ?_⟩
  · intro x
    change (hA (h x)).val = A (u x.val)
    rw [hAeq, hu]
  · exact preservesPolynomialGraphs_comp hpoly (preservesPolynomialGraphs_affine A)

end

end Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels
