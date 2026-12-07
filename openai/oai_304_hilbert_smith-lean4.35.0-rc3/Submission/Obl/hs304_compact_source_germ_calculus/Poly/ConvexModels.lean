-- Adapted from LOT tree oai_304_hilbert_smith, obligation o165 (hs304_concrete_sphere_lattice),
-- session x0610, commit 231100d, file Submission/Obl/hs304_concrete_sphere_lattice/ConvexModels.lean;
-- only the namespace was moved to Submission.Obl.hs304_compact_source_germ_calculus.Poly.
import Submission.Lib.HS304TestTopology.BallPolyhedron
import Mathlib.Analysis.Convex.Intrinsic

set_option autoImplicit false

namespace Submission.Obl.hs304_compact_source_germ_calculus.Poly

open Set

/-- Every nonempty compact convex set has a finite simplex model, including
sets with empty ambient interior. Work in its affine span before normalizing. -/
theorem finite_model_of_compact_convex (E : Type) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (s : Set E)
    (hc : Convex ℝ s) (hk : IsCompact s) (hne : s.Nonempty) :
    ∃ (N : ℕ) (K : Geometry.SimplicialComplex ℝ (Fin N → ℝ)),
      K.faces.Finite ∧ Nonempty (↥K.space ≃ₜ s) := by
  classical
  obtain ⟨p, hp⟩ := hne
  let P := affineSpan ℝ s
  let p' : P := ⟨p, subset_affineSpan ℝ s hp⟩
  let : Nonempty P := ⟨p'⟩
  let φ := AffineIsometryEquiv.constVSub ℝ p'
  let a : P.direction →ᵃ[ℝ] E := P.subtype.comp φ.symm.toAffineEquiv.toAffineMap
  let t : Set P.direction := a ⁻¹' s
  have htconv : Convex ℝ t := hc.affine_preimage a
  have himage : φ.toHomeomorph '' ((Subtype.val : P → E) ⁻¹' s) = t := by
    ext v
    constructor
    · rintro ⟨x, hx, rfl⟩
      change x.val ∈ s at hx
      change (φ.symm (φ x)).val ∈ s
      simpa only [φ.symm_apply_apply] using hx
    · intro hv
      exact ⟨φ.symm v, hv, φ.apply_symm_apply v⟩
  have htint : (interior t).Nonempty := by
    rw [← himage, ← φ.toHomeomorph.image_interior, Set.image_nonempty]
    have hi := Set.Nonempty.intrinsicInterior hc ⟨p, hp⟩
    simpa only [intrinsicInterior, Set.image_nonempty] using hi
  let e : s ≃ₜ t :=
    { toFun := fun x =>
        ⟨φ ⟨x.val, subset_affineSpan ℝ s x.property⟩, by
          change (φ.symm (φ ⟨x.val, subset_affineSpan ℝ s x.property⟩)).val ∈ s
          simpa only [φ.symm_apply_apply] using x.property⟩
      invFun := fun v => ⟨(φ.symm v.val).val, v.property⟩
      left_inv := by
        intro x
        apply Subtype.ext
        change (φ.symm (φ ⟨x.val, subset_affineSpan ℝ s x.property⟩)).val = x.val
        simp only [φ.symm_apply_apply]
      right_inv := by
        intro v
        apply Subtype.ext
        change φ (φ.symm v.val) = v.val
        exact φ.apply_symm_apply v.val
      continuous_toFun := by
        apply Continuous.subtype_mk
        exact φ.continuous.comp (continuous_subtype_val.subtype_mk _)
      continuous_invFun := by
        apply Continuous.subtype_mk
        exact continuous_subtype_val.comp (φ.symm.continuous.comp continuous_subtype_val) }
  let : CompactSpace s := isCompact_iff_compactSpace.mp hk
  let : CompactSpace t := e.compactSpace
  have htcompact : IsCompact t := isCompact_iff_compactSpace.mpr inferInstance
  obtain ⟨h⟩ := Submission.Lib.HS304TestTopology.compact_convexBody_homeomorph_closedBall
    t htconv htint htcompact 1 (by norm_num)
  obtain ⟨N, K, hK, ⟨k⟩⟩ :=
    Submission.Lib.HS304TestTopology.exists_finiteSimplex_model_closedBall
      P.direction 1 (by norm_num)
  exact ⟨N, K, hK, ⟨k.trans (h.symm.trans e.symm)⟩⟩

end Submission.Obl.hs304_compact_source_germ_calculus.Poly
