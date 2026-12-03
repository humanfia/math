-- Adapted from LOT tree oai_304_hilbert_smith, obligation o165 (hs304_concrete_sphere_lattice),
-- session x0610, commit 231100d, file Submission/Obl/hs304_concrete_sphere_lattice/ClosedSubsetSurjection.lean;
-- only the namespace was moved to Submission.Obl.hs304_compact_source_germ_calculus.Poly.
import Submission.Obl.hs304_compact_source_germ_calculus.Poly.ClosedSubsetSheaf
import Submission.Lib.HS304CoefficientSheaf.CompactCoefficientExtension
import Mathlib.Topology.Sheaves.LocallySurjective

set_option autoImplicit false

namespace Submission.Obl.hs304_compact_source_germ_calculus.Poly

open CategoryTheory TopologicalSpace Opposite
open Submission.Lib.HS304CoefficientSheaf

set_option backward.isDefEq.respectTransparency false

noncomputable section

variable (R : Type) [CommRing R] (X : TopCat.{0})

/-- Constant coefficients on a closed subspace extend locally in any larger
subspace. This asserts epimorphy in the actual sheaf category. -/
theorem subsetCoefficientRestriction_epi (A B : Set X) (h : B ⊆ A) (hB : IsClosed B) :
    Epi (subsetCoefficientRestriction R X A B h) := by
  classical
  apply (TopCat.Sheaf.isLocallySurjective_iff_epi _).mp
  apply (TopCat.Presheaf.isLocallySurjective_iff _).mpr
  intro U t x hxU
  change LocallyConstant {y : B | (y.1 : X) ∈ U} R at t
  let q : C(B, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let D : Set B := q ⁻¹' (U : Set X)
  have hD : IsOpen D := U.isOpen.preimage q.continuous
  have hDx : q ⁻¹' {x} ⊆ D := by
    intro y hy
    change (y.1 : X) ∈ U
    change (y.1 : X) = x at hy
    rw [hy]
    exact hxU
  let a : R := if hxB : x ∈ B then t ⟨⟨x, hxB⟩, hxU⟩ else 0
  have heq : ∀ y : q ⁻¹' {x}, t ⟨y.1, hDx y.2⟩ = (LocallyConstant.const D a) ⟨y.1, hDx y.2⟩ := by
    intro y
    have hy : (y.1.1 : X) = x := y.2
    have hxB : x ∈ B := hy ▸ y.1.2
    change t ⟨y.1, hDx y.2⟩ = a
    dsimp only [a]
    rw [dite_eq_left hxB]
    apply congrArg t
    exact Subtype.ext (Subtype.ext hy)
  obtain ⟨V, hV, hxV, hVD, hconst⟩ := locallyConstant_equal_near_fiber q
    hB.isClosedMap_subtype_val x D hD hDx t (LocallyConstant.const D a) heq
  let W : Opens X := ⟨V ∩ U, hV.inter U.isOpen⟩
  have hWU : W ≤ U := fun _ hz => hz.2
  refine ⟨W, hWU, ⟨LocallyConstant.const {y : A | (y.1 : X) ∈ W} a, ?_⟩, hxV, hxU⟩
  apply LocallyConstant.ext
  intro y
  exact (hconst ⟨y.1, y.2.1⟩).symm

end

end Submission.Obl.hs304_compact_source_germ_calculus.Poly
