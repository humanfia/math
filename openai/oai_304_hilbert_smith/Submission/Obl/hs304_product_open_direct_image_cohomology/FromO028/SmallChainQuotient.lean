-- Adapted from this LOT tree, obligation o028, session x0078,
-- commit 348055ded2c6bb7dd9cdf11a725c021de8f7047a.
-- Original file: Submission/Obl/hs304_fixed_lattice_characters/SmallChainQuotient.lean.
-- Original provenance comments are retained below.
module

public import Mathlib
public import Submission.Obl.hs304_as_sphere_homology_detection.ASEval
public import LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
import all Submission.Obl.hs304_as_sphere_homology_detection.Subdivision
import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris

/-!
The quotient by chains subordinate to an open neighbourhood cover is acyclic.

The arbitrary-cover eventual-subdivision theorem is IMPORTED from accepted
o035, `hs304_as_sphere_homology_detection/Subdivision.lean`. The subdivision
operators, their actual chain homotopy, and the support theorem are imported
from pinned `LeanPool.HopfProblem`, `HomologyTheory/SingularMayerVietoris.lean`.
No subdivision construction is reproduced here.
-/

public section

namespace Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028.SmallChainQuotient

open CategoryTheory Set Mathoverflow1973 SingularMayerVietoris
open Submission.Obl.hs304_as_sphere_homology_detection

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

variable {X : Type} [TopologicalSpace X]

private theorem supported_le_smallChains (U : X → Set X) (i : X) (n : ℕ) :
    supportedChainSubmodule (U i) n ≤ smallChains U n := by
  apply Submodule.span_le.mpr
  rintro _ ⟨σ, hσ, rfl⟩
  exact simplexChain_mem_smallChains U n σ i hσ

/-- The imported subdivision homotopy keeps every small chain small. -/
private theorem subdivisionHomotopy_mem_smallChains (U : X → Set X) (k n : ℕ)
    (c : FirstHurewicz.Chains X n) (hc : c ∈ smallChains U n) :
    subdivisionHomotopy X k n c ∈ smallChains U (n + 1) := by
  apply smallChains_le_comap U n _ (smallChains U (n + 1)) _ hc
  intro σ x hσ
  rw [subdivisionHomotopy_simplex]
  exact supported_le_smallChains U x (n + 1)
    (realizedChain_mem_supported (U x) n (n + 1) σ hσ _)

/-- Every cycle modulo small chains is a boundary modulo small chains.
The boundary of `c` may be nonzero; it is only required to be small. -/
theorem exists_boundary_mod_small (U : X → Set X) (hU : ∀ x, IsOpen (U x))
    (hxU : ∀ x, x ∈ U x) (n : ℕ) (c : FirstHurewicz.Chains X n)
    (hc : ((FirstHurewicz.singularComplex X).d n (n - 1)).hom c ∈ smallChains U (n - 1)) :
    ∃ b : FirstHurewicz.Chains X (n + 1),
      c - ((FirstHurewicz.singularComplex X).d (n + 1) n).hom b ∈ smallChains U n := by
  obtain ⟨k, hk⟩ := eventually_subdivision_mem_smallChains U hU hxU n c
  refine ⟨subdivisionHomotopy X k n c, ?_⟩
  cases n with
  | zero =>
    have he := subdivisionHomotopy_boundary_zero k c
    have he' : c - ((FirstHurewicz.singularComplex X).d 1 0).hom
        (subdivisionHomotopy X k 0 c) = subdivision X k 0 c := by
      rw [he]
      abel
    rw [he']
    exact hk k le_rfl
  | succ n =>
    have hc' : ((FirstHurewicz.singularComplex X).d (n + 1) n).hom c ∈ smallChains U n := hc
    have hsmall := (smallChains U (n + 1)).add_mem (hk k le_rfl)
      (subdivisionHomotopy_mem_smallChains U k n _ hc')
    have he := subdivisionHomotopy_boundary k n c
    have he' : c - ((FirstHurewicz.singularComplex X).d (n + 2) (n + 1)).hom
        (subdivisionHomotopy X k (n + 1) c) =
        subdivision X k (n + 1) c + subdivisionHomotopy X k n
          (((FirstHurewicz.singularComplex X).d (n + 1) n).hom c) := by
      apply sub_eq_iff_eq_add.mpr
      calc
        c = (c - subdivision X k (n + 1) c) + subdivision X k (n + 1) c := by abel
        _ = _ := congrArg (fun z => z + subdivision X k (n + 1) c) he.symm
        _ = _ := by abel
    rw [he']
    exact hsmall

end

end Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028.SmallChainQuotient
