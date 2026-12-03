-- Adapted from this LOT tree, obligation o215, session x0775, commit 9ea454d.
-- Original source: Submission/Obl/hs304_canonical_orbit_spectral_forms/NativeBoolean.lean.
import Submission.Lib.HS304CharacterGeometry.Model

set_option autoImplicit false

namespace Submission.Obl.hs304_native_character_projectors_of_generator

open CategoryTheory TopologicalSpace
open Submission.Lib.HS304CharacterGeometry Submission.Lib.HS304SheafCharacters

variable {p : ℕ} [Fact p.Prime]

theorem complexRoot_surjective : Function.Surjective (Chart.complexRoot (p := p)) := by
  intro a
  obtain ⟨k, hk⟩ := a.property
  let z : Circle := ⟨a.val, by
    exact mem_sphere_zero_iff_norm.mpr (Complex.norm_eq_one_of_pow_eq_one hk
      (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))⟩
  have hz : z ^ (p ^ k) = 1 := by
    apply Subtype.ext
    exact hk
  exact ⟨⟨z, k, hz⟩, Subtype.ext rfl⟩

end Submission.Obl.hs304_native_character_projectors_of_generator
