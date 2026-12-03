import Mathlib
import ChallengeDeps
import Submission.Lib.HS304HomotopyMaps
import Submission.Obl.hs304_relative_cube_compression_homotopy_groups.Connectivity
set_option linter.unusedVariables false

/-!
# `Submission.hs304_relative_cube_compression_homotopy_groups`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_relative_cube_compression_homotopy_groups`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_relative_cube_compression_homotopy_groups/`
belong to this obligation.
-/

theorem Submission.hs304_relative_cube_compression_homotopy_groups : ∀ (X Y : TopCat.{0}) (f : C(X, Y)) (r : ℕ), SimplyConnectedSpace X → Function.Injective f → (∀ (k : ℕ), k < r + 4 → ∀ g : C((Fin k → ↥unitInterval), Y), ∃ h : C((Fin k → ↥unitInterval), X), ContinuousMap.HomotopicRel g (f.comp h) (g ⁻¹' Set.range f)) → SimplyConnectedSpace Y ∧ (∀ (x : X) (i : ℕ), i ≤ r → Function.Bijective (Submission.Lib.HS304HomotopyMaps.inducedMapHom (i + 1) x f)) := by
  intro X Y f r hX hf hc
  let : SimplyConnectedSpace X := hX
  constructor
  · exact Submission.Obl.hs304_relative_cube_compression_homotopy_groups.simplyConnectedSpace_of_compression
      f hf (fun k hk => hc k (by omega))
  · intro x i hi
    change Function.Bijective (HomotopyGroup.inducedMap (i + 1 + 1) x f)
    exact ⟨Submission.Obl.hs304_relative_cube_compression_homotopy_groups.inducedMap_injective_of_compression
        _ x f hf (hc _ (by omega)),
      Submission.Obl.hs304_relative_cube_compression_homotopy_groups.inducedMap_surjective_of_compression
        _ x f hf (hc _ (by omega))⟩
