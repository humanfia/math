import Mathlib
import ChallengeDeps
import Submission.Lib.HS304HomotopyMaps
import Submission.Obl.hs304_sequential_colimit_homotopy_stabilization.SequentialPi

/-!
# Homotopy stabilization in a sequential colimit

Compact representatives and homotopies factor through a stage of the closed union.
Low-degree bijections persist in the union; high classes vanish after their next
transition. Compact path factorization also gives simple connectivity.
-/

theorem Submission.hs304_sequential_colimit_homotopy_stabilization :
    ∀ (D : CategoryTheory.Functor ℕ TopCat.{0}) (r : ℕ),
      (∀ k : ℕ, T1Space (D.obj k)) →
      (∀ k : ℕ, Topology.IsClosedEmbedding
        (D.map (CategoryTheory.homOfLE (Nat.le_succ k))).hom) →
      (∀ k : ℕ, SimplyConnectedSpace (D.obj k)) →
      (∀ (k : ℕ) (x : D.obj k) (i : ℕ), i ≤ r →
        Function.Bijective (Submission.Lib.HS304HomotopyMaps.inducedMapHom (i + 1) x
          (D.map (CategoryTheory.homOfLE (Nat.le_succ k))).hom)) →
      (∀ (k : ℕ) (x : D.obj k) (i : ℕ), r < i →
        ∀ a : HomotopyGroup.Pi (i + 2) (D.obj k) x,
          Submission.Lib.HS304HomotopyMaps.inducedMapHom (i + 1) x
            (D.map (CategoryTheory.homOfLE (Nat.le_succ k))).hom a = 1) →
      SimplyConnectedSpace (CategoryTheory.Limits.colimit D : TopCat.{0}) ∧
      (∀ (x : D.obj 0) (i : ℕ), i ≤ r →
        Function.Bijective (Submission.Lib.HS304HomotopyMaps.inducedMapHom (i + 1) x
          (CategoryTheory.Limits.colimit.ι D 0).hom)) ∧
      (∀ (w : (CategoryTheory.Limits.colimit D : TopCat.{0})) (i : ℕ), r < i →
        Subsingleton (HomotopyGroup.Pi (i + 2) (CategoryTheory.Limits.colimit D : TopCat.{0}) w)) := by
  exact Submission.Obl.hs304_sequential_colimit_homotopy_stabilization.sequential_homotopy_stabilization
