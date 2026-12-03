module

public import Mathlib
import all Submission.Obl.hs304_torsion_abelian_aspherical_rational_acyclic.ConeTransfer

/-!
# `Submission.hs304_torsion_abelian_aspherical_rational_acyclic`

A path-connected space whose higher homotopy groups vanish at a base point, and whose
fundamental group there is commutative and torsion, has zero rational singular homology in
every positive degree. The proof, by transfer through labelled cones, is in
`Submission.Obl.hs304_torsion_abelian_aspherical_rational_acyclic.ConeTransfer`.
-/

public theorem Submission.hs304_torsion_abelian_aspherical_rational_acyclic : ∀ (X : Type) [TopologicalSpace X] (x : X), PathConnectedSpace X → (∀ i : ℕ, Subsingleton (HomotopyGroup.Pi (i + 2) X x)) → (∀ a b : HomotopyGroup.Pi 1 X x, a * b = b * a) → (∀ a : HomotopyGroup.Pi 1 X x, IsOfFinOrder a) → ∀ q : ℕ, Subsingleton (((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℚ) (q + 1)).obj (ModuleCat.of ℚ ℚ)).obj (TopCat.of X)) := by
  intro X _ x hX hπ hcomm htor q
  exact Submission.Obl.hs304_torsion_abelian_aspherical_rational_acyclic.ConeTransfer.torsion_abelian_aspherical_rational_acyclic
    X x hX hπ hcomm htor q
