module

public import Mathlib
public import Submission.Obl.hs304_first_nonzero_hurewicz.Connectivity
import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
import all LeanPool.HopfProblem.Hurewicz.SecondHurewicz
import all Submission.Obl.hs304_first_nonzero_hurewicz.Straightening
import all Submission.Obl.hs304_first_nonzero_hurewicz.Equivalence
import all Submission.Obl.hs304_first_nonzero_hurewicz.Forward
import all Submission.Obl.hs304_first_nonzero_hurewicz.Comparison

/-!
# First nonzero Hurewicz theorem

Coherent simplex normalization gives an inverse to the cubical Hurewicz
homomorphism. The degree-two case uses the pinned simply connected Hurewicz
isomorphism; higher degrees use the arbitrary-dimensional oriented construction.
-/

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_first_nonzero_hurewicz

open Mathoverflow1973

theorem hurewicz_exists (d : ℕ) (Y : Type) [TopologicalSpace Y]
    (hconn : PathConnectedSpace Y)
    (hπ : ∀ (y : Y) (m : ℕ), 0 < m → m < d + 2 →
      Subsingleton (HomotopyGroup.Pi m Y y)) (y : Y) :
    Nonempty (HomotopyGroup.Pi (d + 2) Y y ≃*
      Multiplicative (SingularMayerVietoris.SingularHomology Y (d + 2))) := by
  let : PathConnectedSpace Y := hconn
  let : SimplyConnectedSpace Y := simplyConnected_of_pi_one
    (fun z => hπ z 1 (by omega) (by omega))
  cases d with
  | zero => exact ⟨SecondHurewicz.SimplyConnected.hurewiczPi2Equiv y⟩
  | succ n =>
      let D : Straightening y (n + 2) := Straightening.ofVanishing y (n + 2)
        (fun m hm hmn => hπ y m hm (by omega))
      exact ⟨HurewiczEquivalence.equivalence D (OrientedHurewicz.hurewiczHom (n + 1) y)
        (OrientedHurewicz.hurewiczHom_represents n y)⟩

end Submission.Obl.hs304_first_nonzero_hurewicz

public theorem Submission.hs304_first_nonzero_hurewicz : ∀ (d : ℕ) (Y : Type) [TopologicalSpace Y], PathConnectedSpace Y → (∀ (y : Y) (m : ℕ), 0 < m → m < d + 2 → Subsingleton (HomotopyGroup.Pi m Y y)) → ∀ y : Y, Nonempty (HomotopyGroup.Pi (d + 2) Y y ≃* Multiplicative ((((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℤ) (d + 2)).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of Y)))) := by
  intro d Y _ hconn hπ y
  exact Submission.Obl.hs304_first_nonzero_hurewicz.hurewicz_exists d Y hconn hπ y
