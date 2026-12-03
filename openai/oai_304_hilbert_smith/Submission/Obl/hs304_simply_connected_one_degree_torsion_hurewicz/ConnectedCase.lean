import Submission.Obl.hs304_first_nonzero_hurewicz
import Submission.Obl.hs304_first_cyclic_homology_comparison.CyclicAlgebra
import Submission.Obl.hs304_simply_connected_one_degree_torsion_hurewicz.Coefficients

set_option autoImplicit false

noncomputable section

namespace Submission.Obl.hs304_simply_connected_one_degree_torsion_hurewicz

/-- Ordinary Hurewicz and rational coefficient change give the torsion conclusion
when the lower positive homotopy groups actually vanish. -/
theorem torsion_of_lower_vanishing (n : ℕ) (Z : Type) [TopologicalSpace Z]
    (hconn : PathConnectedSpace Z)
    (hπ : ∀ (z : Z) (m : ℕ), 0 < m → m < n + 2 →
      Subsingleton (HomotopyGroup.Pi m Z z))
    (hQ : Subsingleton (RationalHomology Z (n + 2)))
    (z : Z) (a : HomotopyGroup.Pi (n + 2) Z z) : IsOfFinOrder a := by
  obtain ⟨e⟩ := Submission.hs304_first_nonzero_hurewicz n Z hconn hπ z
  have hI := (rationalHomology_subsingleton_iff Z (n + 2)).mp hQ
  have he : IsOfFinOrder (e a) :=
    (isOfFinOrder_ofAdd_iff (x := Multiplicative.toAdd (e a))).mpr
      (hI (Multiplicative.toAdd (e a)))
  exact (Function.Injective.isOfFinOrder_iff (f := e.toMonoidHom) e.injective).mp he

/-- The degree-two case has no lower higher-homotopy torsion input. -/
theorem degree_two_torsion (Z : Type) [TopologicalSpace Z] [SimplyConnectedSpace Z]
    (hQ : Subsingleton (RationalHomology Z 2))
    (z : Z) (a : HomotopyGroup.Pi 2 Z z) : IsOfFinOrder a := by
  apply torsion_of_lower_vanishing 0 Z inferInstance ?_ hQ z a
  intro w m hm hmn
  have hm1 : m = 1 := by omega
  subst m
  exact Submission.Obl.hs304_first_cyclic_homology_comparison.pi_one_subsingleton w

/-- A connected model with the right homology and homotopy comparisons transfers
ordinary Hurewicz back to the original space. Only this degree's rational homology
comparison is required. -/
theorem torsion_of_connected_model (n : ℕ) (Z W : Type)
    [TopologicalSpace Z] [TopologicalSpace W]
    (hconn : PathConnectedSpace W)
    (hπ : ∀ (w : W) (m : ℕ), 0 < m → m < n + 2 →
      Subsingleton (HomotopyGroup.Pi m W w))
    (hH : Nonempty (RationalHomology W (n + 2) ≃ₗ[ℚ]
      RationalHomology Z (n + 2)))
    (hP : ∀ z : Z, ∃ w : W,
      Nonempty (HomotopyGroup.Pi (n + 2) W w ≃* HomotopyGroup.Pi (n + 2) Z z))
    (hQ : Subsingleton (RationalHomology Z (n + 2)))
    (z : Z) (a : HomotopyGroup.Pi (n + 2) Z z) : IsOfFinOrder a := by
  let := hQ
  obtain ⟨eH⟩ := hH
  have hW : Subsingleton (RationalHomology W (n + 2)) :=
    eH.injective.subsingleton
  obtain ⟨w, ⟨eP⟩⟩ := hP z
  have ha := torsion_of_lower_vanishing n W hconn hπ hW w (eP.symm a)
  exact (Function.Injective.isOfFinOrder_iff (f := eP.symm.toMonoidHom)
    (x := a) eP.symm.injective).mp ha

end Submission.Obl.hs304_simply_connected_one_degree_torsion_hurewicz
