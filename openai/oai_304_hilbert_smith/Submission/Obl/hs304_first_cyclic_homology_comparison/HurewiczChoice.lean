module

public import Mathlib
import all Submission.Obl.hs304_first_nonzero_hurewicz.Comparison
import all Submission.Obl.hs304_first_cyclic_homology_comparison.GeneratorCriterion

/-!
# Choosing a natural first homology generator

The Hurewicz isomorphisms come from accepted obligation o045. The degree-two
comparison identifies its special square construction with the same oriented
cube convention as in every higher degree.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Submission.Obl.hs304_first_cyclic_homology_comparison

open Mathoverflow1973
open Submission.Obl.hs304_first_nonzero_hurewicz

public abbrev IntegralHomology (X : Type) [TopologicalSpace X] (n : ℕ) :=
  (((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℤ) n).obj
    (ModuleCat.of ℤ ℤ)).obj (TopCat.of X))

/-- A first infinite cyclic homotopy group has a generator whose every cubical
realization maps some singular homology class to an integral generator. -/
public theorem exists_homology_generator {Y : Type} [TopologicalSpace Y]
    [SimplyConnectedSpace Y] (d : ℕ) (y : Y)
    (eπ : HomotopyGroup.Pi (d + 2) Y y ≃* Multiplicative ℤ)
    (hlow : ∀ m : ℕ, m + 2 < d + 2 → Subsingleton (HomotopyGroup.Pi (m + 2) Y y)) :
    ∃ (γ : HomotopyGroup.Pi (d + 2) Y y)
      (E : IntegralHomology Y (d + 2) ≃ₗ[ℤ] ℤ),
      ∀ {X : Type} [TopologicalSpace X] {x : X} (f : C(X, Y))
        (p : GenLoop (Fin (d + 2)) X x) (q : GenLoop (Fin (d + 2)) Y y),
        (⟦q⟧ : HomotopyGroup.Pi (d + 2) Y y) = γ → f.comp p.val = q.val →
        ∃ z : IntegralHomology X (d + 2),
          E (((((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1}
            (ModuleCat.{0} ℤ) (d + 2)).obj (ModuleCat.of ℤ ℤ)).map
              (TopCat.ofHom f))).hom z) = 1 := by
  have hpos (m : ℕ) (hm : 0 < m) (hmd : m < d + 2) :
      Subsingleton (HomotopyGroup.Pi m Y y) := by
    by_cases hm1 : m = 1
    · subst m
      exact (HomotopyGroup.pi1EquivFundamentalGroup (X := Y) (x := y)).injective.subsingleton
    · have hm2 : 2 ≤ m := by omega
      simpa only [Nat.sub_add_cancel hm2] using hlow (m - 2) (by omega)
  have he : ∃ eH : HomotopyGroup.Pi (d + 2) Y y ≃*
      Multiplicative (GeneratorCriterion.Homology Y (d + 2)),
      HurewiczEquivalence.RepresentsCubes eH.toMonoidHom := by
    cases d with
    | zero => exact ⟨SecondHurewicz.SimplyConnected.hurewiczPi2Equiv y,
        secondHurewicz_represents y⟩
    | succ n =>
        let D : Straightening y (n + 2) := Straightening.ofVanishing y (n + 2)
          (fun m hm hmn => hpos m hm (by omega))
        exact ⟨HurewiczEquivalence.equivalence D (OrientedHurewicz.hurewiczHom (n + 1) y)
          (OrientedHurewicz.hurewiczHom_represents n y),
          OrientedHurewicz.hurewiczHom_represents n y⟩
  obtain ⟨eH, hrep⟩ := he
  obtain ⟨γ, E, hE⟩ := GeneratorCriterion.exists_generator d eπ eH hrep
  refine ⟨γ, E, ?_⟩
  intro X _ x f p q hq hf
  exact ⟨GeneratorCriterion.cubeClass p, hE f p q hq hf⟩

end Submission.Obl.hs304_first_cyclic_homology_comparison
