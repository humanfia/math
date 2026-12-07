module

public import Mathlib
import all Submission.Obl.hs304_first_cyclic_homology_comparison.SecondHurewiczComparison

/-!
# Realized homotopy generators give homology generators

This isolates the naturality and cyclic-group algebra from the choice of a
Hurewicz equivalence and the construction of the realizing sphere map.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Submission.Obl.hs304_first_cyclic_homology_comparison
namespace GeneratorCriterion

open Mathoverflow1973
open Submission.Obl.hs304_first_nonzero_hurewicz

abbrev Homology (X : Type) [TopologicalSpace X] (n : ℕ) :=
  SingularMayerVietoris.SingularHomology X n

def cubeClass {X : Type} [TopologicalSpace X] {x : X} {d : ℕ}
    (p : GenLoop (Fin (d + 2)) X x) : Homology X (d + 2) :=
  SingularMayerVietoris.ModuleHomology.cycleClass (FirstHurewicz.singularComplex X) (d + 2)
    (CubicalChains.cubeCycle p)

theorem cubeClass_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} {d : ℕ} (f : C(X, Y))
    (p : GenLoop (Fin (d + 2)) X x) (q : GenLoop (Fin (d + 2)) Y y)
    (hf : f.comp p.val = q.val) :
    SingularMayerVietoris.singularHomologyMap f (d + 2) (cubeClass p) = cubeClass q := by
  rw [cubeClass, SingularMayerVietoris.singularHomologyMap,
    SingularMayerVietoris.ModuleHomology.homologyMap_cycleClass]
  apply congrArg (SingularMayerVietoris.ModuleHomology.cycleClass _ _)
  apply Subtype.ext
  rw [SingularMayerVietoris.ModuleHomology.mapCycles_val, CubicalChains.cubeCycle_val]
  change ((FirstHurewicz.inducedChain f (d + 2)).comp
      (FirstHurewicz.inducedChain p.val (d + 2)))
        (CubicalChains.fundamentalCubeChain (d + 2)) =
    FirstHurewicz.inducedChain q.val (d + 2)
      (CubicalChains.fundamentalCubeChain (d + 2))
  rw [← FirstHurewicz.inducedChain_comp, hf]

/-- Cyclic homotopy and a cubically represented Hurewicz isomorphism give one
homotopy class whose every realization hits a homology generator. -/
theorem exists_generator {Y : Type} [TopologicalSpace Y] {y : Y} (d : ℕ)
    (eπ : HomotopyGroup.Pi (d + 2) Y y ≃* Multiplicative ℤ)
    (eH : HomotopyGroup.Pi (d + 2) Y y ≃* Multiplicative (Homology Y (d + 2)))
    (hrep : HurewiczEquivalence.RepresentsCubes eH.toMonoidHom) :
    ∃ (γ : HomotopyGroup.Pi (d + 2) Y y) (E : Homology Y (d + 2) ≃ₗ[ℤ] ℤ),
      ∀ {X : Type} [TopologicalSpace X] {x : X} (f : C(X, Y))
        (p : GenLoop (Fin (d + 2)) X x) (q : GenLoop (Fin (d + 2)) Y y),
        (⟦q⟧ : HomotopyGroup.Pi (d + 2) Y y) = γ → f.comp p.val = q.val →
        E (SingularMayerVietoris.singularHomologyMap f (d + 2) (cubeClass p)) = 1 := by
  let γ := eπ.symm (Multiplicative.ofAdd (1 : ℤ))
  let E : Homology Y (d + 2) ≃ₗ[ℤ] ℤ :=
    ((eH.symm.trans eπ).toAdditive : Homology Y (d + 2) ≃+ ℤ).toIntLinearEquiv
  refine ⟨γ, E, ?_⟩
  intro X _ x f p q hq hf
  rw [cubeClass_natural f p q hf]
  have hr : eH (⟦q⟧ : HomotopyGroup.Pi (d + 2) Y y) =
      Multiplicative.ofAdd (cubeClass q) := hrep q
  change Multiplicative.toAdd (eπ (eH.symm (Multiplicative.ofAdd (cubeClass q)))) = 1
  rw [← hr, eH.symm_apply_apply, hq]
  exact congrArg Multiplicative.toAdd (eπ.apply_symm_apply (Multiplicative.ofAdd (1 : ℤ)))

end GeneratorCriterion
end Submission.Obl.hs304_first_cyclic_homology_comparison
