module

public import Mathlib
import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
import all LeanPool.HopfProblem.Hurewicz.SecondHurewicz
import all LeanPool.HopfProblem.Hurewicz.HigherHurewicz1
import all LeanPool.HopfProblem.Hurewicz.HigherHurewicz2
import all Submission.Obl.hs304_first_nonzero_hurewicz.Straightening
import all Submission.Obl.hs304_first_nonzero_hurewicz.Normalization
import all Submission.Obl.hs304_first_nonzero_hurewicz.CubicalChains

/-!
# The first nonzero Hurewicz isomorphism from cubical representatives

This module assembles the inverse map. Its remaining input is a homomorphism
represented by the oriented singular cycle of each based cube. The homology
quotient API is imported from `LeanPool.HopfProblem.Hurewicz.HigherHurewicz1`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Submission.Obl.hs304_first_nonzero_hurewicz

open Mathoverflow1973
open HigherHurewicz.SimplexGeometry
open scoped BigOperators

namespace CubicalChains

variable {X : Type} [TopologicalSpace X] {x : X} {n : ℕ}

theorem cubicalChain_sum (p : GenLoop (Fin n) X x) :
    cubicalChain p =
      ∑ e : Equiv.Perm (Fin n), HigherHurewicz.CubeTriangulation.cubeOrientation e •
        FirstHurewicz.simplexChain X n
          (p.val.comp (HigherHurewicz.CubeTriangulation.cubeSimplex e)) := by
  simp only [cubicalChain, fundamentalCubeChain, map_sum, map_zsmul,
    FirstHurewicz.inducedChain_simplex]

/-- The oriented singular cycle of a based cube of dimension at least two. -/
def cubeCycle (p : GenLoop (Fin (n + 2)) X x) :
    SingularMayerVietoris.ModuleHomology.Cycle (FirstHurewicz.singularComplex X) (n + 2) :=
  SingularMayerVietoris.ModuleHomology.mkCycle (FirstHurewicz.singularComplex X) (n + 2)
    (cubicalChain p) (cubicalChain_boundary (n + 1) p)

theorem cubeCycle_val (p : GenLoop (Fin (n + 2)) X x) :
    (cubeCycle p).val = cubicalChain p := rfl

theorem cubeCycle_basedSimplex (τ : BasedSimplex (n + 2) x) :
    cubeCycle (basedSimplexLoop τ) =
      HigherHurewicz.correctedSimplexCycle (n + 1) x τ.val (basedSimplex_face τ) := by
  apply Subtype.ext
  rw [cubeCycle_val, cubicalChain_sum]
  exact HigherHurewicz.SimplexGeometry.basedSimplex_simplexChain_sum τ

end CubicalChains

namespace HurewiczEquivalence

variable {X : Type} [TopologicalSpace X] {x : X} {n : ℕ}

abbrev Homology (X : Type) [TopologicalSpace X] (n : ℕ) :=
  SingularMayerVietoris.SingularHomology X n

/-- The cubical representative formula required of a Hurewicz homomorphism. -/
def RepresentsCubes
    (h : HomotopyGroup.Pi (n + 2) X x →* Multiplicative (Homology X (n + 2))) : Prop :=
  ∀ p : GenLoop (Fin (n + 2)) X x,
    h ⟦p⟧ = Multiplicative.ofAdd
      (SingularMayerVietoris.ModuleHomology.cycleClass (FirstHurewicz.singularComplex X) (n + 2)
        (CubicalChains.cubeCycle p))

/-- The same homomorphism in the additive, integer-linear convention. -/
def linearMap
    (h : HomotopyGroup.Pi (n + 2) X x →* Multiplicative (Homology X (n + 2))) :
    Additive (HomotopyGroup.Pi (n + 2) X x) →ₗ[ℤ] Homology X (n + 2) where
  toFun := h.toAdditiveLeft
  map_add' := h.toAdditiveLeft.map_add
  map_smul' k a := by simpa using map_intCast_smul h.toAdditiveLeft ℤ ℤ k a

theorem linearMap_representative
    (h : HomotopyGroup.Pi (n + 2) X x →* Multiplicative (Homology X (n + 2)))
    (hrep : RepresentsCubes h) (p : GenLoop (Fin (n + 2)) X x) :
    linearMap h (Additive.ofMul (⟦p⟧ : HomotopyGroup.Pi (n + 2) X x)) =
      SingularMayerVietoris.ModuleHomology.cycleClass (FirstHurewicz.singularComplex X) (n + 2)
        (CubicalChains.cubeCycle p) :=
  congrArg Multiplicative.toAdd (hrep p)

theorem linearMap_basedSimplex
    (h : HomotopyGroup.Pi (n + 2) X x →* Multiplicative (Homology X (n + 2)))
    (hrep : RepresentsCubes h) (τ : BasedSimplex (n + 2) x) :
    linearMap h (basedSimplexClass τ) =
      SingularMayerVietoris.ModuleHomology.cycleClass (FirstHurewicz.singularComplex X) (n + 2)
        (HigherHurewicz.correctedSimplexCycle (n + 1) x τ.val (basedSimplex_face τ)) := by
  change linearMap h (Additive.ofMul (⟦basedSimplexLoop τ⟧ : HomotopyGroup.Pi (n + 2) X x)) = _
  rw [linearMap_representative h hrep, CubicalChains.cubeCycle_basedSimplex]

/-- Descend the normalized simplex-class operator through singular homology. -/
def inverse (D : Straightening x (n + 1)) :
    Homology X (n + 2) →ₗ[ℤ] Additive (HomotopyGroup.Pi (n + 2) X x) :=
  HigherHurewicz.singularHomologyDesc (n + 2) D.simplexClassOperator
    D.simplexClassOperator_boundary

theorem inverse_cycleClass (D : Straightening x (n + 1))
    (c : SingularMayerVietoris.ModuleHomology.Cycle (FirstHurewicz.singularComplex X) (n + 2)) :
    inverse D
      (SingularMayerVietoris.ModuleHomology.cycleClass (FirstHurewicz.singularComplex X) (n + 2) c) =
      D.simplexClassOperator c.val :=
  HigherHurewicz.singularHomologyDesc_cycleClass (n + 2) _ _ c

theorem linearMap_comp_classOperator (D : Straightening x (n + 1))
    (h : HomotopyGroup.Pi (n + 2) X x →* Multiplicative (Homology X (n + 2)))
    (hrep : RepresentsCubes h) :
    (linearMap h).comp D.simplexClassOperator =
      (SingularMayerVietoris.ModuleHomology.cycleClass (FirstHurewicz.singularComplex X)
        (n + 2)).comp D.normalizedCycleOperator := by
  apply FirstHurewicz.chainMap_ext X (n + 2)
  intro σ
  simp only [LinearMap.comp_apply, Straightening.simplexClassOperator_simplex,
    Straightening.normalizedCycleOperator_simplex]
  exact linearMap_basedSimplex h hrep (D.normalizedSimplex σ)

theorem linearMap_classOperator_cycle (D : Straightening x (n + 1))
    (h : HomotopyGroup.Pi (n + 2) X x →* Multiplicative (Homology X (n + 2)))
    (hrep : RepresentsCubes h)
    (c : SingularMayerVietoris.ModuleHomology.Cycle (FirstHurewicz.singularComplex X) (n + 2)) :
    linearMap h (D.simplexClassOperator c.val) =
      SingularMayerVietoris.ModuleHomology.cycleClass (FirstHurewicz.singularComplex X) (n + 2) c :=
  (LinearMap.congr_fun (linearMap_comp_classOperator D h hrep) c.val).trans
    (D.normalizedCycleOperator_class c)

theorem linearMap_inverse (D : Straightening x (n + 1))
    (h : HomotopyGroup.Pi (n + 2) X x →* Multiplicative (Homology X (n + 2)))
    (hrep : RepresentsCubes h) (c : Homology X (n + 2)) :
    linearMap h (inverse D c) = c :=
  LinearMap.congr_fun
    (HigherHurewicz.comp_singularHomologyDesc_eq_id (n + 2) D.simplexClassOperator
      D.simplexClassOperator_boundary (linearMap h) (linearMap_classOperator_cycle D h hrep)) c

theorem inverse_linearMap (D : Straightening x (n + 1))
    (h : HomotopyGroup.Pi (n + 2) X x →* Multiplicative (Homology X (n + 2)))
    (hrep : RepresentsCubes h) (a : Additive (HomotopyGroup.Pi (n + 2) X x)) :
    inverse D (linearMap h a) = a := by
  change inverse D (linearMap h (Additive.ofMul (Additive.toMul a))) =
    Additive.ofMul (Additive.toMul a)
  refine Quotient.inductionOn (Additive.toMul a) fun p => ?_
  change inverse D (linearMap h (Additive.ofMul (⟦p⟧ : HomotopyGroup.Pi (n + 2) X x))) =
    Additive.ofMul (⟦p⟧ : HomotopyGroup.Pi (n + 2) X x)
  rw [linearMap_representative h hrep, inverse_cycleClass, CubicalChains.cubeCycle_val,
    CubicalChains.cubicalChain_sum]
  exact D.simplexClassOperator_cube_sum p

/-- Coherent normalization makes any cubically represented Hurewicz map an isomorphism. -/
def equivalence (D : Straightening x (n + 1))
    (h : HomotopyGroup.Pi (n + 2) X x →* Multiplicative (Homology X (n + 2)))
    (hrep : RepresentsCubes h) :
    HomotopyGroup.Pi (n + 2) X x ≃* Multiplicative (Homology X (n + 2)) where
  __ := h
  invFun c := Additive.toMul (inverse D (Multiplicative.toAdd c))
  left_inv a := congrArg Additive.toMul (inverse_linearMap D h hrep (Additive.ofMul a))
  right_inv c := congrArg Multiplicative.ofAdd (linearMap_inverse D h hrep (Multiplicative.toAdd c))

end HurewiczEquivalence

end Submission.Obl.hs304_first_nonzero_hurewicz
