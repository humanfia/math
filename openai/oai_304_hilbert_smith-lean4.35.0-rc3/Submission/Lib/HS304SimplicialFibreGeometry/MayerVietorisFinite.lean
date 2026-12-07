-- Adapted from: here:o028
module

public import Mathlib
public import LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
import all LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology1

/-!
# Finite generation under an open binary cover

The exact sequence is the one proved in the pinned `LeanPool.HopfProblem`
file `HomologyTheory/SingularMayerVietoris.lean`. Its private exactness API
is used through `import all`; no replacement homology theory is introduced.
-/

public section

namespace Submission.Lib.HS304SimplicialFibreGeometry.GoodCover

open Mathoverflow1973

set_option backward.isDefEq.respectTransparency false
private theorem finite_integer_prod {M N : Type}
    [AddCommGroup M] [AddCommGroup N] [Module ℤ M] [Module ℤ N]
    [Module.Finite ℤ M] [Module.Finite ℤ N] : Module.Finite ℤ (M × N) := by
  let e := (AddEquiv.refl (M × N)).toIntLinearEquiv
    (modM := Prod.instModule) (modM₂ := AddCommGroup.toIntModule _)
  have : @Module.Finite ℤ (M × N) _ _ Prod.instModule := Module.Finite.prod
  exact @Module.Finite.equiv ℤ (M × N) (M × N) _ _ Prod.instModule _
    (AddCommGroup.toIntModule _) inferInstance e

/-- Finite generation in a positive degree is local under an open binary cover,
provided the preceding homology of the intersection is finite. -/
theorem finite_of_open_cover_succ {X : Type} [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hcover : U ∪ V = Set.univ) (n : ℕ)
    [Module.Finite ℤ (SingularMayerVietoris.SingularHomology U (n + 1))]
    [Module.Finite ℤ (SingularMayerVietoris.SingularHomology V (n + 1))]
    [Module.Finite ℤ (SingularMayerVietoris.SingularHomology (U ∩ V : Set X) n)] :
    Module.Finite ℤ (SingularMayerVietoris.SingularHomology X (n + 1)) := by
  have := finite_integer_prod
    (M := SingularMayerVietoris.SingularHomology U (n + 1))
    (N := SingularMayerVietoris.SingularHomology V (n + 1))
  let f := SingularMayerVietoris.rightHomologyMap U V (n + 1)
  let g := SingularMayerVietoris.connectingHomomorphism U V hU hV hcover n
  letI : Module ℤ g.range := g.range.module
  apply Module.Finite.of_exact (f := f) (g := g.rangeRestrict)
  · intro x
    change (g.rangeRestrict x = 0) ↔ _
    rw [Subtype.ext_iff]
    exact (LinearMap.exact_iff.mpr
      (SingularMayerVietoris.exact_at_ambient U V hU hV hcover n).symm) x
  · exact g.surjective_rangeRestrict

/-- The degree-zero part only requires the two open sets. -/
theorem finite_of_open_cover_zero {X : Type} [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hcover : U ∪ V = Set.univ)
    [Module.Finite ℤ (SingularMayerVietoris.SingularHomology U 0)]
    [Module.Finite ℤ (SingularMayerVietoris.SingularHomology V 0)] :
    Module.Finite ℤ (SingularMayerVietoris.SingularHomology X 0) := by
  have := finite_integer_prod
    (M := SingularMayerVietoris.SingularHomology U 0)
    (N := SingularMayerVietoris.SingularHomology V 0)
  exact Module.Finite.of_surjective
    (SingularMayerVietoris.rightHomologyMap U V 0)
    (SingularMayerVietoris.rightHomologyMap_zero_surjective U V hU hV hcover)

/-- Transport native integral homology along an actual homeomorphism, using
`LeanPool.HopfProblem/TorusHomology/PeriodTorusHigherHomology1.lean`. -/
noncomputable def homologyHomeomorphEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (n : ℕ) :
    SingularMayerVietoris.SingularHomology X n ≃ₗ[ℤ]
      SingularMayerVietoris.SingularHomology Y n :=
  PeriodTorusHigherHomology.homeomorphHomologyEquiv e n

/-- Homotopy equivalences induce native integral homology equivalences,
using the same pinned source as the homeomorphism comparison. -/
noncomputable def homologyHomotopyEquiv {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (n : ℕ) :
    SingularMayerVietoris.SingularHomology X n ≃ₗ[ℤ]
      SingularMayerVietoris.SingularHomology Y n :=
  PeriodTorusHigherHomology.homotopyEquivHomologyEquiv e n

/-- The pinned contractible homology calculation, exposed for finite-cover
arguments. -/
theorem contractible_homology_subsingleton (X : Type) [TopologicalSpace X]
    [ContractibleSpace X] (n : ℕ) (hn : n ≠ 0) :
    Subsingleton (SingularMayerVietoris.SingularHomology X n) :=
  PeriodTorusHigherHomology.contractible_homology_subsingleton X n hn

/-- Finite generation follows directly from the pinned connected-degree-zero
isomorphism and the pinned positive-degree vanishing. -/
theorem finite_homology_contractible (X : Type) [TopologicalSpace X]
    [ContractibleSpace X] (n : ℕ) :
    Module.Finite ℤ (SingularMayerVietoris.SingularHomology X n) := by
  by_cases hn : n = 0
  · subst n
    exact Module.Finite.equiv (PeriodTorusHigherHomology.connectedHomologyZeroEquiv X).symm
  · have := contractible_homology_subsingleton X n hn
    infer_instance

/-- Vanishing of both patch groups and the preceding intersection group
forces vanishing on an open binary cover. -/
theorem subsingleton_of_open_cover_succ {X : Type} [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hcover : U ∪ V = Set.univ) (n : ℕ)
    [Subsingleton (SingularMayerVietoris.SingularHomology U (n + 1))]
    [Subsingleton (SingularMayerVietoris.SingularHomology V (n + 1))]
    [Subsingleton (SingularMayerVietoris.SingularHomology (U ∩ V : Set X) n)] :
    Subsingleton (SingularMayerVietoris.SingularHomology X (n + 1)) := by
  have hexact := LinearMap.exact_iff.mpr
    (SingularMayerVietoris.exact_at_ambient U V hU hV hcover n).symm
  have hzero (x : SingularMayerVietoris.SingularHomology X (n + 1)) : x = 0 := by
    obtain ⟨y, hy⟩ := (hexact x).mp (Subsingleton.elim _ 0)
    rw [← hy, Subsingleton.elim y 0, map_zero]
  exact ⟨fun x y => (hzero x).trans (hzero y).symm⟩

end Submission.Lib.HS304SimplicialFibreGeometry.GoodCover
