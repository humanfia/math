import Submission.Obl.hs304_bicomplex_acyclic_rows_total
import Submission.Obl.hs304_bicomplex_column_one_obstruction
import Submission.Obl.hs304_relative_dress_fiber_model
import Submission.Obl.hs304_homotopy_fiber_rational_acyclic.Homology
import Submission.Obl.hs304_homotopy_fiber_rational_acyclic.Lifting
import Submission.Obl.hs304_homotopy_fiber_rational_acyclic.Connectivity

/-!
The compact-open mapping-path lemmas are proved in the owned helper modules,
originally written by session x0243.  The three children separate the two
homological-algebra arguments from the relative Dress construction.
-/

namespace Submission.Obl.hs304_homotopy_fiber_rational_acyclic

open CategoryTheory

open scoped ContinuousMap

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B]

/-- Homotopy lifting for arbitrary small parameter spaces, stated without a
separation or local contractibility requirement on either space. -/
abbrev HasHomotopyLiftingProperty (p : C(E, B)) : Prop :=
  ∀ (Z : Type) [TopologicalSpace Z] (g : C(Z, E)) (H : C(unitInterval × Z, B)),
    (∀ z : Z, p (g z) = H (0, z)) →
    ∃ L : C(unitInterval × Z, E),
      (∀ z : Z, L (0, z) = g z) ∧
      ∀ (t : unitInterval) (z : Z), p (L (t, z)) = H (t, z)

/-- The relative Dress bicomplex gives one induction step; the two general
bicomplex theorems supply the homological algebra of that step. -/
theorem fibration_positive_rationalHomology_subsingleton
    (p : C(E, B)) (b : B) (hB : SimplyConnectedSpace B)
    (hF : PathConnectedSpace {e : E // p e = b})
    (hp : HasHomotopyLiftingProperty p)
    (hiso : ∀ q : ℕ, IsIso ((rationalHomology q).map (TopCat.ofHom p))) :
    ∀ n : ℕ, 0 < n →
      Subsingleton ((rationalHomology n).obj (TopCat.of {e : E // p e = b})) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    obtain ⟨K, hrows, hlower, ⟨e⟩⟩ :=
      Submission.hs304_relative_dress_fiber_model E B p b hB hF hp hiso n hn
        (fun k hk hkn => ih k hkn hk)
    have htotal := Submission.hs304_bicomplex_acyclic_rows_total K hrows (n + 1)
    haveI := Submission.hs304_bicomplex_column_one_obstruction K n hlower htotal
    exact e.toLinearEquiv.toEquiv.symm.subsingleton

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Package the explicit continuous endpoint lift in the interface of the
geometric child. -/
theorem mappingPathEndpoint_hasHomotopyLiftingProperty (f : C(X, Y)) :
    HasHomotopyLiftingProperty (mappingPathEndpoint f) := by
  intro Z _ g H h
  exact ⟨mappingPathEndpointLift f g H h,
    mappingPathEndpointLift_zero f g H h,
    fun t z => mappingPathEndpointLift_endpoint f g H h (t, z)⟩

end Submission.Obl.hs304_homotopy_fiber_rational_acyclic

namespace Submission

open CategoryTheory
open Obl.hs304_homotopy_fiber_rational_acyclic

theorem hs304_homotopy_fiber_rational_acyclic :
    ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y],
    SimplyConnectedSpace X → SimplyConnectedSpace Y →
    ∀ (f : ContinuousMap X Y) (x : X),
    (∀ q : ℕ, CategoryTheory.IsIso
      (((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℚ) q).obj
        (ModuleCat.of ℚ ℚ)).map (TopCat.ofHom f))) →
    ∀ q : ℕ, Subsingleton
      (((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℚ) (q + 1)).obj
        (ModuleCat.of ℚ ℚ)).obj
          (TopCat.of {p : X × ContinuousMap ↥unitInterval Y //
            p.2 0 = f p.1 ∧ p.2 1 = f x})) := by
  intro X Y _ _ hX hY f x hiso q
  letI := hX
  letI := hY
  haveI := homotopyFiber_pathConnectedSpace f x
  have hstrict : PathConnectedSpace
      {e : MappingPath f // mappingPathEndpoint f e = f x} :=
    (mappingPathFiberHomeomorph f (f x)).symm.pathConnectedSpace
  haveI := fibration_positive_rationalHomology_subsingleton
    (mappingPathEndpoint f) (f x) hY hstrict
    (mappingPathEndpoint_hasHomotopyLiftingProperty f)
    (fun k => by
      haveI := hiso k
      exact mappingPathEndpoint_homology_isIso f k)
    (q + 1) (Nat.succ_pos q)
  let e := (rationalHomology (q + 1)).mapIso
    (TopCat.isoOfHomeo
      (X := TopCat.of {e : MappingPath f // mappingPathEndpoint f e = f x})
      (Y := TopCat.of (HomotopyFiber f (f x)))
      (mappingPathFiberHomeomorph f (f x)))
  exact e.toLinearEquiv.toEquiv.symm.subsingleton

end Submission
