import Mathlib
import Submission.Obl.hs304_acyclic_simply_connected_map_fiber_torsion.PiOneTorsion
import Submission.Obl.hs304_torsion_pi1_fiber_cover_comparison
import Submission.Obl.hs304_simply_connected_one_degree_torsion_hurewicz

/-!
# Rationally acyclic homotopy fibers have torsion homotopy groups

The proved degree-one helpers supply torsion of the fundamental group. The cover
comparison replaces the fiber by a simply connected rationally acyclic
space in higher degrees. Strong induction applies the one-degree Hurewicz
theorem modulo torsion to that space.
-/

theorem Submission.hs304_acyclic_simply_connected_map_fiber_torsion : ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y], SimplyConnectedSpace X → SimplyConnectedSpace Y → ∀ (f : ContinuousMap X Y) (x : X), (∀ q : ℕ, Subsingleton (((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℚ) (q + 1)).obj (ModuleCat.of ℚ ℚ)).obj (TopCat.of ({ p : X × ContinuousMap ↥unitInterval Y // p.2 0 = f p.1 ∧ p.2 1 = f x })))) → ∀ (m : ℕ) (z : { p : X × ContinuousMap ↥unitInterval Y // p.2 0 = f p.1 ∧ p.2 1 = f x }) (a : HomotopyGroup.Pi (m + 1) ({ p : X × ContinuousMap ↥unitInterval Y // p.2 0 = f p.1 ∧ p.2 1 = f x }) z), IsOfFinOrder a := by
  intro X Y _ _ hX hY f x hH
  let : SimplyConnectedSpace X := hX
  let : SimplyConnectedSpace Y := hY
  have hπ₁ :=
    Submission.Obl.hs304_acyclic_simply_connected_map_fiber_torsion.fiber_pi_one_finite_order
      X Y f x (hH 0)
  obtain ⟨W, hW, hWH, hWπ⟩ :=
    Submission.hs304_torsion_pi1_fiber_cover_comparison X Y hX hY f x hπ₁
  have hacyclic : ∀ q : ℕ,
      Subsingleton ((((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1}
        (ModuleCat.{0} ℚ) (q + 1)).obj (ModuleCat.of ℚ ℚ)).obj W)) := by
    intro q
    obtain ⟨e⟩ := hWH q
    constructor
    intro a b
    apply e.injective
    exact (hH q).elim _ _
  have ht : ∀ r : ℕ, ∀ (w : W) (a : HomotopyGroup.Pi (r + 2) W w),
      IsOfFinOrder a := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
        exact Submission.hs304_simply_connected_one_degree_torsion_hurewicz
          W hW r ih (hacyclic (r + 1))
  intro m z a
  cases m with
  | zero => exact hπ₁ z a
  | succ r =>
      obtain ⟨w, ⟨e⟩⟩ := hWπ r z
      obtain ⟨n, hn, hp⟩ := isOfFinOrder_iff_pow_eq_one.mp (ht r w (e.symm a))
      exact isOfFinOrder_iff_pow_eq_one.mpr
        ⟨n, hn, by simpa only [map_pow, e.apply_symm_apply, map_one] using congrArg e hp⟩
