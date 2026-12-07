import Mathlib
import ChallengeDeps
import Submission.Obl.hs304_postnikov_mapping_fiber_homotopy.FiberConsequences
import Submission.Obl.hs304_torsion_abelian_aspherical_rational_acyclic
import Submission.Obl.hs304_simply_connected_delooping_rational_acyclic

/-!
# Rational acyclicity of torsion weak Eilenberg--Mac Lane spaces

The two homology inputs are the torsion abelian aspherical case and
rational acyclicity under delooping. The accepted compact-open loop
adjunction supplies the homotopy shift. Keeping the induction hypotheses
at one chosen point avoids any extra basepoint transport.
-/

namespace Submission.Obl.hs304_torsion_em_rational_acyclic

open Submission.Obl.hs304_postnikov_mapping_fiber_homotopy

/-- The genuine based loop space of a simply connected space is path connected. -/
theorem loop_pathConnected (B : TopCat.{0}) (b : B) [SimplyConnectedSpace B] :
    PathConnectedSpace (Path b b) := by
  let : Subsingleton (HomotopyGroup.Pi 1 B b) :=
    (HomotopyGroup.pi1EquivFundamentalGroup (X := B) (x := b)).injective.subsingleton
  let : Subsingleton (HomotopyGroup.Pi 0 (Path b b) (Path.refl b)) :=
    LoopAdjunction.subsingleton_loop_pi 0
  let : Nonempty (Path b b) := ⟨Path.refl b⟩
  apply pathConnectedSpace_iff_zerothHomotopy.mpr
  exact ⟨inferInstance, (HomotopyGroup.pi0EquivZerothHomotopy
    (X := Path b b) (x := Path.refl b)).symm.injective.subsingleton⟩

/-- A stronger chosen-basepoint version is stable under looping. -/
theorem acyclic_at_basepoint (r : ℕ) :
    ∀ (B : TopCat.{0}) (b : B), SimplyConnectedSpace B →
      (∀ i : ℕ, i ≠ r → Subsingleton (HomotopyGroup.Pi (i + 2) B b)) →
      (∀ a : HomotopyGroup.Pi (r + 2) B b, IsOfFinOrder a) →
      ∀ q : ℕ, Subsingleton
        (((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1}
          (ModuleCat.{0} ℚ) (q + 1)).obj (ModuleCat.of ℚ ℚ)).obj B) := by
  induction r with
  | zero =>
      intro B b hB hvan ht
      let := hB
      let := loop_pathConnected B b
      apply Submission.hs304_simply_connected_delooping_rational_acyclic B b hB
      apply Submission.hs304_torsion_abelian_aspherical_rational_acyclic
        (Path b b) (Path.refl b) inferInstance
      · intro i
        let : Subsingleton (HomotopyGroup.Pi ((i + 1) + 2) B b) :=
          hvan (i + 1) (by omega)
        exact (LoopAdjunction.piMulEquiv (i + 1)).injective.subsingleton
      · intro a c
        apply (LoopAdjunction.piMulEquiv 0 (y := b)).injective
        simp only [map_mul]
        exact mul_comm _ _
      · intro a
        let e := LoopAdjunction.piMulEquiv 0 (y := b)
        exact (e.injective.isOfFinOrder_iff (f := e.toMonoidHom)).mp (ht (e a))
  | succ r ih =>
      intro B b hB hvan ht
      let := hB
      let := loop_pathConnected B b
      let : Subsingleton (HomotopyGroup.Pi 2 B b) := hvan 0 (by omega)
      let : Subsingleton (HomotopyGroup.Pi 1 (Path b b) (Path.refl b)) :=
        LoopAdjunction.subsingleton_loop_pi 1
      have hL : SimplyConnectedSpace (Path b b) :=
        HomotopyFiber.simplyConnectedSpace_of_pi1_subsingleton
          (Path b b) (Path.refl b)
      apply Submission.hs304_simply_connected_delooping_rational_acyclic B b hB
      apply ih (TopCat.of (Path b b)) (Path.refl b) hL
      · intro i hi
        let : Subsingleton (HomotopyGroup.Pi ((i + 1) + 2) B b) :=
          hvan (i + 1) (by omega)
        exact (LoopAdjunction.piMulEquiv (i + 1)).injective.subsingleton
      · intro a
        let e := LoopAdjunction.piMulEquiv (r + 1) (y := b)
        exact (e.injective.isOfFinOrder_iff (f := e.toMonoidHom)).mp (ht (e a))

end Submission.Obl.hs304_torsion_em_rational_acyclic

theorem Submission.hs304_torsion_em_rational_acyclic : ∀ (B : TopCat.{0}) (r : ℕ), SimplyConnectedSpace B → (∀ (b : B) (i : ℕ), i ≠ r → Subsingleton (HomotopyGroup.Pi (i + 2) B b)) → (∀ (b : B) (a : HomotopyGroup.Pi (r + 2) B b), IsOfFinOrder a) → ∀ q : ℕ, Subsingleton (((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℚ) (q + 1)).obj (ModuleCat.of ℚ ℚ)).obj (B)) := by
  intro B r hB hvan ht
  let := hB
  let b : B := Classical.choice (inferInstance : Nonempty B)
  exact Submission.Obl.hs304_torsion_em_rational_acyclic.acyclic_at_basepoint r B b hB
    (hvan b) (ht b)
