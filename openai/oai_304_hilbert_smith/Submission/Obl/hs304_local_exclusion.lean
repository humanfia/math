import Mathlib
import ChallengeDeps
import Submission.Lib.HS304LocalInterfaces
import Submission.Obl.hs304_compactification
import Submission.Obl.hs304_pinch_transport
import Submission.Obl.hs304_orbit_nullhomotopy
import Submission.Obl.hs304_signature_core
set_option linter.unusedVariables false

/-!
# `Submission.hs304_local_exclusion`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_local_exclusion`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_local_exclusion/`
belong to this obligation.
-/

theorem Submission.hs304_local_exclusion : ((∀ (K X : Type) [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [T2Space K] [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X] [AddAction K X] [ContinuousVAdd K X] (d : ℕ) (f : C(X, ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1))), (∀ (a : K) (x : X), dist (f (a +ᵥ x) : EuclideanSpace ℝ (Fin (d + 1))) (f x : EuclideanSpace ℝ (Fin (d + 1))) < 1 / 2) → ∃ g : C(X, ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)), (∀ (a : K) (x : X), g (a +ᵥ x) = g x) ∧ Nonempty (ContinuousMap.HomotopyRel f g {x : X | ∀ a : K, f (a +ᵥ x) = f x})) ∧ (∀ (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y] (F : Set Y), IsClosed F → ∀ (d : ℕ) (f : C(Y, ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1))) (H : C(↥unitInterval × ↥F, ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1))), (∀ y : ↥F, H (0, y) = f (y : Y)) → ∃ H' : C(↥unitInterval × Y, ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)), (∀ y : Y, H' (0, y) = f y) ∧ ∀ (t : ↥unitInterval) (y : ↥F), H' (t, (y : Y)) = H (t, y)) ∧ (∀ (p : ℕ) [Fact p.Prime] (W : Type) [TopologicalSpace W] [T2Space W] [AddAction (PadicInt p) W] [ContinuousVAdd (PadicInt p) W] [FaithfulVAdd (PadicInt p) W] (k : ℕ), ∃ (U : Set W) (β : W → ZMod (p ^ k)), IsOpen U ∧ U.Nonempty ∧ (∀ (a : PadicInt p), ∀ x ∈ U, a +ᵥ x ∈ U) ∧ IsLocallyConstant (U.restrict β) ∧ ∀ (a : PadicInt p), ∀ x ∈ U, β (a +ᵥ x) = β x + PadicInt.toZModPow k a) ∧ (∀ (K X : Type) [AddGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X] [AddAction K X] [ContinuousVAdd K X], CompactSpace (Quotient (AddAction.orbitRel K X)) ∧ TopologicalSpace.MetrizableSpace (Quotient (AddAction.orbitRel K X)))) → ∀ (n p : ℕ) [Fact p.Prime] (O : Set (EuclideanSpace ℝ (Fin n))) (T : PadicInt p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)), 1 ≤ n → IsOpen O → IsConnected O → (∀ a, Set.MapsTo (T a) O O) → (∀ x ∈ O, T 0 x = x) → (∀ a b, ∀ x ∈ O, T (a + b) x = T a (T b x)) → ContinuousOn (fun q : PadicInt p × EuclideanSpace ℝ (Fin n) => T q.1 q.2) (Set.univ ×ˢ O) → (∀ a : PadicInt p, a ≠ 0 → ∃ x ∈ O, T a x ≠ x) → False := by
  intro htoolkit
  exact Submission.hs304_signature_core Submission.hs304_compactification
    Submission.hs304_pinch_transport Submission.hs304_orbit_nullhomotopy htoolkit
