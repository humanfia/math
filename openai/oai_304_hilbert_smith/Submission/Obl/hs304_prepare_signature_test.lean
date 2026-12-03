import Mathlib
import ChallengeDeps
import Submission.Lib.HS304LocalInterfaces
import Submission.Obl.hs304_prepare_signature_test.Assembly
import Submission.Obl.hs304_prepare_signature_test.Stabilize
import Submission.Obl.hs304_prepare_signature_test.Collapse
set_option linter.unusedVariables false

/-!
# Preparing the compactified signature test

Stabilize the local action to an odd-dimensional connected Euclidean chart
and double its parameter to obtain homeomorphic square roots. Compactify the
chart, restrict to a sufficiently small p-adic subgroup, and average a ball
pinch. The invariant map descends to the actual orbit quotient. Its pullback
has unit integral degree by the pinch homotopy and the seed collapse theorem.
-/

open Submission.Obl.hs304_prepare_signature_test

theorem Submission.hs304_prepare_signature_test : Submission.Lib.HS304LocalInterfaces.Compactification → Submission.Lib.HS304LocalInterfaces.Averaging → Submission.Lib.HS304LocalInterfaces.CompactOrbitSpaces → ∀ (n p : ℕ) [Fact p.Prime] (O : Set (EuclideanSpace ℝ (Fin n))) (T : PadicInt p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)), 1 ≤ n → IsOpen O → IsConnected O → (∀ a, Set.MapsTo (T a) O O) → (∀ x ∈ O, T 0 x = x) → (∀ a b, ∀ x ∈ O, T (a + b) x = T a (T b x)) → ContinuousOn (fun q : PadicInt p × EuclideanSpace ℝ (Fin n) => T q.1 q.2) (Set.univ ×ˢ O) → (∀ a : PadicInt p, a ≠ 0 → ∃ x ∈ O, T a x ≠ x) → (fun (S : Type) [TopologicalSpace S] (e : OnePoint (EuclideanSpace ℝ (Fin (2 * n + 3))) ≃ₜ S) (deg : C(S, S) → ℤ) => ∃ (W : Set (EuclideanSpace ℝ (Fin (2 * n + 3)))) (_hW : IsOpen W), IsConnected W ∧ ∃ (A : AddAction (PadicInt p) W) (B : AddAction (PadicInt p) (OnePoint W)), @ContinuousVAdd (PadicInt p) W A.toVAdd inferInstance inferInstance ∧ @ContinuousVAdd (PadicInt p) (OnePoint W) B.toVAdd inferInstance inferInstance ∧ (fun (Y : Type) [TopologicalSpace Y] (q : C(OnePoint W, Y)) => (∀ b : PadicInt p, ∃ r : W ≃ₜ W, ∀ x : W, r (r x) = A.vadd b x) ∧ (∀ (b : PadicInt p) (x : W), B.vadd b (OnePoint.some x) = OnePoint.some (A.vadd b x)) ∧ (∀ b : PadicInt p, B.vadd b OnePoint.infty = OnePoint.infty) ∧ TopologicalSpace.MetrizableSpace (OnePoint W) ∧ TopologicalSpace.MetrizableSpace Y ∧ ∃ (c : C(S, OnePoint W)) (a : C(Y, S)), (∀ x : W, c (e (OnePoint.some (x : (EuclideanSpace ℝ (Fin (2 * n + 3)))))) = OnePoint.some x) ∧ (∀ x : (EuclideanSpace ℝ (Fin (2 * n + 3))), x ∉ W → c (e (OnePoint.some x)) = OnePoint.infty) ∧ c (e OnePoint.infty) = OnePoint.infty ∧ (∀ b : PadicInt p, b ≠ 0 → ∃ x : W, A.vadd b x ≠ x) ∧ (∃ (z : (EuclideanSpace ℝ (Fin (2 * n + 3)))) (r : ℝ), 0 < r ∧ Metric.closedBall z r ⊆ W ∧ ∃ f : C(OnePoint W, OnePoint (EuclideanSpace ℝ (Fin (2 * n + 3)))), (∀ w : W, f (OnePoint.some w) = Submission.Seed.HSPort.hs_newman.ballCollapse z r (w : (EuclideanSpace ℝ (Fin (2 * n + 3))))) ∧ f OnePoint.infty = OnePoint.infty ∧ (a.comp q).Homotopic ((e : C(OnePoint (EuclideanSpace ℝ (Fin (2 * n + 3))), S)).comp f)) ∧ IsUnit (deg ((a.comp q).comp c))) (@Quotient (OnePoint W) (@AddAction.orbitRel (PadicInt p) (OnePoint W) inferInstance B)) (@Submission.Lib.HS304LocalInterfaces.orbitMap (PadicInt p) (OnePoint W) inferInstance inferInstance B)) (Submission.Lib.HS304LocalInterfaces.Sphere (2 * n + 3)) (Submission.Seed.HSPort.hs_newman.onePointSphereHomeomorph (2 * n + 2)) (Submission.Seed.HSPort.hs_newman.sphereDegree (2 * n + 2)) := by
  intro hcomp havg horbit n p hp O T hn hO hconn hmaps hzero hadd hcont hfaith
  obtain ⟨W, hW, hconnW, A, hA, hfaithW, hsquareW⟩ :=
    exists_stabilized_chart n p O T hO hconn hmaps hzero hadd hcont hfaith
  letI : AddAction (PadicInt p) W := A
  letI : ContinuousVAdd (PadicInt p) W := hA
  obtain ⟨z, r, hr, hball⟩ := exists_closedBall_subset hW hconnW.nonempty
  let f := Submission.Obl.hs304_concentrate_signature_test.pinch₀ W z r hr hball
  have hf := Submission.Obl.hs304_concentrate_signature_test.pinch₀_coe W z r hr hball
  have hfinfty := Submission.Obl.hs304_concentrate_signature_test.pinch₀_infty W z r hr hball
  exact ⟨W, hW, hconnW,
    prepare_on_chart hcomp havg horbit n p W hW hsquareW hfaithW
      (sphereCollapse W hW) (sphereCollapse_some W hW) (sphereCollapse_of_notMem W hW)
      (sphereCollapse_infty W hW) z r hr hball f hf hfinfty
      (isUnit_sphereDegree_pinch_collapse W hW z r hr hball f hf hfinfty)⟩
