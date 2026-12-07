import Mathlib
import Submission.Lib.PathFiber
import Submission.Obl.Sphere__orientationFiberConnectivity.Generator
import Submission.Obl.EilenbergMacLane__existsIntegralDegreeThree
import Submission.Obl.Sphere__thirdHomotopyCyclic
set_option linter.unusedVariables false

/-!
# `Submission.Sphere.orientationFiberConnectivity`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.Sphere__orientationFiberConnectivity`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/Sphere__orientationFiberConnectivity/`
belong to this obligation.
-/

theorem Submission.Sphere.orientationFiberConnectivity : ∀ b : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), Subsingleton (HomotopyGroup.Pi 1 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) b) → Subsingleton (HomotopyGroup.Pi 2 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) b) → ∃ (B : TopCat.{0}) (u : C((Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), B)), SimplyConnectedSpace B ∧ Nonempty ((HomotopyGroup.Pi 3 B (u b)) ≃* Multiplicative ℤ) ∧ (∀ i : ℕ, 2 ≤ i → i ≠ 3 → Subsingleton (HomotopyGroup.Pi i B (u b))) ∧ SimplyConnectedSpace (Submission.Lib.PathFiber.Space u (u b)) ∧ (∀ i : ℕ, 2 ≤ i → i < 4 → Subsingleton (HomotopyGroup.Pi i (Submission.Lib.PathFiber.Space u (u b)) (Submission.Lib.PathFiber.basepoint u b))) ∧ Nonempty ((HomotopyGroup.Pi 6 (Submission.Lib.PathFiber.Space u (u b)) (Submission.Lib.PathFiber.basepoint u b)) ≃ (HomotopyGroup.Pi 6 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) b)) := by
  intro b h₁ h₂
  have := Submission.Sphere.thirdHomotopyCyclic b h₁ h₂
  obtain ⟨B,y,hB,⟨e⟩,hπ⟩ :=
    Submission.EilenbergMacLane.existsIntegralDegreeThree
  obtain ⟨u,hu⟩ :=
    Submission.Obl.Sphere__orientationFiberConnectivity.orientation_of_cyclic_and_target b B y e hπ
  exact ⟨B,u,hB,hu⟩
