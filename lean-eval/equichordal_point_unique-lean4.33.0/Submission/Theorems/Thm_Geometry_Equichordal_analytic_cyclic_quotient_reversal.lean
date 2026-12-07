import Submission.P2M.Sol_fea2a9ec03184a399baab632eaa709e7
import Mathlib.Geometry.Manifold.Complex
import Mathlib.Geometry.Manifold.Instances.Quotient

open Topology Set Filter Function
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.analytic_cyclic_quotient_reversal {X Q : Type*} [TopologicalSpace X] [TopologicalSpace Q]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X] [AddAction ℤ X]
    (q : X → Q) (hq : IsAddQuotientCoveringMap q ℤ)
    (hact : ∀ n : ℤ, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x : X => n +ᵥ x))
    (R : X ≃ₜ X) (hRi : Involutive R)
    (hRa : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω R)
    (hrev : ∀ x, R ((1 : ℤ) +ᵥ x) = (-1 : ℤ) +ᵥ R x) :
    (∀ (n : ℤ) x, R (n +ᵥ x) = (-n) +ᵥ R x) ∧
    letI : ChartedSpace ℂ Q :=
      hq.isCoveringMap.isLocalHomeomorph.chartedSpace hq.surjective
    ∃! r : Q ≃ₜ Q,
      Involutive r ∧ ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω r ∧
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω r.symm ∧
      ∀ x, r (q x) = q (R x) := by
  first
    | (revert X Q q hq hact R hRi hRa hrev; exact @_root_.P2M_Sol_fea2a9ec03184a399baab632eaa709e7.solution)
    | (revert X Q q hq hact R hRi hRa hrev; exact no_implicit_lambda% _root_.P2M_Sol_fea2a9ec03184a399baab632eaa709e7.solution)
    | (revert X Q q hq hact R hRi hRa hrev; exact _root_.P2M_Sol_fea2a9ec03184a399baab632eaa709e7.solution)
    | (apply _root_.P2M_Sol_fea2a9ec03184a399baab632eaa709e7.solution <;> assumption)
    | exact _root_.P2M_Sol_fea2a9ec03184a399baab632eaa709e7.solution
    | (intros; apply _root_.P2M_Sol_fea2a9ec03184a399baab632eaa709e7.solution <;> assumption)
