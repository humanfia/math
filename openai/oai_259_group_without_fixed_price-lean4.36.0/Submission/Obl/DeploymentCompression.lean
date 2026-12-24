import Mathlib
import ChallengeDeps
import Submission.Obl.DeploymentCompression.Push
set_option linter.unusedVariables false

/-!
# `Submission.DeploymentCompression`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.DeploymentCompression`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/DeploymentCompression/`
belong to this obligation.
-/

open MeasureTheory
open Submission.Obl.DeploymentCompression
open Submission.Lib.GraphingTools Submission.Lib.DeploymentCore

theorem Submission.DeploymentCompression : ∀ (Z : Type) (_ : MeasurableSpace Z) (_ : StandardBorelSpace Z) (ν : MeasureTheory.Measure Z) (_ : MeasureTheory.IsFiniteMeasure ν) (R : Setoid Z) (ψ : FixedPrice.Graphing ν), (∀ z w : Z, R.r z w ↔ FixedPrice.Graphing.Step ψ z w) → (∀ U : Setoid Z, U ≤ R → MeasurableSet {p : Z × Z | (U).r p.1 p.2} → Measurable (fun z : Z => (ENat.toENNReal (Set.encard {w : Z | (U).r z w}))⁻¹) ∧ ∀ e : ENNReal, 0 < e → ∃ M : Set Z, MeasurableSet M ∧ (∀ z : Z, ∃ w ∈ M, U.r z w) ∧ ν M ≤ (MeasureTheory.lintegral ν (fun z : Z => (ENat.toENNReal (Set.encard {w : Z | (U).r z w}))⁻¹)) + e) → ∀ (S T Q : Setoid Z) (E : FixedPrice.Graphing ν) (e : ENNReal), S ≤ T → T ≤ Q → Q ≤ R → MeasurableSet {p : Z × Z | (S).r p.1 p.2} → MeasurableSet {p : Z × Z | (T).r p.1 p.2} → MeasurableSet {p : Z × Z | (Q).r p.1 p.2} → (∀ (i : ℕ) (z : Z), z ∈ (E i).dom → (Q).r z ((E i).toFun z)) → Q = S ⊔ (Relation.EqvGen.setoid (FixedPrice.Graphing.Step E)) → FixedPrice.Graphing.cost E ≠ ⊤ → 0 < e → ∃ F : FixedPrice.Graphing ν, (∀ (i : ℕ) (z : Z), z ∈ (F i).dom → (Q).r z ((F i).toFun z)) ∧ Q = T ⊔ (Relation.EqvGen.setoid (FixedPrice.Graphing.Step F)) ∧ FixedPrice.Graphing.cost F + (MeasureTheory.lintegral ν (fun z : Z => (ENat.toENNReal (Set.encard {w : Z | (S).r z w}))⁻¹)) ≤ FixedPrice.Graphing.cost E + (MeasureTheory.lintegral ν (fun z : Z => (ENat.toENNReal (Set.encard {w : Z | (T).r z w}))⁻¹)) + e := by
  classical
  intro Z _ _ ν _ R ψ hψ hsmall S T Q E e hST hTQ hQR hSm hTm hQm hEQ hQ hfin he
  let A := GraphingOps.subrelation ψ S.r hSm
  have hA : ∀ x y, FixedPrice.Graphing.Step A x y ↔ S.r x y :=
    GraphingOps.step_subrelation ψ S.r hSm
      (fun x y h => (hψ x y).mp (hQR (hTQ (hST h))))
  obtain ⟨M, hMm, hMc, hMb⟩ := (hsmall T (le_trans hTQ hQR) hTm).2 e he
  obtain ⟨Y, hYm, hYi, hMY, hYf, hYmass⟩ := exists_retained A S hA hMm
  have hYQ : ∀ x, ∃ y ∈ Y, Q.r x y := by
    intro x
    obtain ⟨y, hy, hxy⟩ := hMc x
    exact ⟨y, hMY hy, hTQ hxy⟩
  have hYT : ∀ x, ∃ y ∈ Y, T.r x y := by
    intro x
    obtain ⟨y, hy, hxy⟩ := hMc x
    exact ⟨y, hMY hy, hxy⟩
  obtain ⟨G⟩ := exists_edgeForest A E S Q hA (le_trans hST hTQ) hEQ hQ hYm hYi hYQ hYf
  obtain ⟨F, hFp, hFc⟩ := exists_push ψ G.residual G.descent.root
    G.descent.measurable_root (fun x => (hψ _ _).mp (hQR (G.descent.root_rel x)))
  refine ⟨F, push_edges G hEQ hFp, recover_relation G hST hTQ hEQ hQ hYT hFp, ?_⟩
  change FixedPrice.Graphing.cost F + kappa ν S.r ≤
    FixedPrice.Graphing.cost E + kappa ν T.r + e
  rw [hFc, G.cost_mass_balance A hA hYm hYf]
  calc
    FixedPrice.Graphing.cost E + (∫⁻ x in Y, classMass S.r x ∂ν) ≤
        FixedPrice.Graphing.cost E + ν M := add_le_add le_rfl hYmass
    _ ≤ FixedPrice.Graphing.cost E + (kappa ν T.r + e) := by
      change ν M ≤ kappa ν T.r + e at hMb
      exact add_le_add le_rfl hMb
    _ = FixedPrice.Graphing.cost E + kappa ν T.r + e := by ac_rfl
