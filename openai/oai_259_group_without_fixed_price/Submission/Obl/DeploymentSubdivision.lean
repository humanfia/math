import Submission.Obl.DeploymentSubdivision.Finish
import Submission.Obl.DeploymentSubdivision.FreeSheets

open Submission.Obl.DeploymentSubdivision

theorem Submission.DeploymentSubdivision : ∀ (Γ : Type) (_ : Group Γ) (_ : Countable Γ) (L H B : Subgroup Γ) (X : Type) (_ : MeasurableSpace X) (_ : StandardBorelSpace X) (μ : MeasureTheory.Measure X) (_ : MeasureTheory.IsProbabilityMeasure μ) (_ : MulAction Γ X), FixedPrice.IsPMPAction Γ μ → FixedPrice.IsEssentiallyFree Γ μ → Group.FG Γ → Subgroup.closure ((L : Set Γ) ∪ (B : Set Γ)) = ⊤ → ∀ (E : FixedPrice.Graphing μ) (e : ENNReal), FixedPrice.Graphing.Generates Γ E → FixedPrice.Graphing.cost E ≠ ⊤ → 0 < e → e ≠ ⊤ → ∃ (Z : Type) (_ : MeasurableSpace Z) (_ : StandardBorelSpace Z) (ν : MeasureTheory.Measure Z) (_ : MeasureTheory.IsFiniteMeasure ν) (m : ℕ) (D : Fin m → Set Z) (V : Fin m → X → Z) (P : Z → X) (R RL RB RH : Setoid Z) (ψ EA0 EB0 : FixedPrice.Graphing ν) (c : ENNReal), (Measurable P ∧ (∀ r : Fin m, MeasurableSet (D r)) ∧ (⋃ r : Fin m, D r) = Set.univ ∧ Pairwise (fun r s : Fin m => Disjoint (D r) (D s)) ∧ (∀ r : Fin m, MeasurableSet (P '' D r) ∧ Measurable (V r) ∧ Set.InvOn (V r) P (D r) (P '' D r) ∧ MeasureTheory.MeasurePreserving P (ν.restrict (D r)) (μ.restrict (P '' D r))) ∧ Filter.Eventually (fun x : X => ∃ z : Z, P z = x) (MeasureTheory.ae μ) ∧ (∀ (z : Z) (g : Γ), g • P z = P z → g = 1) ∧ (∀ (z : Z) (g : Γ), ∃ w : Z, P w = g • P z)) ∧ ((∀ z w : Z, R.r z w ↔ ∃ g : Γ, P z = g • P w) ∧ (∀ z w : Z, RL.r z w ↔ ∃ g ∈ L, P z = g • P w) ∧ (∀ z w : Z, RB.r z w ↔ ∃ g ∈ B, P z = g • P w) ∧ (∀ z w : Z, RH.r z w ↔ ∃ g ∈ H, P z = g • P w)) ∧ (MeasurableSet {p : Z × Z | (R).r p.1 p.2} ∧ MeasurableSet {p : Z × Z | (RL).r p.1 p.2} ∧ MeasurableSet {p : Z × Z | (RB).r p.1 p.2} ∧ MeasurableSet {p : Z × Z | (RH).r p.1 p.2}) ∧ (∀ z w : Z, R.r z w ↔ FixedPrice.Graphing.Step ψ z w) ∧ (∀ (i : ℕ) (z : Z), z ∈ (EA0 i).dom → (RL).r z ((EA0 i).toFun z)) ∧ (∀ (i : ℕ) (z : Z), z ∈ (EB0 i).dom → (RB).r z ((EB0 i).toFun z)) ∧ (Relation.EqvGen.setoid (FixedPrice.Graphing.Step EA0)) ⊔ (Relation.EqvGen.setoid (FixedPrice.Graphing.Step EB0)) = R ∧ FixedPrice.Graphing.cost EA0 ≠ ⊤ ∧ FixedPrice.Graphing.cost EB0 ≠ ⊤ ∧ c ≠ ⊤ ∧ c ≤ FixedPrice.Graphing.cost E + e ∧ FixedPrice.Graphing.cost EA0 + FixedPrice.Graphing.cost EB0 + 1 = c + ν Set.univ := by
  classical
  intro Γ _ _ L H B X _ _ μ _ _ hμ hf hfg hLB E e hE hEfin he hefin
  apply assemble Γ inferInstance inferInstance L H B X inferInstance inferInstance μ
    inferInstance inferInstance ?_ hμ hf hfg hLB E e hE hEfin he hefin
  intro I _ _ _ _ a
  obtain ⟨m, D, V, ⟨hP, hD, hcover, hdisjoint, hpres⟩, hae, hfree, hsat⟩ :=
    free_sheets hμ hf a
  exact ⟨m, D, V, hP, hD, hcover, hdisjoint, hpres, hae, hfree, hsat⟩
