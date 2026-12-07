import Submission.Obl.DeploymentProjection.Sheets
import Submission.Obl.DeploymentProjection.Relations
set_option linter.unusedVariables false

/-!
# `Submission.DeploymentProjection`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.DeploymentProjection`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/DeploymentProjection/`
belong to this obligation.
-/

theorem Submission.DeploymentProjection : ∀ (Γ : Type) (_ : Group Γ) (_ : Countable Γ) (L H B : Subgroup Γ) (X : Type) (_ : MeasurableSpace X) (_ : StandardBorelSpace X) (μ : MeasureTheory.Measure X) (_ : MeasureTheory.IsProbabilityMeasure μ) (_ : MulAction Γ X), FixedPrice.IsPMPAction Γ μ → L ⊓ B = H → (∀ l : List Γ, 2 ≤ l.length → (∀ z ∈ l, z ∉ H ∧ (z ∈ L ∨ z ∈ B)) → List.IsChain (fun x y : Γ => (x ∈ L ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ L)) l → l.prod ∉ L ∧ l.prod ∉ B) → ∀ (Z : Type) (_ : MeasurableSpace Z) (_ : StandardBorelSpace Z) (ν : MeasureTheory.Measure Z) (_ : MeasureTheory.IsFiniteMeasure ν) (m : ℕ) (D : Fin m → Set Z) (V : Fin m → X → Z) (P : Z → X) (R RL RB RH : Setoid Z), (Measurable P ∧ (∀ r : Fin m, MeasurableSet (D r)) ∧ (⋃ r : Fin m, D r) = Set.univ ∧ Pairwise (fun r s : Fin m => Disjoint (D r) (D s)) ∧ (∀ r : Fin m, MeasurableSet (P '' D r) ∧ Measurable (V r) ∧ Set.InvOn (V r) P (D r) (P '' D r) ∧ MeasureTheory.MeasurePreserving P (ν.restrict (D r)) (μ.restrict (P '' D r))) ∧ Filter.Eventually (fun x : X => ∃ z : Z, P z = x) (MeasureTheory.ae μ) ∧ (∀ (z : Z) (g : Γ), g • P z = P z → g = 1) ∧ (∀ (z : Z) (g : Γ), ∃ w : Z, P w = g • P z)) → ((∀ z w : Z, R.r z w ↔ ∃ g : Γ, P z = g • P w) ∧ (∀ z w : Z, RL.r z w ↔ ∃ g ∈ L, P z = g • P w) ∧ (∀ z w : Z, RB.r z w ↔ ∃ g ∈ B, P z = g • P w) ∧ (∀ z w : Z, RH.r z w ↔ ∃ g ∈ H, P z = g • P w)) → ∀ (S QA QB : Setoid Z) (EA EB : FixedPrice.Graphing ν), S ≤ RH → QA ≤ RL → QB ≤ RB → QA = S ⊔ (Relation.EqvGen.setoid (FixedPrice.Graphing.Step EA)) → QB = S ⊔ (Relation.EqvGen.setoid (FixedPrice.Graphing.Step EB)) → QA ⊔ QB = R → ∃ F : FixedPrice.Graphing μ, (∀ (i : ℕ) (x : X), x ∈ (F i).dom → ∃ g ∈ L, g • x = (F i).toFun x) ∧ Filter.Eventually (fun x : X => ∀ g ∈ L, Relation.EqvGen (fun y z : X => (∃ h ∈ H, h • y = z) ∨ FixedPrice.Graphing.Step F y z) x (g • x)) (MeasureTheory.ae μ) ∧ FixedPrice.Graphing.cost F ≤ FixedPrice.Graphing.cost EA := by
  intro Γ _ _ L H B X _ _ μ _ _ hμ hinter hnormal Z _ _ ν _ m D V P R RL RB RH
    hSheets hRels S QA QB EA EB hS hQAL hQBB hQA hQB hjoin
  obtain ⟨hP, hD, hcover, hdisj, hSheet, hsurj, hfree, htrans⟩ := hSheets
  obtain ⟨hR, hRL, hRB, hRH⟩ := hRels
  have hEAle : Relation.EqvGen.setoid (FixedPrice.Graphing.Step EA) ≤ RL := by
    rw [hQA] at hQAL
    exact le_trans le_sup_right hQAL
  have hEBle : Relation.EqvGen.setoid (FixedPrice.Graphing.Step EB) ≤ RB := by
    rw [hQB] at hQBB
    exact le_trans le_sup_right hQBB
  obtain ⟨FA, hFA, hprojA, hcostA⟩ :=
    Submission.Obl.DeploymentProjection.project_graphing hμ L D V P hP hD hcover hdisj
      hSheet hfree EA (by
        intro i z hz
        apply (Submission.Lib.DeploymentCore.SubOrbit.iff_forward L P z _).mp
        exact (hRL z _).mp (hEAle (Relation.EqvGen.rel _ _ ⟨i, hz, rfl⟩)))
  obtain ⟨FB, hFB, hprojB, hcostB⟩ :=
    Submission.Obl.DeploymentProjection.project_graphing hμ B D V P hP hD hcover hdisj
      hSheet hfree EB (by
        intro i z hz
        apply (Submission.Lib.DeploymentCore.SubOrbit.iff_forward B P z _).mp
        exact (hRB z _).mp (hEBle (Relation.EqvGen.rel _ _ ⟨i, hz, rfl⟩)))
  let TA : Setoid Z := Setoid.comap P
    (Submission.Obl.DeploymentProjection.relativeSetoid H FA)
  let TB : Setoid Z := Setoid.comap P
    (Submission.Obl.DeploymentProjection.relativeSetoid H FB)
  have hSorbit : ∀ z w, S.r z w → Submission.Lib.DeploymentCore.SubOrbit H P z w :=
    fun z w hzw => (hRH z w).mp (hS hzw)
  have hA : QA ≤ TA := Submission.Obl.DeploymentProjection.relative_projection_le
    H P S QA EA FA hSorbit hQA hprojA
  have hB : QB ≤ TB := Submission.Obl.DeploymentProjection.relative_projection_le
    H P S QB EB FB hSorbit hQB hprojB
  have hRle : R ≤ TA ⊔ TB := by
    rw [← hjoin]
    exact sup_le (le_trans hA le_sup_left) (le_trans hB le_sup_right)
  have hTA : ∀ z w, Submission.Lib.DeploymentCore.SubOrbit H P z w → TA.r z w := by
    intro z w hzw
    exact Relation.EqvGen.rel _ _ (Or.inl
      ((Submission.Lib.DeploymentCore.SubOrbit.iff_forward H P z w).mp hzw))
  have hTB : ∀ z w, Submission.Lib.DeploymentCore.SubOrbit H P z w → TB.r z w := by
    intro z w hzw
    exact Relation.EqvGen.rel _ _ (Or.inl
      ((Submission.Lib.DeploymentCore.SubOrbit.iff_forward H P z w).mp hzw))
  have hcompat : ∀ z w, Submission.Lib.DeploymentCore.SubOrbit H P z w →
      (TA.r z w ↔ TB.r z w) := by
    intro z w hzw
    exact ⟨fun _ => hTB z w hzw, fun _ => hTA z w hzw⟩
  have hsubA : ∀ z w, TA.r z w → Submission.Lib.DeploymentCore.SubOrbit L P z w :=
    fun z w hzw => Submission.Obl.DeploymentProjection.relative_suborbit
      (hinter ▸ inf_le_left) hFA hzw
  have hsubB : ∀ z w, TB.r z w → Submission.Lib.DeploymentCore.SubOrbit B P z w :=
    fun z w hzw => Submission.Obl.DeploymentProjection.relative_suborbit
      (hinter ▸ inf_le_right) hFB hzw
  refine ⟨FA, hFA, ?_, le_of_eq hcostA⟩
  filter_upwards [hsurj] with x hx
  obtain ⟨z, rfl⟩ := hx
  intro g hg
  obtain ⟨w, hw⟩ := htrans z g
  have hzw : R.r z w := (hR z w).mpr ⟨g⁻¹, by rw [hw, inv_smul_smul]⟩
  have hpath : Relation.EqvGen (fun z w => TA.r z w ∨ TB.r z w) z w := by
    have he := hRle hzw
    rw [Setoid.sup_eq_eqvGen] at he
    exact he
  have hgen := (Submission.Lib.DeploymentCore.recover_factor_relations
    TA.iseqv TB.iseqv hfree hsubA hsubB hcompat hinter hnormal hpath).1
    ((Submission.Lib.DeploymentCore.SubOrbit.iff_forward L P z w).mpr ⟨g, hg, hw.symm⟩)
  change (Submission.Obl.DeploymentProjection.relativeSetoid H FA).r (P z) (g • P z)
  change (Submission.Obl.DeploymentProjection.relativeSetoid H FA).r (P z) (P w) at hgen
  rwa [hw] at hgen
