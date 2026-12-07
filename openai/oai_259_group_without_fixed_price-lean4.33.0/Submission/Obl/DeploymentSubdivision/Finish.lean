import Submission.Obl.DeploymentSubdivision.Approximation
import Submission.Obl.DeploymentSubdivision.FreeFamily
import Submission.Obl.DeploymentSubdivision.Subdivision
import Submission.Obl.DeploymentSubdivision.Interfaces

namespace Submission.Obl.DeploymentSubdivision

open MeasureTheory
open scoped ENNReal

theorem assemble : ∀ (Γ : Type) (_ : Group Γ) (_ : Countable Γ) (L H B : Subgroup Γ) (X : Type) (_ : MeasurableSpace X) (_ : StandardBorelSpace X) (μ : MeasureTheory.Measure X) (_ : MeasureTheory.IsProbabilityMeasure μ) (_ : MulAction Γ X), (∀ (I : Type) (_ : Fintype I) (_ : Nonempty I) (_ : MeasurableSpace I)
    (_ : MeasurableSingletonClass I) (a : I → Γ),
    ∃ (m : ℕ) (D : Fin m → Set (I × ↥(freeLocus Γ : Set X)))
      (V : Fin m → X → (I × ↥(freeLocus Γ : Set X))),
      SheetBundle (Γ := Γ) μ (sheetMeasure (freeMeasure (Γ := Γ) μ)) m D V
        (originalProjection a)) → FixedPrice.IsPMPAction Γ μ → FixedPrice.IsEssentiallyFree Γ μ → Group.FG Γ → Subgroup.closure ((L : Set Γ) ∪ (B : Set Γ)) = ⊤ → ∀ (E : FixedPrice.Graphing μ) (e : ENNReal), FixedPrice.Graphing.Generates Γ E → FixedPrice.Graphing.cost E ≠ ⊤ → 0 < e → e ≠ ⊤ → ∃ (Z : Type) (_ : MeasurableSpace Z) (_ : StandardBorelSpace Z) (ν : MeasureTheory.Measure Z) (_ : MeasureTheory.IsFiniteMeasure ν) (m : ℕ) (D : Fin m → Set Z) (V : Fin m → X → Z) (P : Z → X) (R RL RB RH : Setoid Z) (ψ EA0 EB0 : FixedPrice.Graphing ν) (c : ENNReal), (Measurable P ∧ (∀ r : Fin m, MeasurableSet (D r)) ∧ (⋃ r : Fin m, D r) = Set.univ ∧ Pairwise (fun r s : Fin m => Disjoint (D r) (D s)) ∧ (∀ r : Fin m, MeasurableSet (P '' D r) ∧ Measurable (V r) ∧ Set.InvOn (V r) P (D r) (P '' D r) ∧ MeasureTheory.MeasurePreserving P (ν.restrict (D r)) (μ.restrict (P '' D r))) ∧ Filter.Eventually (fun x : X => ∃ z : Z, P z = x) (MeasureTheory.ae μ) ∧ (∀ (z : Z) (g : Γ), g • P z = P z → g = 1) ∧ (∀ (z : Z) (g : Γ), ∃ w : Z, P w = g • P z)) ∧ ((∀ z w : Z, R.r z w ↔ ∃ g : Γ, P z = g • P w) ∧ (∀ z w : Z, RL.r z w ↔ ∃ g ∈ L, P z = g • P w) ∧ (∀ z w : Z, RB.r z w ↔ ∃ g ∈ B, P z = g • P w) ∧ (∀ z w : Z, RH.r z w ↔ ∃ g ∈ H, P z = g • P w)) ∧ (MeasurableSet {p : Z × Z | (R).r p.1 p.2} ∧ MeasurableSet {p : Z × Z | (RL).r p.1 p.2} ∧ MeasurableSet {p : Z × Z | (RB).r p.1 p.2} ∧ MeasurableSet {p : Z × Z | (RH).r p.1 p.2}) ∧ (∀ z w : Z, R.r z w ↔ FixedPrice.Graphing.Step ψ z w) ∧ (∀ (i : ℕ) (z : Z), z ∈ (EA0 i).dom → (RL).r z ((EA0 i).toFun z)) ∧ (∀ (i : ℕ) (z : Z), z ∈ (EB0 i).dom → (RB).r z ((EB0 i).toFun z)) ∧ (Relation.EqvGen.setoid (FixedPrice.Graphing.Step EA0)) ⊔ (Relation.EqvGen.setoid (FixedPrice.Graphing.Step EB0)) = R ∧ FixedPrice.Graphing.cost EA0 ≠ ⊤ ∧ FixedPrice.Graphing.cost EB0 ≠ ⊤ ∧ c ≠ ⊤ ∧ c ≤ FixedPrice.Graphing.cost E + e ∧ FixedPrice.Graphing.cost EA0 + FixedPrice.Graphing.cost EB0 + 1 = c + ν Set.univ := by
  classical
  intro Γ _ _ L H B X _ _ μ _ _ hsheets hμ hf hfg hLB E e hE hEfin he hefin
  obtain ⟨A, hA, F, g, htrans, hgen, hcost⟩ :=
    finite_translation_approximation hμ hfg E hE e he
  letI := hA
  let Y := ↥(freeLocus Γ : Set X)
  letI : StandardBorelSpace Y := (measurableSet_freeLocus hμ).standardBorel
  letI : MulAction Γ Y := freeAction
  let η : Measure Y := freeMeasure (Γ := Γ) μ
  letI : IsProbabilityMeasure η := freeMeasure_probability hμ hf
  have hη : FixedPrice.IsPMPAction Γ η := freeMeasure_action hμ hf
  let FY := freeFamily hμ hf F g
  choose w hw hletters using fun i : A => exists_factor_word L B hLB (g i)⁻¹
  have hword : ∀ i, (w i).prod⁻¹ = g i := fun i => by rw [hw i, inv_inv]
  let I := Vertices w
  letI : MeasurableSpace I := ⊤
  letI : StandardBorelSpace I := inferInstance
  let Z := I × Y
  let ν : Measure Z := sheetMeasure η
  letI : IsFiniteMeasure ν := sheetMeasure_finite
  obtain ⟨EA, EB, hEA, hEB, hjoin, hbalance⟩ := subdivision w hη L B FY g hletters
    hword (fun i x _ => freeFamily_translation hμ hf F g i x)
    (freeFamily_generates hμ hf F g htrans hgen)
  obtain ⟨m, D, V, hSheets⟩ := hsheets I inferInstance inferInstance
    inferInstance inferInstance (potential w)
  let P : Z → X := originalProjection (potential w)
  let R : Setoid Z := pullback ⊤ (potential w)
  let RL : Setoid Z := pullback L (potential w)
  let RB : Setoid Z := pullback B (potential w)
  let RH : Setoid Z := pullback H (potential w)
  let c : ENNReal := ∑ i, η (FY i).dom
  have hc_bound : c ≤ FixedPrice.Graphing.cost E + e := by
    calc
      c = ∑ i, μ (F i).dom := by
        apply Finset.sum_congr rfl
        intro i _
        exact freeFamily_cost hμ hf F g i
      _ ≤ FixedPrice.Graphing.cost E + e := hcost
  have hc_fin : c ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr ⟨hEfin, hefin⟩) hc_bound
  have hb : FixedPrice.Graphing.cost EA + FixedPrice.Graphing.cost EB + 1 = c + ν Set.univ :=
    hbalance
  have htotal : FixedPrice.Graphing.cost EA + FixedPrice.Graphing.cost EB + 1 ≠ ⊤ := by
    rw [hb]
    exact ENNReal.add_ne_top.mpr ⟨hc_fin, measure_ne_top _ _⟩
  have hfin : FixedPrice.Graphing.cost EA ≠ ⊤ ∧ FixedPrice.Graphing.cost EB ≠ ⊤ :=
    ENNReal.add_ne_top.mp (ENNReal.add_ne_top.mp htotal).1
  refine ⟨Z, inferInstance, inferInstance, ν, inferInstance, m, D, V, P,
    R, RL, RB, RH, ambientEnumeration hη, EA, EB, c, hSheets, ?_, ?_,
    ambientEnumeration_step hη (potential w), hEA, hEB, hjoin,
    hfin.1, hfin.2, hc_fin, hc_bound, hb⟩
  · exact ⟨pullback_top_freeLocus (potential w), pullback_freeLocus L (potential w),
      pullback_freeLocus B (potential w), pullback_freeLocus H (potential w)⟩
  · exact ⟨measurableSet_pullback hη ⊤ (potential w),
      measurableSet_pullback hη L (potential w), measurableSet_pullback hη B (potential w),
      measurableSet_pullback hη H (potential w)⟩

end Submission.Obl.DeploymentSubdivision
