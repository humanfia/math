import Submission.Obl.DeploymentSubdivision.Sheets
import Submission.Obl.DeploymentSubdivision.Words
import Mathlib.Data.Setoid.Basic

namespace Submission.Obl.DeploymentSubdivision

open MeasureTheory Set
open scoped ENNReal
open Submission.Lib.GraphingTools
open Submission.Lib.DeploymentCore (SubOrbit)

section Subdivision

variable {Γ A Y : Type} [Group Γ] [Countable Γ] [Fintype A]
  [MeasurableSpace Y] [MulAction Γ Y] {η : Measure Y} [IsProbabilityMeasure η]
  (w : A → List Γ) [MeasurableSpace (Vertices w)] [MeasurableSingletonClass (Vertices w)]

/-- Each full edge attaches one new sheet. The final restricted edge closes the old edge. -/
noncomputable def subdivisionFamily (hη : FixedPrice.IsPMPAction Γ η)
    (F : A → FixedPrice.PartialPMPBij η) : Nodes w ⊕ A →
      FixedPrice.PartialPMPBij (sheetMeasure (I := Vertices w) η) :=
  Sum.elim
    (fun v => liftPartial (parent w v) (some v) (Partial.translation hη 1))
    (fun i => liftPartial (some ⟨i, Fin.last (w i).length⟩) none (F i))

def leftEdge (L : Subgroup Γ) : Nodes w ⊕ A → Prop
  | .inl v => potential w (some v) * (potential w (parent w v))⁻¹ ∈ L
  | .inr _ => True

/-- Subdivision of a finite translation graphing, with unnormalized cost accounting. -/
theorem subdivision (hη : FixedPrice.IsPMPAction Γ η)
    (L B : Subgroup Γ) (F : A → FixedPrice.PartialPMPBij η) (g : A → Γ)
    (hw : ∀ i a, a ∈ w i → a ∈ L ∨ a ∈ B)
    (hword : ∀ i, (w i).prod⁻¹ = g i)
    (ht : ∀ i x, x ∈ (F i).dom → (F i).toFun x = g i • x)
    (hgen : ∀ (x : Y) (a : Γ), FixedPrice.Graphing.Rel (Families.ofCountable F) x (a • x)) :
    ∃ EA EB : FixedPrice.Graphing (sheetMeasure (I := Vertices w) η),
      (∀ i z, z ∈ (EA i).dom → (pullback L (potential w)).r z ((EA i).toFun z)) ∧
      (∀ i z, z ∈ (EB i).dom → (pullback B (potential w)).r z ((EB i).toFun z)) ∧
      Relation.EqvGen.setoid (FixedPrice.Graphing.Step EA) ⊔
        Relation.EqvGen.setoid (FixedPrice.Graphing.Step EB) = pullback ⊤ (potential w) ∧
      FixedPrice.Graphing.cost EA + FixedPrice.Graphing.cost EB + 1 =
        (∑ i, η (F i).dom) + sheetMeasure (I := Vertices w) η univ := by
  classical
  let Φ := subdivisionFamily w hη F
  let p := leftEdge w L
  let FA : Nodes w ⊕ A → FixedPrice.PartialPMPBij (sheetMeasure η) :=
    fun j => if p j then Φ j else Partial.empty _
  let FB : Nodes w ⊕ A → FixedPrice.PartialPMPBij (sheetMeasure η) :=
    fun j => if p j then Partial.empty _ else Φ j
  let EA := Families.ofCountable FA
  let EB := Families.ofCountable FB
  let Q := Relation.EqvGen.setoid (FixedPrice.Graphing.Step EA) ⊔
    Relation.EqvGen.setoid (FixedPrice.Graphing.Step EB)
  have hfull : ∀ (K : Subgroup Γ) (v : Nodes w),
      potential w (some v) * (potential w (parent w v))⁻¹ ∈ K →
      ∀ z ∈ (Φ (.inl v)).dom,
        (pullback K (potential w)).r z ((Φ (.inl v)).toFun z) := by
    intro K v hv z hz
    have hz₁ : z.1 = parent w v := hz.1
    apply (SubOrbit.iff_forward K (projection (potential w)) _ _).mpr
    refine ⟨potential w (some v) * (potential w (parent w v))⁻¹, hv, ?_⟩
    change (potential w (some v) * (potential w (parent w v))⁻¹) •
      (potential w z.1 • z.2) = potential w (some v) • ((1 : Γ) • z.2)
    rw [hz₁]
    simp only [mul_smul, inv_smul_smul, one_smul]
  have hlast : ∀ (K : Subgroup Γ) (i : A), ∀ z ∈ (Φ (.inr i)).dom,
      (pullback K (potential w)).r z ((Φ (.inr i)).toFun z) := by
    intro K i z hz
    have hz₁ : z.1 = some ⟨i, Fin.last (w i).length⟩ := hz.1
    refine ⟨1, K.one_mem, ?_⟩
    change potential w z.1 • z.2 = 1 •
      (potential w none • (F i).toFun z.2)
    rw [hz₁, potential_last, hword, ht i z.2 hz.2]
    simp only [potential_none, one_smul]
  have hφA : ∀ j, p j → ∀ z ∈ (Φ j).dom,
      (pullback L (potential w)).r z ((Φ j).toFun z) := by
    intro j hj
    cases j with
    | inl v => exact hfull L v hj
    | inr i => exact hlast L i
  have hφB : ∀ j, ¬p j → ∀ z ∈ (Φ j).dom,
      (pullback B (potential w)).r z ((Φ j).toFun z) := by
    intro j hj
    cases j with
    | inl v =>
      exact hfull B v ((potential_parent_step w L B hw v).resolve_left hj)
    | inr i => exact False.elim (hj trivial)
  have hEA : ∀ i z, z ∈ (EA i).dom →
      (pullback L (potential w)).r z ((EA i).toFun z) := by
    apply Families.forall_ofCountable (E := FA)
      (P := fun φ => ∀ z ∈ φ.dom, (pullback L (potential w)).r z (φ.toFun z))
    · intro j
      by_cases hj : p j
      · simpa only [FA, if_pos hj] using hφA j hj
      · simp only [FA, if_neg hj, Partial.empty_dom]
        exact fun z hz => False.elim hz
    · exact fun z hz => False.elim hz
  have hEB : ∀ i z, z ∈ (EB i).dom →
      (pullback B (potential w)).r z ((EB i).toFun z) := by
    apply Families.forall_ofCountable (E := FB)
      (P := fun φ => ∀ z ∈ φ.dom, (pullback B (potential w)).r z (φ.toFun z))
    · intro j
      by_cases hj : p j
      · simp only [FB, if_pos hj, Partial.empty_dom]
        exact fun z hz => False.elim hz
      · simpa only [FB, if_neg hj] using hφB j hj
    · exact fun z hz => False.elim hz
  have hedge : ∀ j z, z ∈ (Φ j).dom → Q.r z ((Φ j).toFun z) := by
    intro j z hz
    by_cases hj : p j
    · apply (show Relation.EqvGen.setoid (FixedPrice.Graphing.Step EA) ≤ Q from le_sup_left)
      apply Relation.EqvGen.rel
      apply (Families.step_ofCountable FA _ _).mpr
      exact ⟨j, by simpa only [FA, if_pos hj] using hz, by simp only [FA, if_pos hj]⟩
    · apply (show Relation.EqvGen.setoid (FixedPrice.Graphing.Step EB) ≤ Q from le_sup_right)
      apply Relation.EqvGen.rel
      apply (Families.step_ofCountable FB _ _).mpr
      exact ⟨j, by simpa only [FB, if_neg hj] using hz, by simp only [FB, if_neg hj]⟩
  have hattach : ∀ (v : Nodes w) (x : Y), Q.r (none, x) (some v, x) := by
    rintro ⟨i, ⟨j, hj⟩⟩ x
    have hh : ∀ (k : ℕ) (hk : k < (w i).length + 1),
        Q.r (none, x) (some ⟨i, ⟨k, hk⟩⟩, x) := by
      intro k
      induction k with
      | zero =>
        intro hk
        simpa only [Φ, subdivisionFamily, Sum.elim_inl, liftPartial_apply,
          Partial.translation_toFun, one_smul, parent, dif_pos rfl] using
          hedge (.inl ⟨i, ⟨0, hk⟩⟩) (none, x) ⟨by simp [parent], mem_univ x⟩
      | succ k ih =>
        intro hk
        have hk' : k < (w i).length + 1 := by omega
        have ht' := hedge (.inl ⟨i, ⟨k + 1, hk⟩⟩)
          (some ⟨i, ⟨k, hk'⟩⟩, x) ⟨by simp [parent], mem_univ x⟩
        have ht'' : Q.r (some ⟨i, ⟨k, hk'⟩⟩, x)
            (some ⟨i, ⟨k + 1, hk⟩⟩, x) := by
          simpa only [Φ, subdivisionFamily, Sum.elim_inl, liftPartial_apply,
            Partial.translation_toFun, one_smul] using ht'
        exact Q.trans (ih hk') ht''
    exact hh j hj
  have hall : ∀ (v : Vertices w) (x : Y), Q.r (none, x) (v, x) := by
    intro v x
    cases v with
    | none => exact Q.refl _
    | some v => exact hattach v x
  have hbase : ∀ x y, FixedPrice.Graphing.Rel (Families.ofCountable F) x y →
      Q.r (none, x) (none, y) := by
    intro x y h
    induction h with
    | rel x y h =>
      obtain ⟨i, hx, he⟩ := (Families.step_ofCountable F x y).mp h
      have hl := hedge (.inr i) (some ⟨i, Fin.last (w i).length⟩, x) ⟨rfl, hx⟩
      have hl' : Q.r (some ⟨i, Fin.last (w i).length⟩, x) (none, y) := by
        simpa only [Φ, subdivisionFamily, Sum.elim_inr, liftPartial_apply, he] using hl
      exact Q.trans (hattach _ x) hl'
    | refl x => exact Q.refl _
    | symm x y _ ih => exact Q.symm ih
    | trans x y z _ _ ih₁ ih₂ => exact Q.trans ih₁ ih₂
  have hjoin : Q = pullback ⊤ (potential w) := by
    apply le_antisymm
    · apply sup_le
      · apply Setoid.eqvGen_le
        rintro z t ⟨i, hz, rfl⟩
        exact SubOrbit.mono le_top (hEA i z hz)
      · apply Setoid.eqvGen_le
        rintro z t ⟨i, hz, rfl⟩
        exact SubOrbit.mono le_top (hEB i z hz)
    · rintro ⟨r, x⟩ ⟨s, y⟩ ⟨a, _, ha⟩
      have he : x = ((potential w r)⁻¹ * a * potential w s) • y := by
        change potential w r • x = a • (potential w s • y) at ha
        rw [mul_smul, mul_smul, ← ha, inv_smul_smul]
      have hb : Q.r (none, x) (none, y) := by
        have hh := Q.symm (hbase y _ (hgen y ((potential w r)⁻¹ * a * potential w s)))
        rwa [← he] at hh
      exact Q.trans (Q.symm (hall r x)) (Q.trans hb (hall s y))
  have hcost : FixedPrice.Graphing.cost EA + FixedPrice.Graphing.cost EB =
      (Fintype.card (Nodes w) : ENNReal) + ∑ i, η (F i).dom := by
    rw [Families.cost_ofCountable, Families.cost_ofCountable,
      tsum_fintype, tsum_fintype, ← Finset.sum_add_distrib]
    calc
      (∑ j, (sheetMeasure η (FA j).dom + sheetMeasure η (FB j).dom)) =
          ∑ j, sheetMeasure η (Φ j).dom := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : p j <;> simp only [FA, FB, hj, ↓reduceIte,
          Partial.empty_dom, measure_empty, add_zero, zero_add]
      _ = _ := by
        rw [Fintype.sum_sum_type]
        simp only [Φ, subdivisionFamily, Sum.elim_inl, Sum.elim_inr,
          liftPartial_cost, Partial.translation_dom, measure_univ, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, mul_one]
  refine ⟨EA, EB, hEA, hEB, hjoin, ?_⟩
  rw [hcost, sheetMeasure_univ]
  simp only [Fintype.card_option, Nat.cast_add, Nat.cast_one]
  ac_rfl

end Subdivision

end Submission.Obl.DeploymentSubdivision
