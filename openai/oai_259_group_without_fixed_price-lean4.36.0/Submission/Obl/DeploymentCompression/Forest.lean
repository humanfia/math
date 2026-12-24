import Submission.Obl.DeploymentCompression.Retraction
import Mathlib.Logic.Equiv.Nat

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Submission.Obl.DeploymentCompression

open MeasureTheory Set
open Submission.Lib.GraphingTools

variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}

/-- `true` denotes traversal of an original edge backwards. -/
def oriented (E : FixedPrice.Graphing ν) (k : Bool × ℕ) : FixedPrice.PartialPMPBij ν :=
  if k.1 then Partial.symm (E k.2) else E k.2

@[simp] theorem oriented_false (E : FixedPrice.Graphing ν) (i : ℕ) :
    oriented E (false, i) = E i := rfl

@[simp] theorem oriented_true (E : FixedPrice.Graphing ν) (i : ℕ) :
    oriented E (true, i) = Partial.symm (E i) := rfl

theorem oriented_adjacent (E : FixedPrice.Graphing ν) (k : Bool × ℕ) {x : Z}
    (hx : x ∈ (oriented E k).dom) :
    FixedPrice.Graphing.Step E x ((oriented E k).toFun x) ∨
      FixedPrice.Graphing.Step E ((oriented E k).toFun x) x := by
  obtain ⟨b, i⟩ := k
  cases b with
  | false => exact Or.inl ⟨i, hx, rfl⟩
  | true => exact Or.inr ⟨i, (E i).mapsTo_invFun hx, Partial.toFun_inv _ hx⟩

def eligible (E : FixedPrice.Graphing ν) (d : Z → ℕ) : Set Z :=
  {x | ∃ k : Bool × ℕ, x ∈ (oriented E k).dom ∧ d ((oriented E k).toFun x) < d x}

theorem measurableSet_eligible (E : FixedPrice.Graphing ν) {d : Z → ℕ}
    (hd : Measurable d) : MeasurableSet (eligible E d) := by
  have he : eligible E d = ⋃ k : Bool × ℕ,
      (oriented E k).dom ∩ {x | d ((oriented E k).toFun x) < d x} := by
    ext x
    simp only [eligible, mem_setOf_eq, mem_iUnion, mem_inter_iff]
  rw [he]
  exact MeasurableSet.iUnion fun k => (oriented E k).measurableSet_dom.inter
    (measurableSet_lt (hd.comp (Partial.measurable (oriented E k))) hd)

theorem exists_eligible_in_class (S : Setoid Z) (E : FixedPrice.Graphing ν)
    (Y : Set Z) (hY : IsInvariant S Y)
    (hcover : ∀ x, ∃ n, x ∈ levels S E Y n) {x : Z} (hx : x ∉ Y) :
    ∃ z ∈ eligible E (distance S E Y hcover), S.r x z := by
  obtain ⟨z, y, hxz, hzy, hlt⟩ := exists_descending_edge S E Y hY hcover hx
  refine ⟨z, ?_, hxz⟩
  rcases hzy with ⟨i, hi, rfl⟩ | ⟨i, hi, he⟩
  · exact ⟨(false, i), hi, hlt⟩
  · refine ⟨(true, i), ?_, ?_⟩
    · change z ∈ (E i).cod
      rw [← he]
      exact (E i).mapsTo_toFun hi
    · change distance S E Y hcover ((E i).invFun z) < _
      rw [← he, Partial.inv_toFun _ hi]
      simpa only [he] using hlt

/-- Choose an oriented descending edge measurably on a prescribed set of origins. -/
theorem choose_labels (E : FixedPrice.Graphing ν) {d : Z → ℕ} (hd : Measurable d)
    {V : Set Z} (hV : MeasurableSet V) (hVE : V ⊆ eligible E d) :
    ∃ k : Z → Bool × ℕ, Measurable k ∧ ∀ x ∈ V,
      x ∈ (oriented E (k x)).dom ∧ d ((oriented E (k x)).toFun x) < d x := by
  classical
  let e := Equiv.boolProdNatEquivNat
  let p : ℕ → Z → Prop := fun n x => x ∉ V ∨
    x ∈ (oriented E (e.symm n)).dom ∧ d ((oriented E (e.symm n)).toFun x) < d x
  have hp : ∀ x, ∃ n, p n x := by
    intro x
    by_cases hx : x ∈ V
    · obtain ⟨k, hk⟩ := hVE hx
      exact ⟨e k, Or.inr (by simpa only [Equiv.symm_apply_apply] using hk)⟩
    · exact ⟨0, Or.inl hx⟩
  have hpm : ∀ n, MeasurableSet {x | p n x} := fun n => hV.compl.union
    ((oriented E (e.symm n)).measurableSet_dom.inter
      (measurableSet_lt (hd.comp (Partial.measurable _)) hd))
  refine ⟨fun x => e.symm (Nat.find (hp x)),
    (measurable_of_countable e.symm).comp (measurable_find hp hpm), ?_⟩
  intro x hx
  exact (Nat.find_spec (hp x)).resolve_left (not_not.mpr hx)

/-- A measurable selection in a complete partial transversal, with arbitrary
values on the retained set where no selection is required. -/
theorem choose_origins (A : FixedPrice.Graphing ν) (S : Setoid Z)
    (hA : ∀ x y, FixedPrice.Graphing.Step A x y ↔ S.r x y)
    {Y V : Set Z} (hY : MeasurableSet Y) (hV : MeasurableSet V)
    (hcomplete : ∀ x ∉ Y, ∃ y ∈ V, S.r x y) :
    ∃ o : Z → Z, Measurable o ∧ ∀ x ∉ Y, o x ∈ V ∧ S.r x (o x) := by
  classical
  let p : ℕ → Z → Prop := fun n x => x ∈ Y ∨ x ∈ (A n).dom ∧ (A n).toFun x ∈ V
  have hp : ∀ x, ∃ n, p n x := by
    intro x
    by_cases hx : x ∈ Y
    · exact ⟨0, Or.inl hx⟩
    · obtain ⟨y, hy, hxy⟩ := hcomplete x hx
      obtain ⟨i, hi, rfl⟩ := (hA x y).mpr hxy
      exact ⟨i, Or.inr ⟨hi, hy⟩⟩
  have hpm : ∀ n, MeasurableSet {x | p n x} := fun n =>
    hY.union ((A n).measurableSet_dom.inter ((Partial.measurable (A n)) hV))
  let o := fun x => (A (Nat.find (hp x))).toFun x
  refine ⟨o, Measurable.find (fun n => Partial.measurable (A n)) hpm hp, ?_⟩
  intro x hx
  obtain ⟨hi, hv⟩ := (Nat.find_spec (hp x)).resolve_left hx
  exact ⟨hv, (hA _ _).mp ⟨_, hi, rfl⟩⟩

structure EdgeForest (S Q : Setoid Z) (E : FixedPrice.Graphing ν) (Y : Set Z) where
  descent : Descent S Q Y
  origins : Set Z
  measurable_origins : MeasurableSet origins
  origins_outside : origins ⊆ Yᶜ
  transversal : IsPartialTransversal S origins
  complete : ∀ x ∉ Y, ∃ y ∈ origins, S.r x y
  label : Z → Bool × ℕ
  measurable_label : Measurable label
  label_dom : ∀ x ∈ origins, x ∈ (oriented E (label x)).dom
  parent_edge : ∀ x ∈ origins, descent.parent x = (oriented E (label x)).toFun x

section Construction

variable [StandardBorelSpace Z]

theorem exists_edgeForest (A E : FixedPrice.Graphing ν) (S Q : Setoid Z)
    (hA : ∀ x y, FixedPrice.Graphing.Step A x y ↔ S.r x y)
    (hSQ : S ≤ Q) (hEQ : ∀ i x, x ∈ (E i).dom → Q.r x ((E i).toFun x))
    (hQ : Q = S ⊔ Relation.EqvGen.setoid (FixedPrice.Graphing.Step E))
    {Y : Set Z} (hYm : MeasurableSet Y) (hY : IsInvariant S Y)
    (hcomplete : ∀ x, ∃ y ∈ Y, Q.r x y)
    (hfinite : ∀ x ∉ Y, {y | S.r x y}.Finite) : Nonempty (EdgeForest S Q E Y) := by
  classical
  let hc := levels_cover S Q E hQ Y hY hcomplete
  let d := distance S E Y hc
  have hdm : Measurable d := measurable_distance A E S hA hYm hc
  let B := Yᶜ ∩ eligible E d
  have hBm : MeasurableSet B := hYm.compl.inter (measurableSet_eligible E hdm)
  let V := leastSet S B
  have hVm : MeasurableSet V := measurableSet_leastSet A S hA hBm
  have hVB : V ⊆ B := leastSet_subset S B
  have htr : IsPartialTransversal S V := leastSet_partialTransversal S B
  have hVcomplete : ∀ x ∉ Y, ∃ y ∈ V, S.r x y := by
    intro x hx
    apply exists_leastSet S B x
    · exact (hfinite x hx).subset (fun y hy => hy.1)
    · obtain ⟨z, hz, hxz⟩ := exists_eligible_in_class S E Y hY hc hx
      exact ⟨z, ⟨fun hzY => hx ((hY hxz).mpr hzY), hz⟩, hxz⟩
  obtain ⟨k, hkm, hk⟩ := choose_labels E hdm hVm (fun x hx => (hVB hx).2)
  obtain ⟨o, hom, ho⟩ := choose_origins A S hA hYm hVm hVcomplete
  have hoclass : ∀ x y, S.r x y → x ∉ Y → o x = o y := by
    intro x y hxy hx
    have hy : y ∉ Y := fun hy => hx ((hY hxy).mpr hy)
    exact htr (ho x hx).1 (ho y hy).1
      (S.trans (S.symm (ho x hx).2) (S.trans hxy (ho y hy).2))
  let p := fun x => if x ∈ Y then x else (oriented E (k (o x))).toFun (o x)
  have hpm : Measurable p := by
    have heval : Measurable (fun z : Z × (Bool × ℕ) => (oriented E z.2).toFun z.1) :=
      measurable_from_prod_countable_left (fun j => Partial.measurable (oriented E j))
    exact measurable_id.piecewise hYm (heval.comp (hom.prodMk (hkm.comp hom)))
  have hprank : ∀ x ∉ Y, d (p x) + 1 = d x := by
    intro x hx
    have hox := ho x hx
    have hlt := (hk (o x) hox.1).2
    have hle := distance_le_of_adjacent S E Y hc
      (oriented_adjacent E (k (o x)) (hk (o x) hox.1).1)
    have heq := distance_congr S E Y hY hc hox.2
    change d (if x ∈ Y then x else _) + 1 = d x
    rw [if_neg hx]
    change d (o x) ≤ d ((oriented E (k (o x))).toFun (o x)) + 1 at hle
    change d x = d (o x) at heq
    omega
  have hpQ : ∀ x, Q.r x (p x) := by
    intro x
    by_cases hx : x ∈ Y
    · simpa only [p, if_pos hx] using Q.refl x
    · have hox := ho x hx
      apply Q.trans (hSQ hox.2)
      change Q.r (o x) (if x ∈ Y then x else _)
      rw [if_neg hx]
      rcases oriented_adjacent E (k (o x)) (hk (o x) hox.1).1 with h | h
      · obtain ⟨i, hi, he⟩ := h
        exact (congrArg (fun z => Q.r (o x) z) he).mp (hEQ i _ hi)
      · obtain ⟨i, hi, he⟩ := h
        exact Q.symm ((congrArg (fun z => Q.r ((oriented E (k (o x))).toFun (o x)) z)
          he).mp (hEQ i _ hi))
  let D : Descent S Q Y := {
    rank := d
    parent := p
    measurable_rank := hdm
    measurable_parent := hpm
    rank_zero := distance_eq_zero S E Y hc
    parent_fixed := fun x hx => if_pos hx
    rank_parent := hprank
    parent_rel := hpQ
    invariant := hY
    parent_class := fun x y hxy hx => by
      have hy : y ∉ Y := fun hy => hx ((hY hxy).mpr hy)
      simp only [p, if_neg hx, if_neg hy, hoclass x y hxy hx] }
  refine ⟨{
    descent := D
    origins := V
    measurable_origins := hVm
    origins_outside := fun x hx => (hVB hx).1
    transversal := htr
    complete := hVcomplete
    label := k
    measurable_label := hkm
    label_dom := fun x hx => (hk x hx).1
    parent_edge := ?_ }⟩
  intro x hx
  have hxY : x ∉ Y := (hVB hx).1
  have hox : o x = x := htr (ho x hxY).1 hx (S.symm (ho x hxY).2)
  change (if x ∈ Y then x else _) = _
  rw [if_neg hxY, hox]

end Construction

end Submission.Obl.DeploymentCompression
