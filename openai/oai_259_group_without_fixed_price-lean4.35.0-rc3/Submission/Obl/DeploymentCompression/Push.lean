import Submission.Obl.DeploymentCompression.Assembly

set_option autoImplicit false

namespace Submission.Obl.DeploymentCompression

open MeasureTheory Set
open Submission.Lib.GraphingTools
open scoped ENNReal

variable {Z : Type*} [MeasurableSpace Z] [MeasurableEq Z] {ν : Measure Z}

/-- Transport a graphing by a Borel map whose graph is covered by p.m.p.
partial bijections, splitting the original domains at both endpoints. -/
theorem exists_push (A E : FixedPrice.Graphing ν) (f : Z → Z) (hf : Measurable f)
    (hcover : ∀ x, FixedPrice.Graphing.Step A x (f x)) :
    ∃ F : FixedPrice.Graphing ν, IsPush f E F ∧
      FixedPrice.Graphing.cost F = FixedPrice.Graphing.cost E := by
  classical
  let p : ℕ → Z → Prop := fun n x => x ∈ (A n).dom ∧ (A n).toFun x = f x
  have hp : ∀ x, ∃ n, p n x := hcover
  have hpm : ∀ n, MeasurableSet {x | p n x} := fun n =>
    (A n).measurableSet_dom.inter (measurableSet_eq_fun (Partial.measurable (A n)) hf)
  let k := fun x => Nat.find (hp x)
  have hkm : Measurable k := measurable_find hp hpm
  have hk : ∀ x, x ∈ (A (k x)).dom ∧ (A (k x)).toFun x = f x := fun x => Nat.find_spec (hp x)
  let P := fun i r s => (E i).dom ∩ {x | k x = r ∧ k ((E i).toFun x) = s}
  have hPm : ∀ i r s, MeasurableSet (P i r s) := fun i r s =>
    (E i).measurableSet_dom.inter ((hkm (measurableSet_singleton r)).inter
      ((hkm.comp (Partial.measurable (E i))) (measurableSet_singleton s)))
  have hPsrc : ∀ i r s, P i r s ⊆ (A r).dom := by
    intro i r s x hx
    have hr : k x = r := hx.2.1
    simpa only [hr] using (hk x).1
  have hPtgt : ∀ i r s x, x ∈ P i r s → (E i).toFun x ∈ (A s).dom := by
    intro i r s x hx
    have hs : k ((E i).toFun x) = s := hx.2.2
    simpa only [hs] using (hk ((E i).toFun x)).1
  let C := fun i r s => Partial.comp (A s)
    (Partial.comp (Partial.restrict (E i) (P i r s) (hPm i r s)) (Partial.symm (A r)))
  have hdom : ∀ i r s, (C i r s).dom = (A r).toFun '' P i r s := by
    intro i r s
    ext z
    constructor
    · intro hz
      change (z ∈ (A r).cod ∧ (A r).invFun z ∈ (E i).dom ∩ P i r s) ∧
        (E i).toFun ((A r).invFun z) ∈ (A s).dom at hz
      exact ⟨(A r).invFun z, hz.1.2.2, Partial.toFun_inv _ hz.1.1⟩
    · rintro ⟨x, hx, rfl⟩
      have hxr := hPsrc i r s hx
      change ((A r).toFun x ∈ (A r).cod ∧
        (A r).invFun ((A r).toFun x) ∈ (E i).dom ∩ P i r s) ∧
        (E i).toFun ((A r).invFun ((A r).toFun x)) ∈ (A s).dom
      rw [Partial.inv_toFun _ hxr]
      exact ⟨⟨(A r).mapsTo_toFun hxr, hx.1, hx⟩, hPtgt i r s x hx⟩
  have hcost : ∀ i r s, ν (C i r s).dom = ν (P i r s) := by
    intro i r s
    rw [hdom]
    exact Partial.measure_image (A r) (hPm i r s) (hPsrc i r s)
  let F := Families.ofCountable (fun t : ℕ × (ℕ × ℕ) => C t.1 t.2.1 t.2.2)
  refine ⟨F, ?_, ?_⟩
  · intro u v
    dsimp only [F]
    rw [Families.step_ofCountable]
    constructor
    · rintro ⟨⟨i, r, s⟩, hu, huv⟩
      rw [hdom] at hu
      obtain ⟨x, hx, rfl⟩ := hu
      have hr : k x = r := hx.2.1
      have hs : k ((E i).toFun x) = s := hx.2.2
      have hfr : (A r).toFun x = f x := by simpa only [hr] using (hk x).2
      have hfs : (A s).toFun ((E i).toFun x) = f ((E i).toFun x) := by
        simpa only [hs] using (hk ((E i).toFun x)).2
      refine ⟨i, x, hx.1, hfr.symm, ?_⟩
      change (A s).toFun ((E i).toFun ((A r).invFun ((A r).toFun x))) = v at huv
      rw [Partial.inv_toFun _ (hPsrc i r s hx), hfs] at huv
      exact huv
    · rintro ⟨i, x, hx, rfl, rfl⟩
      have hxP : x ∈ P i (k x) (k ((E i).toFun x)) := ⟨hx, rfl, rfl⟩
      refine ⟨(i, k x, k ((E i).toFun x)), ?_, ?_⟩
      · rw [hdom]
        exact ⟨x, hxP, (hk x).2⟩
      · change (A (k ((E i).toFun x))).toFun
          ((E i).toFun ((A (k x)).invFun (f x))) = f ((E i).toFun x)
        rw [← (hk x).2, Partial.inv_toFun _ (hk x).1, (hk ((E i).toFun x)).2]
  · dsimp only [F]
    rw [Families.cost_ofCountable, ENNReal.tsum_prod']
    unfold FixedPrice.Graphing.cost
    apply tsum_congr
    intro i
    have hdisj : Pairwise (fun r s : ℕ × ℕ => Disjoint (P i r.1 r.2) (P i s.1 s.2)) := by
      intro r s hrs
      apply Set.disjoint_left.mpr
      intro x hr hs
      apply hrs
      exact Prod.ext (hr.2.1.symm.trans hs.2.1) (hr.2.2.symm.trans hs.2.2)
    have hu : (⋃ q : ℕ × ℕ, P i q.1 q.2) = (E i).dom := by
      ext x
      simp only [P, mem_iUnion, mem_inter_iff, mem_setOf_eq]
      exact ⟨fun ⟨_, hx, _⟩ => hx, fun hx => ⟨(k x, k ((E i).toFun x)), hx, rfl, rfl⟩⟩
    calc
      (∑' q : ℕ × ℕ, ν (C i q.1 q.2).dom) = ∑' q : ℕ × ℕ, ν (P i q.1 q.2) :=
        tsum_congr fun q => hcost i q.1 q.2
      _ = ν (E i).dom := by
        rw [← hu]
        exact (measure_iUnion hdisj (fun q => hPm i q.1 q.2)).symm

end Submission.Obl.DeploymentCompression
