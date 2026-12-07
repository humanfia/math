import Submission.Obl.FixedPriceDeployment.Interfaces
import Submission.Lib.DeploymentCore

set_option autoImplicit false

namespace Submission.Obl.FixedPriceDeployment

open MeasureTheory Filter
open Submission.Lib.DeploymentCore
open scoped Topology

theorem infinite_subOrbit_classes {Γ X Z : Type} [Group Γ] [MulAction Γ X]
    (H : Subgroup Γ) [Infinite H] (P : Z → X)
    (hfree : ∀ z : Z, ∀ g : Γ, g • P z = P z → g = 1)
    (hsat : ∀ (z : Z) (g : Γ), ∃ w : Z, P w = g • P z) (z : Z) :
    {w | SubOrbit H P z w}.Infinite := by
  classical
  let f : H → Z := fun h => Classical.choose (hsat z (h : Γ))
  have hf (h : H) : P (f h) = (h : Γ) • P z := Classical.choose_spec (hsat z (h : Γ))
  have hinj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    exact displacement_unique hfree (hf a) ((congrArg P hab).trans (hf b))
  apply (Set.infinite_range_of_injective hinj).mono
  rintro w ⟨h, rfl⟩
  exact ⟨(h : Γ)⁻¹, H.inv_mem h.property, by rw [hf, inv_smul_smul]⟩

theorem pullbacks_le {Γ X Z : Type} [Group Γ] [MulAction Γ X]
    {L H B : Subgroup Γ} {P : Z → X} {R RL RB RH : Setoid Z}
    (hpb : Pullbacks L H B P R RL RB RH) (hinter : L ⊓ B = H) :
    RH ≤ RL ∧ RH ≤ RB ∧ RL ≤ R ∧ RB ≤ R := by
  have hHL : H ≤ L := hinter ▸ inf_le_left
  have hHB : H ≤ B := hinter ▸ inf_le_right
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z w h
    exact (hpb.2.1 z w).mpr (SubOrbit.mono hHL ((hpb.2.2.2 z w).mp h))
  · intro z w h
    exact (hpb.2.2.1 z w).mpr (SubOrbit.mono hHB ((hpb.2.2.2 z w).mp h))
  · intro z w h
    obtain ⟨g, hg, he⟩ := (hpb.2.1 z w).mp h
    exact (hpb.1 z w).mpr ⟨g, he⟩
  · intro z w h
    obtain ⟨g, hg, he⟩ := (hpb.2.2.1 z w).mp h
    exact (hpb.1 z w).mpr ⟨g, he⟩

theorem stages_limit {Γ X Z : Type} [Group Γ] [MulAction Γ X]
    [MeasurableSpace Z] (ν : Measure Z) [IsFiniteMeasure ν]
    {L H B : Subgroup Γ} [Infinite H] {P : Z → X} {R RL RB RH : Setoid Z}
    {EA0 EB0 : FixedPrice.Graphing ν} {e : ENNReal}
    {S QA QB : ℕ → Setoid Z} {EA EB : ℕ → FixedPrice.Graphing ν}
    (hpb : Pullbacks L H B P R RL RB RH)
    (hfree : ∀ z : Z, ∀ g : Γ, g • P z = P z → g = 1)
    (hsat : ∀ (z : Z) (g : Γ), ∃ w : Z, P w = g • P z)
    (hinter : L ⊓ B = H)
    (hnormal : ∀ l : List Γ, 2 ≤ l.length →
      (∀ g ∈ l, g ∉ H ∧ (g ∈ L ∨ g ∈ B)) →
      l.IsChain (fun g h => (g ∈ L ∧ h ∈ B) ∨ (g ∈ B ∧ h ∈ L)) →
      l.prod ∉ L ∧ l.prod ∉ B)
    (hst : Stages ν R RL RB RH EA0 EB0 e S QA QB EA EB)
    (hsmall : SmallSets ν R) :
    Tendsto (fun n => IntegralSize ν (S n)) atTop (nhds 0) := by
  rcases hst with ⟨hzero, hmonoS, hmonoA, hmonoB, hborel, hinc, hgen, hcap, hcost⟩
  have hexhaust : ∀ z w, RelUnion (fun n => (S n).r) z w ↔ SubOrbit H P z w := by
    refine exhaust_amalgamating_relation
      (A := fun n => (QA n).r) (C := fun n => (QB n).r)
      (S := fun n => (S n).r) (P := P)
      (fun n m h z w hn => hmonoA h hn) (fun n m h z w hn => hmonoB h hn)
      (fun n => (QA n).iseqv) (fun n => (QB n).iseqv) hfree
      (fun n z w h => (hpb.2.1 z w).mp ((hinc n).2.2.2.1 h))
      (fun n z w h => (hpb.2.2.1 z w).mp ((hinc n).2.2.2.2 h))
      (fun n z w h => (hpb.2.2.2 z w).mp ((hinc n).1 h))
      (fun n z w h => (hinc n).2.1 h) (fun n z w h => (hinc n).2.2.1 h)
      ?_ ?_ hinter hnormal ?_
    · intro n z w hn hH
      refine ⟨2*n+1, (hcap n).1 ⟨?_, (hpb.2.2.2 z w).mpr hH⟩⟩
      exact hmonoA (show n ≤ 2*n by omega) hn
    · intro n z w hn hH
      refine ⟨2*n+2, (hcap n).2 ⟨?_, (hpb.2.2.2 z w).mpr hH⟩⟩
      exact hmonoB (show n ≤ 2*n+1 by omega) hn
    · intro z w hH
      obtain ⟨g, hg, he⟩ := hH
      have hR : R.r z w := (hpb.1 z w).mpr ⟨g, he⟩
      have hj : Relation.EqvGen (fun z w => (QA 0).r z w ∨ (QB 0).r z w) z w := by
        change (Relation.EqvGen.setoid _).r z w
        rw [← Setoid.sup_eq_eqvGen, (hgen 0).2.2]
        exact hR
      apply Relation.EqvGen.mono (fun z w h => ?_) z w hj
      exact h.elim (fun h => Or.inl ⟨0, h⟩) (fun h => Or.inr ⟨0, h⟩)
  have hSR : ∀ n, S n ≤ R := fun n =>
    (hinc n).1.trans ((pullbacks_le hpb hinter).1.trans (pullbacks_le hpb hinter).2.2.1)
  have hmeas : ∀ n, Measurable (classMass (S n).r) := fun n =>
    (hsmall (S n) (hSR n) (hborel n).1).1
  have hinf : ∀ z : Z, {w | ∃ n, (S n).r z w}.Infinite := by
    intro z
    have he : {w | ∃ n, (S n).r z w} = {w | SubOrbit H P z w} := by
      ext w
      exact hexhaust z w
    rw [he]
    exact infinite_subOrbit_classes H P hfree hsat z
  exact tendsto_kappa_zero ν (fun n m h z w hn => hmonoS h hn)
    (fun n z => (S n).refl z) hmeas (Eventually.of_forall hinf)

theorem relative_inf_le {Γ X : Type} [Group Γ] [MulAction Γ X] [MeasurableSpace X]
    (J : Subgroup (FreeGroup (Fin 100))) (ι : FreeGroup (Fin 100) →* Γ)
    (L H : Subgroup Γ) (hL : L = ι.range) (hH : H = J.map ι)
    (μ : Measure X) (F : FixedPrice.Graphing μ)
    (hedge : ∀ (i : ℕ) (x : X), x ∈ (F i).dom → ∃ g ∈ L, g • x = (F i).toFun x)
    (hgen : ∀ᵐ x ∂μ, ∀ g ∈ L, Relation.EqvGen
      (fun y z : X => (∃ h ∈ H, h • y = z) ∨ FixedPrice.Graphing.Step F y z) x (g • x)) :
    (⨅ (E : FixedPrice.Graphing μ) (_ :
      (∀ (i : ℕ) (x : X), x ∈ (E i).dom → ∃ a : FreeGroup (Fin 100), ι a • x = (E i).toFun x) ∧
      ∀ᵐ x ∂μ, ∀ a : FreeGroup (Fin 100), Relation.EqvGen
        (fun y z : X => (∃ h : J, ι h • y = z) ∨ FixedPrice.Graphing.Step E y z) x (ι a • x)),
      FixedPrice.Graphing.cost E) ≤ FixedPrice.Graphing.cost F := by
  have hadm :
      (∀ (i : ℕ) (x : X), x ∈ (F i).dom → ∃ a : FreeGroup (Fin 100), ι a • x = (F i).toFun x) ∧
      ∀ᵐ x ∂μ, ∀ a : FreeGroup (Fin 100), Relation.EqvGen
        (fun y z : X => (∃ h : J, ι h • y = z) ∨ FixedPrice.Graphing.Step F y z) x (ι a • x) := by
    constructor
    · intro i x hx
      obtain ⟨g, hg, he⟩ := hedge i x hx
      rw [hL] at hg
      obtain ⟨a, rfl⟩ := hg
      exact ⟨a, he⟩
    · apply hgen.mono
      intro x hx a
      have ha : ι a ∈ L := by rw [hL]; exact ⟨a, rfl⟩
      apply Relation.EqvGen.mono (fun y z hyz => ?_) x (ι a • x) (hx (ι a) ha)
      rcases hyz with ⟨h, hh, he⟩ | he
      · rw [hH] at hh
        obtain ⟨j, hj, rfl⟩ := Subgroup.mem_map.mp hh
        exact Or.inl ⟨⟨j, hj⟩, he⟩
      · exact Or.inr he
  exact iInf_le_of_le F (iInf_le_of_le hadm le_rfl)

end Submission.Obl.FixedPriceDeployment
