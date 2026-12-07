import Submission.Lib.GraphingTools.Translations
import Submission.Obl.FixedPriceConstruction.MarkerGraphing
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

namespace Submission.Obl.DeploymentSubdivision

open MeasureTheory Set Filter
open scoped ENNReal Topology
open Submission.Lib.GraphingTools
open Submission.Obl.FixedPriceConstruction (finiteGraphing finiteGraphing_apply
  finiteGraphing_cost translationAvailable)

variable {Γ X : Type} [Group Γ] [Countable Γ] [MeasurableSpace X]
  [MeasurableEq X] [MulAction Γ X] {μ : Measure X}

def finitePrefix (E : FixedPrice.Graphing μ) (n : ℕ) : FixedPrice.Graphing μ :=
  finiteGraphing (fun i : Fin n => E i)

theorem step_prefix {E : FixedPrice.Graphing μ} {n : ℕ} {x y : X} :
    FixedPrice.Graphing.Step (finitePrefix E n) x y ↔
      ∃ i, i < n ∧ x ∈ (E i).dom ∧ (E i).toFun x = y := by
  classical
  constructor
  · rintro ⟨i, hx, hxy⟩
    by_cases hi : i < n
    · exact ⟨i, hi, by simpa [finitePrefix, finiteGraphing, hi] using hx,
        by simpa [finitePrefix, finiteGraphing, hi] using hxy⟩
    · simp [finitePrefix, finiteGraphing, hi,
        Submission.Obl.FixedPriceConstruction.emptyPartial] at hx
  · rintro ⟨i, hi, hx, hxy⟩
    exact ⟨i, by simpa [finitePrefix, finiteGraphing, hi] using hx,
      by simpa [finitePrefix, finiteGraphing, hi] using hxy⟩

theorem rel_prefix_mono (E : FixedPrice.Graphing μ) {m n : ℕ} (hmn : m ≤ n)
    {x y : X} (h : FixedPrice.Graphing.Rel (finitePrefix E m) x y) :
    FixedPrice.Graphing.Rel (finitePrefix E n) x y := by
  induction h with
  | rel x y h =>
      obtain ⟨i, hi, hx, hxy⟩ := step_prefix.mp h
      exact Relation.EqvGen.rel _ _ (step_prefix.mpr ⟨i, lt_of_lt_of_le hi hmn, hx, hxy⟩)
  | refl x => exact Relation.EqvGen.refl x
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

theorem rel_iff_exists_prefix (E : FixedPrice.Graphing μ) (x y : X) :
    FixedPrice.Graphing.Rel E x y ↔
      ∃ n, FixedPrice.Graphing.Rel (finitePrefix E n) x y := by
  constructor
  · intro h
    induction h with
    | rel x y h =>
      obtain ⟨i, hx, hxy⟩ := h
      exact ⟨i + 1, Relation.EqvGen.rel _ _
        (step_prefix.mpr ⟨i, Nat.lt_succ_self i, hx, hxy⟩)⟩
    | refl x => exact ⟨0, Relation.EqvGen.refl x⟩
    | symm x y _ ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n, Relation.EqvGen.symm _ _ hn⟩
    | trans x y z _ _ ih₁ ih₂ =>
      obtain ⟨m, hm⟩ := ih₁
      obtain ⟨n, hn⟩ := ih₂
      exact ⟨max m n, Relation.EqvGen.trans _ _ _
        (rel_prefix_mono E (le_max_left _ _) hm)
        (rel_prefix_mono E (le_max_right _ _) hn)⟩
  · rintro ⟨n, hn⟩
    induction hn with
    | rel x y h =>
      obtain ⟨i, _, hx, hxy⟩ := step_prefix.mp h
      exact Relation.EqvGen.rel _ _ ⟨i, hx, hxy⟩
    | refl x => exact Relation.EqvGen.refl x
    | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- The missing part of a generator translation after a finite finitePrefix. -/
def missing (E : FixedPrice.Graphing μ) (n : ℕ) (g : Γ) : Set X :=
  {x | ¬ FixedPrice.Graphing.Rel (finitePrefix E n) x (g • x)}

theorem measurableSet_missing (hμ : FixedPrice.IsPMPAction Γ μ)
    (E : FixedPrice.Graphing μ) (n : ℕ) (g : Γ) : MeasurableSet (missing E n g) :=
  ((GraphingOps.measurableSet_rel (finitePrefix E n)).preimage
    (measurable_id.prodMk (hμ g).measurable)).compl

theorem missing_antitone (E : FixedPrice.Graphing μ) (g : Γ) :
    Antitone (fun n => missing E n g) := by
  intro m n hmn x hx hm
  exact hx (rel_prefix_mono E hmn hm)

theorem missing_measure_tendsto [IsFiniteMeasure μ]
    (hμ : FixedPrice.IsPMPAction Γ μ) (E : FixedPrice.Graphing μ)
    (hE : FixedPrice.Graphing.Generates Γ E) (g : Γ) :
    Tendsto (fun n => μ (missing E n g)) atTop (𝓝 0) := by
  have hz : μ (⋂ n, missing E n g) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hE.2] with x hx
    obtain ⟨n, hn⟩ := (rel_iff_exists_prefix E x (g • x)).mp (hx g)
    exact fun hm => (mem_iInter.mp hm n) hn
  simpa only [hz, Function.comp_def] using tendsto_measure_iInter_atTop (μ := μ)
    (fun n => (measurableSet_missing hμ E n g).nullMeasurableSet)
    (missing_antitone E g) ⟨0, measure_ne_top _ _⟩

/-- A finite family of translation restrictions generating all orbits exactly,
with cost arbitrarily close to the given countable graphing. -/
theorem finite_translation_approximation [IsProbabilityMeasure μ]
    (hμ : FixedPrice.IsPMPAction Γ μ) (hfg : Group.FG Γ)
    (E : FixedPrice.Graphing μ) (hE : FixedPrice.Graphing.Generates Γ E)
    (e : ENNReal) (he : 0 < e) :
    ∃ (I : Type) (_ : Fintype I) (F : I → FixedPrice.PartialPMPBij μ) (g : I → Γ),
      (∀ i x, x ∈ (F i).dom → (F i).toFun x = g i • x) ∧
      (∀ (x : X) (a : Γ), FixedPrice.Graphing.Rel (Families.ofCountable F) x (a • x)) ∧
      (∑ i, μ (F i).dom) ≤ FixedPrice.Graphing.cost E + e := by
  classical
  obtain ⟨E', hstep, hcost, htrans⟩ := GraphingOps.exists_translation_refinement hμ E hE.1
  have hrel : ∀ x y, FixedPrice.Graphing.Rel E' x y ↔ FixedPrice.Graphing.Rel E x y := by
    intro x y
    exact ⟨Relation.EqvGen.mono (fun x y h => (hstep x y).mp h) x y,
      Relation.EqvGen.mono (fun x y h => (hstep x y).mpr h) x y⟩
  have hgen : FixedPrice.Graphing.Generates Γ E' := by
    refine ⟨?_, ?_⟩
    · intro i x hx
      obtain ⟨j, hj, hjx⟩ := (hstep x ((E' i).toFun x)).mp ⟨i, hx, rfl⟩
      simpa only [← hjx] using hE.1 j x hj
    · filter_upwards [hE.2] with x hx a
      exact (hrel x _).mpr (hx a)
  obtain ⟨S, hS, hfin⟩ := Group.fg_iff.mp hfg
  letI : Fintype S := hfin.fintype
  have ht : Tendsto (fun n => ∑ s : S, μ (missing E' n (s : Γ))) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.univ : Finset S)
      (fun s _ => missing_measure_tendsto hμ E' hgen (s : Γ))
  obtain ⟨n, hn⟩ := (ht.eventually_lt_const he).exists
  let F : Fin n ⊕ S → FixedPrice.PartialPMPBij μ := Sum.elim
    (fun i => E' i)
    (fun s => Partial.restrict (Partial.translation hμ s)
      (missing E' n (s : Γ)) (measurableSet_missing hμ E' n s))
  let G := Families.ofCountable F
  have hp : ∀ x y, FixedPrice.Graphing.Rel (finitePrefix E' n) x y →
      FixedPrice.Graphing.Rel G x y := by
    intro x y h
    induction h with
    | rel x y h =>
      obtain ⟨i, hi, hx, hxy⟩ := step_prefix.mp h
      exact Relation.EqvGen.rel _ _ ((Families.step_ofCountable F x y).mpr
        ⟨Sum.inl ⟨i, hi⟩, hx, hxy⟩)
    | refl x => exact Relation.EqvGen.refl x
    | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  have hav : (⊤ : Subgroup Γ) ≤ translationAvailable G := by
    rw [← hS]
    apply (Subgroup.closure_le _).mpr
    intro s hs x
    by_cases hx : FixedPrice.Graphing.Rel (finitePrefix E' n) x (s • x)
    · exact hp x _ hx
    · exact Relation.EqvGen.rel _ _ ((Families.step_ofCountable F x (s • x)).mpr
        ⟨Sum.inr ⟨s, hs⟩, ⟨mem_univ x, hx⟩, rfl⟩)
  choose a ha using htrans
  refine ⟨Fin n ⊕ S, inferInstance, F, Sum.elim (fun i => a i) Subtype.val, ?_,
    fun x s => hav (Subgroup.mem_top s) x, ?_⟩
  · intro i
    cases i with
    | inl i => exact ha i
    | inr s => exact fun _ _ => rfl
  · calc
      (∑ i, μ (F i).dom) = (∑ i : Fin n, μ (E' i).dom) +
          ∑ s : S, μ (missing E' n (s : Γ)) := by
        simp [F, Fintype.sum_sum_type, Partial.restrict_dom]
      _ ≤ FixedPrice.Graphing.cost E' + e :=
        add_le_add (by
          rw [FixedPrice.Graphing.cost]
          calc
            (∑ i : Fin n, μ (E' i).dom) = ∑ i ∈ Finset.range n, μ (E' i).dom :=
              Fin.sum_univ_eq_sum_range (fun i => μ (E' i).dom) n
            _ ≤ _ := ENNReal.sum_le_tsum (Finset.range n)) hn.le
      _ = FixedPrice.Graphing.cost E + e := by rw [hcost]

end Submission.Obl.DeploymentSubdivision
