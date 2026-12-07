import Submission.Obl.FixedPriceConstruction.Graphing
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace Submission.Obl.FixedPriceConstruction

open MeasureTheory Set

variable {Γ X : Type*} [Group Γ] [MeasurableSpace X] [MulAction Γ X]
  {μ : Measure X}

/-- Elements whose action edges are everywhere connected by the graphing. -/
def translationAvailable (E : FixedPrice.Graphing μ) : Subgroup Γ where
  carrier := {g | ∀ x, E.Rel x (g • x)}
  one_mem' := fun x => by
    simpa only [one_smul, FixedPrice.Graphing.Rel] using
      Relation.EqvGen.refl (r := E.Step) x
  mul_mem' := by
    intro g k hg hk x
    rw [mul_smul]
    exact Relation.EqvGen.trans _ _ _ (hk x) (hg (k • x))
  inv_mem' := by
    intro g hg x
    have hh := Relation.EqvGen.symm _ _ (hg (g⁻¹ • x))
    simpa only [smul_inv_smul, FixedPrice.Graphing.Rel] using hh

/-- A commuting stable letter transports every restricted generator edge to every point. -/
theorem exists_marker_graphing [IsProbabilityMeasure μ]
    (hμ : FixedPrice.IsPMPAction Γ μ) {N : ℕ} (t : Γ) (b : Fin N → Γ)
    (B : Subgroup Γ) (hB : B = Subgroup.closure (Set.insert t (Set.range b)))
    (hcomm : ∀ i, Commute t (b i)) (C : Set X) (hC : MeasurableSet C)
    (hcover : ∀ x : X, ∃ n : ℤ, t ^ n • x ∈ C) :
    ∃ E : FixedPrice.Graphing μ, E.IsSubOrbit B ∧
      B ≤ translationAvailable (Γ := Γ) E ∧ E.cost = 1 + (N : ENNReal) * μ C := by
  classical
  let F : Fin (N + 1) → FixedPrice.PartialPMPBij μ :=
    Fin.cases (partialTranslate hμ t Set.univ MeasurableSet.univ)
      (fun i => partialTranslate hμ (b i) C hC)
  let E := finiteGraphing F
  have htB : t ∈ B := hB ▸ Subgroup.subset_closure (Or.inl rfl)
  have hbB (i : Fin N) : b i ∈ B :=
    hB ▸ Subgroup.subset_closure (Or.inr ⟨i, rfl⟩)
  have hsubF : ∀ i : Fin (N + 1), ∀ x ∈ (F i).dom,
      FixedPrice.OrbitRel B x ((F i).toFun x) := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · intro x _
      exact ⟨⟨t, htB⟩, rfl⟩
    · intro x _
      exact ⟨⟨b j, hbB j⟩, rfl⟩
  have hsub : E.IsSubOrbit B := by
    intro n x hx
    by_cases hn : n < N + 1
    · have hx' : x ∈ (F ⟨n, hn⟩).dom := by
        simpa only [E, finiteGraphing, dif_pos hn] using hx
      simpa only [E, finiteGraphing, dif_pos hn] using hsubF ⟨n, hn⟩ x hx'
    · have : x ∈ (∅ : Set X) := by
        simpa only [E, finiteGraphing, dif_neg hn, emptyPartial] using hx
      exact this.elim
  have htA : t ∈ translationAvailable (Γ := Γ) E := by
    intro x
    exact finiteGraphing_step F 0 x (mem_univ x)
  have hbA (i : Fin N) : b i ∈ translationAvailable (Γ := Γ) E := by
    intro x
    obtain ⟨n, hn⟩ := hcover x
    have hpow (y : X) : E.Rel y (t ^ n • y) :=
      ((translationAvailable E).zpow_mem htA n) y
    have hedge : E.Rel (t ^ n • x) (b i • (t ^ n • x)) :=
      finiteGraphing_step F i.succ (t ^ n • x) hn
    have heq : b i • (t ^ n • x) = t ^ n • (b i • x) := by
      simp only [← mul_smul]
      exact congrArg (fun g : Γ => g • x) ((hcomm i).zpow_left n).eq.symm
    have hback : E.Rel (b i • (t ^ n • x)) (b i • x) := by
      rw [heq]
      exact Relation.EqvGen.symm _ _ (hpow (b i • x))
    exact Relation.EqvGen.trans _ _ _ (hpow x) (Relation.EqvGen.trans _ _ _ hedge hback)
  have hBA : B ≤ translationAvailable (Γ := Γ) E := by
    rw [hB]
    apply (Subgroup.closure_le _).mpr
    rintro g (rfl | ⟨i, rfl⟩)
    · exact htA
    · exact hbA i
  have hcost : E.cost = 1 + (N : ENNReal) * μ C := by
    rw [finiteGraphing_cost]
    simp [F, Fin.sum_univ_succ, partialTranslate]
  exact ⟨E, hsub, hBA, hcost⟩

theorem marker_graphing_cost_bound [IsProbabilityMeasure μ]
    (hμ : FixedPrice.IsPMPAction Γ μ) {N : ℕ} (t : Γ) (b : Fin N → Γ)
    (B : Subgroup Γ) (hB : B = Subgroup.closure (Set.insert t (Set.range b)))
    (hcomm : ∀ i, Commute t (b i)) (C : Set X) (hC : MeasurableSet C)
    (hcover : ∀ x : X, ∃ n : ℤ, t ^ n • x ∈ C) :
    FixedPrice.actionCost B μ ≤ 1 + (N : ENNReal) * μ C := by
  obtain ⟨E, hsub, hBA, hcost⟩ := exists_marker_graphing hμ t b B hB hcomm C hC hcover
  have hgen : E.Generates B :=
    ⟨hsub, Filter.Eventually.of_forall (fun x g => hBA g.property x)⟩
  unfold FixedPrice.actionCost
  exact iInf_le_of_le E (iInf_le_of_le hgen hcost.le)

end Submission.Obl.FixedPriceConstruction
