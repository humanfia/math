import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Constructions.UnitInterval
import ChallengeDeps

namespace Submission.Obl.FixedPriceConstruction

open MeasureTheory

variable (Γ : Type*) [Group Γ]

/-- The Bernoulli shift, using the left-action convention. -/
abbrev bernoulliAction : MulAction Γ (Γ → unitInterval) where
  smul g x h := x (g⁻¹ * h)
  one_smul x := by
    change (fun h => x ((1 : Γ)⁻¹ * h)) = x
    funext h
    simp
  mul_smul g k x := by
    change (fun h => x ((g * k)⁻¹ * h)) = fun h => x (k⁻¹ * (g⁻¹ * h))
    funext h
    simp [mul_assoc]

noncomputable def bernoulliMeasure : Measure (Γ → unitInterval) :=
  Measure.infinitePi (fun _ : Γ => (volume : Measure unitInterval))

omit [Group Γ] in
theorem bernoulli_probability : IsProbabilityMeasure (bernoulliMeasure Γ) := by
  unfold bernoulliMeasure
  infer_instance

section

local instance : MulAction Γ (Γ → unitInterval) := bernoulliAction Γ

@[simp] theorem bernoulli_smul_apply (g : Γ) (x : Γ → unitInterval) (h : Γ) :
    (g • x) h = x (g⁻¹ * h) := rfl

theorem bernoulli_pmp : FixedPrice.IsPMPAction Γ (bernoulliMeasure Γ) := by
  intro g
  change MeasurePreserving (fun (x : Γ → unitInterval) h => x (g⁻¹ * h)) _ _
  refine ⟨by fun_prop, ?_⟩
  exact Measure.map_infinitePi_infinitePi_of_inj (mul_right_injective g⁻¹)

omit [Group Γ] in
/-- Distinct coordinates of the continuous Bernoulli space differ almost surely. -/
theorem bernoulli_coord_ne {i j : Γ} (hij : i ≠ j) :
    ∀ᵐ x ∂bernoulliMeasure Γ, x i ≠ x j := by
  have hdiag : ((volume : Measure unitInterval).prod volume)
      {p : unitInterval × unitInterval | p.1 = p.2} = 0 := by
    rw [Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
    simp [Set.preimage]
  rw [ae_iff]
  simp only [not_not]
  change bernoulliMeasure Γ {x | x i = x j} = 0
  have hm := Measure.map_apply (μ := bernoulliMeasure Γ)
    (by fun_prop : Measurable (fun x : Γ → unitInterval => (x i, x j)))
    (measurableSet_eq_fun measurable_fst measurable_snd)
  simp only [bernoulliMeasure] at hm
  rw [Measure.infinitePi_map_eval_prod hij] at hm
  exact hm.symm.trans hdiag

/-- The continuous Bernoulli action of a countable group is essentially free. -/
theorem bernoulli_free [Countable Γ] :
    FixedPrice.IsEssentiallyFree Γ (bernoulliMeasure Γ) := by
  rw [FixedPrice.IsEssentiallyFree, ae_all_iff]
  intro g
  by_cases hg : g = 1
  · exact Filter.Eventually.of_forall (fun _ _ => hg)
  · filter_upwards [bernoulli_coord_ne Γ (i := g⁻¹) (j := 1)
      (by simpa using hg)] with x hx
    intro hfix
    exact (hx (by simpa using congrFun hfix 1)).elim

end

/-- The Bernoulli package used in the construction theorem. -/
theorem exists_bernoulli [Countable Γ] :
    ∃ (μ : Measure (Γ → unitInterval)) (_ : IsProbabilityMeasure μ)
      (_ : MulAction Γ (Γ → unitInterval)),
      μ = Measure.infinitePi (fun _ : Γ => (volume : Measure unitInterval)) ∧
      (∀ (g : Γ) (x : Γ → unitInterval) (h : Γ), (g • x) h = x (g⁻¹ * h)) ∧
      FixedPrice.IsPMPAction Γ μ ∧ FixedPrice.IsEssentiallyFree Γ μ := by
  let _ := bernoulliAction Γ
  exact ⟨bernoulliMeasure Γ, bernoulli_probability Γ, bernoulliAction Γ,
    rfl, fun _ _ _ => rfl, bernoulli_pmp Γ, bernoulli_free Γ⟩

end Submission.Obl.FixedPriceConstruction
