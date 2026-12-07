import Submission.Obl.k4_raw_localized_native_systems.Window.HeavyWitnesses

namespace Submission.Obl.k4_raw_localized_native_systems.Deletion

open MeasureTheory Set
open Window

noncomputable section

/-- A true earlier coverage lower bound and a smaller common exceptional
mass ensure that the half-heavy witness family is nonempty. This supplies a
default tag independently of the mass of a later current subfamily. -/
theorem exists_active_witness_of_small_loss {X ι β : Type*} [MeasurableSpace X]
    [Fintype ι] [Fintype β] [DecidableEq β]
    (μ : β → Measure X) (ω : β → ENNReal) (γ : ι → β)
    (F : ι → Set X) (Good : β → Set X)
    (hF : ∀ e, MeasurableSet (F e)) (hGood : ∀ w, MeasurableSet (Good w))
    (hfin : ∀ e, μ (γ e) (F e) ≠ ⊤)
    (hmult : ∀ w x, (∑ e ∈ Finset.univ.filter (fun e => γ e = w),
      (F e).indicator (1 : X → ENNReal) x) ≤ 2)
    (hsmall : 4 * (∑ w, ω w * μ w (Good w)ᶜ) < ∑ e, ω (γ e) * μ (γ e) (F e)) :
    ∃ e, activeWitness μ γ F Good e := by
  classical
  by_contra h
  push Not at h
  have hinactive := inactive_witness_mass_le μ ω γ F Good hfin
  simp only [h, ite_true] at hinactive
  have hcut := Submission.Obl.k4_true_forest_own_depth_preparation.weighted_common_cut_loss
    μ ω γ F Good hF hGood hmult
  have hcut' := mul_le_mul' (le_rfl : (2 : ENNReal) ≤ 2) hcut
  have hupper : (∑ e, ω (γ e) * μ (γ e) (F e)) ≤
      4 * (∑ w, ω w * μ w (Good w)ᶜ) := by
    apply hinactive.trans
    convert hcut' using 1 <;> ring
  exact (not_le_of_gt hsmall) hupper

/-- A second common exceptional event can remove entire earlier references
while preserving a default half-heavy reference. In particular, this applies
to the original world union of short-major witnesses. -/
theorem exists_active_witness_satisfying_of_small_loss
    {X ι β : Type*} [MeasurableSpace X] [Fintype ι] [Fintype β] [DecidableEq β]
    (μ : β → Measure X) (ω : β → ENNReal) (γ : ι → β)
    (F : ι → Set X) (Good Bad : β → Set X) (P : ι → Prop)
    (hF : ∀ e, MeasurableSet (F e)) (hGood : ∀ w, MeasurableSet (Good w))
    (hBad : ∀ w, MeasurableSet (Bad w))
    (hfin : ∀ e, μ (γ e) (F e) ≠ ⊤)
    (hmult : ∀ w x, (∑ e ∈ Finset.univ.filter (fun e => γ e = w),
      (F e).indicator (1 : X → ENNReal) x) ≤ 2)
    (hcover : ∀ e, ¬ P e → F e ⊆ Bad (γ e))
    (hsmall : 4 * (∑ w, ω w * μ w (Good w)ᶜ) +
      2 * (∑ w, ω w * μ w (Bad w)) < ∑ e, ω (γ e) * μ (γ e) (F e)) :
    ∃ e, activeWitness μ γ F Good e ∧ P e := by
  classical
  by_contra h
  have hP : ∀ e, activeWitness μ γ F Good e → ¬ P e := by
    intro e he hp
    exact h ⟨e, he, hp⟩
  have hsplit : (∑ e, ω (γ e) * μ (γ e) (F e)) ≤
      (∑ e, if ¬ activeWitness μ γ F Good e then ω (γ e) * μ (γ e) (F e) else 0) +
        ∑ e, ω (γ e) * μ (γ e) (F e \ (Bad (γ e))ᶜ) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro e _
    by_cases he : activeWitness μ γ F Good e
    · have hset : F e \ (Bad (γ e))ᶜ = F e := by
        rw [sdiff_compl, inter_eq_left.mpr (hcover e (hP e he))]
      simp only [he, not_true_eq_false, ite_false, hset, zero_add, le_refl]
    · simp only [he, not_false_eq_true, ite_true]
      exact le_self_add
  have hinactive := inactive_witness_mass_le μ ω γ F Good hfin
  have hcut := Submission.Obl.k4_true_forest_own_depth_preparation.weighted_common_cut_loss
    μ ω γ F Good hF hGood hmult
  have hcutBad := Submission.Obl.k4_true_forest_own_depth_preparation.weighted_common_cut_loss
    μ ω γ F (fun w => (Bad w)ᶜ) hF (fun w => (hBad w).compl) hmult
  simp only [compl_compl] at hcutBad
  have hupper : (∑ e, ω (γ e) * μ (γ e) (F e)) ≤
      4 * (∑ w, ω w * μ w (Good w)ᶜ) + 2 * (∑ w, ω w * μ w (Bad w)) := by
    apply hsplit.trans
    apply add_le_add _ hcutBad
    apply hinactive.trans
    convert mul_le_mul' (le_rfl : (2 : ENNReal) ≤ 2) hcut using 1 <;> ring
  exact (not_le_of_gt hsmall) hupper

end
end Submission.Obl.k4_raw_localized_native_systems.Deletion
