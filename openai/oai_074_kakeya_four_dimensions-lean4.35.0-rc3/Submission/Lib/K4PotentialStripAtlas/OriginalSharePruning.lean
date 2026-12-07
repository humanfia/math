/- Adapted from: here:o267
   Session x0945, commit83b193ae, Submission/Obl/k4_original_potential_reference_completion/OriginalSharePruning.lean.
   Original-law source/state export; earlier provenance retained below. -/
import Submission.Lib.K4PotentialStripAtlas.Basic
import Submission.Lib.K4PotentialStripAtlas.ObservedAngularStates

namespace Submission.Lib.K4PotentialStripAtlas
open Submission.Lib.K4PotentialPlaneMenus

open Set MeasureTheory Submission.Lib.K4AngularCharge
open scoped BigOperators ENNReal

noncomputable section

def originalShareSource {Ω O α : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [Nonempty Ω] [MeasurableSpace O] {W : ℕ}
    (μ : Fin W → Measure Ω) [∀ w, IsFiniteMeasure (μ w)]
    (obs : Fin W → Ω → O) (world : α → Fin W) (F : α → Set Ω)
    (θ : ENNReal) (a : α) : Set Ω :=
  F a ∩ {x | θ ≤ labelShare (μ (world a)) (obs (world a)) (F a) x}

/-- Conditional shares are cut under each unchanged original world law.
The loss depends on terminal list multiplicity, independently of the total
number of formatted parents or subsequent base cells. -/
theorem original_share_pruning {Ω O α : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace O] [MeasurableEq O]
    [Fintype α] {W : ℕ}
    (μ : Fin W → Measure Ω) [∀ w, IsFiniteMeasure (μ w)] (weight : Fin W → ENNReal)
    (obs : Fin W → Ω → O) (hobs : ∀ w, Measurable (obs w))
    (world : α → Fin W) (F : α → Set Ω) (hF : ∀ a, MeasurableSet (F a))
    (lst : Fin W → O → Finset α)
    (hknown : ∀ a x, x ∈ F a → a ∈ lst (world a) (obs (world a) x))
    (K : ℕ) (hK : ∀ w o, (lst w o).card ≤ K) (θ : ENNReal) :
    (∀ a, MeasurableSet (originalShareSource μ obs world F θ a)) ∧
    (∑ a, weight (world a) * μ (world a) (F a)) ≤
      (∑ a, weight (world a) * μ (world a) (originalShareSource μ obs world F θ a)) +
        (K : ENNReal) * θ * ∑ w, weight w * μ w univ := by
  classical
  let Fw (w : Fin W) (a : α) : Set Ω := if world a = w then F a else ∅
  have hFw (w : Fin W) (a : α) : MeasurableSet (Fw w a) := by
    dsimp [Fw]
    split_ifs <;> simp_all
  have hbadw (w : Fin W) :
      (∑ a, μ w (Fw w a ∩ {x | labelShare (μ w) (obs w) (Fw w a) x < θ})) ≤
        (K : ENNReal) * θ * μ w univ := by
    apply share_pruning (μ w) (obs w) (hobs w) (Fw w) (hFw w) (lst w) ?_ K (hK w) θ
    intro a x hx
    by_cases hw : world a = w
    · simp only [Fw, ite_eq_left hw] at hx
      simpa only [hw] using hknown a x hx
    · simp only [Fw, ite_eq_right hw, mem_empty_iff_false] at hx
  have hbad :
      (∑ a, weight (world a) * μ (world a)
        (F a ∩ {x | labelShare (μ (world a)) (obs (world a)) (F a) x < θ})) ≤
        (K : ENNReal) * θ * ∑ w, weight w * μ w univ := by
    have heq :
        (∑ a, weight (world a) * μ (world a)
          (F a ∩ {x | labelShare (μ (world a)) (obs (world a)) (F a) x < θ})) =
        ∑ w, weight w * ∑ a, μ w (Fw w a ∩ {x | labelShare (μ w) (obs w) (Fw w a) x < θ}) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      symm
      rw [Finset.sum_eq_single (world a)]
      · simp only [Fw, ite_eq_left rfl]
      · intro w hw hne
        simp only [Fw, ite_eq_right (Ne.symm hne), empty_inter, measure_empty, mul_zero]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ _))
    rw [heq]
    calc
      _ ≤ ∑ w, weight w * ((K : ENNReal) * θ * μ w univ) :=
        Finset.sum_le_sum (fun w _ => mul_le_mul' le_rfl (hbadw w))
      _ = _ := by
        simp only [← mul_assoc, mul_comm (weight _), mul_left_comm, Finset.mul_sum]
  refine ⟨?_, ?_⟩
  · intro a
    exact (hF a).inter (measurableSet_le measurable_const
      (measurable_labelShare _ (hobs _) (hF a)))
  · have hsplit (a : α) : μ (world a) (F a) ≤
        μ (world a) (originalShareSource μ obs world F θ a) +
        μ (world a) (F a ∩ {x | labelShare (μ (world a)) (obs (world a)) (F a) x < θ}) := by
      apply (measure_mono ?_).trans (measure_union_le _ _)
      intro x hx
      by_cases h : θ ≤ labelShare (μ (world a)) (obs (world a)) (F a) x
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, not_le.mp h⟩
    calc
      _ ≤ ∑ a, weight (world a) *
          (μ (world a) (originalShareSource μ obs world F θ a) +
            μ (world a) (F a ∩ {x | labelShare (μ (world a)) (obs (world a)) (F a) x < θ})) :=
        Finset.sum_le_sum (fun a _ => mul_le_mul' le_rfl (hsplit a))
      _ = (∑ a, weight (world a) * μ (world a) (originalShareSource μ obs world F θ a)) +
          (∑ a, weight (world a) * μ (world a)
            (F a ∩ {x | labelShare (μ (world a)) (obs (world a)) (F a) x < θ})) := by
        simp only [mul_add, Finset.sum_add_distrib]
      _ ≤ _ := add_le_add le_rfl hbad

end

end Submission.Lib.K4PotentialStripAtlas
