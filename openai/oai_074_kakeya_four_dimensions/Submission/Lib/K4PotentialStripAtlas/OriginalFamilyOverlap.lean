/- Adapted from: here:o267
   Session x0945, commit83b193ae, Submission/Obl/k4_original_potential_reference_completion/OriginalFamilyOverlap.lean.
   Original-law source/state export; earlier provenance retained below. -/
import Submission.Lib.K4PotentialStripAtlas.Basic
import Submission.Lib.K4AngularCharge.LevelMass

namespace Submission.Lib.K4PotentialStripAtlas
open Submission.Lib.K4PotentialPlaneMenus

open Set MeasureTheory Submission.Lib.K4AngularCharge
open scoped BigOperators ENNReal

/-- Terminal lists bound the complete original weighted charge of any
world-wise exceptional sets, with no factor for the number of charts. -/
theorem original_family_overlap {Ω O α : Type*} [MeasurableSpace Ω] [Fintype α]
    {W : ℕ} (μ : Fin W → Measure Ω) (weight : Fin W → ENNReal)
    (obs : Fin W → Ω → O) (world : α → Fin W)
    (F : α → Set Ω) (hF : ∀ a, MeasurableSet (F a))
    (lst : Fin W → O → Finset α)
    (hknown : ∀ a x, x ∈ F a → a ∈ lst (world a) (obs (world a) x))
    (K : ℕ) (hK : ∀ w o, (lst w o).card ≤ K)
    (X : Fin W → Set Ω) (hX : ∀ w, MeasurableSet (X w)) :
    (∑ a, weight (world a) * μ (world a) (F a ∩ X (world a))) ≤
      (K : ENNReal) * ∑ w, weight w * μ w (X w) := by
  classical
  let Fw (w : Fin W) (a : α) : Set Ω := if world a = w then F a else ∅
  have hFw (w : Fin W) (a : α) : MeasurableSet (Fw w a) := by
    dsimp [Fw]
    split_ifs <;> simp_all
  have hw (w : Fin W) : (∑ a, μ w (Fw w a ∩ X w)) ≤ (K : ENNReal) * μ w (X w) := by
    apply sum_measure_inter_le_of_lists (μ w) (obs w) (Fw w) (hFw w) (lst w) ?_ K (hK w) (hX w)
    intro a x hx
    by_cases he : world a = w
    · simp only [Fw, ite_eq_left he] at hx
      simpa only [he] using hknown a x hx
    · simp only [Fw, ite_eq_right he, mem_empty_iff_false] at hx
  have heq :
      (∑ a, weight (world a) * μ (world a) (F a ∩ X (world a))) =
      ∑ w, weight w * ∑ a, μ w (Fw w a ∩ X w) := by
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
    _ ≤ ∑ w, weight w * ((K : ENNReal) * μ w (X w)) :=
      Finset.sum_le_sum (fun w _ => mul_le_mul' le_rfl (hw w))
    _ = _ := by simp only [mul_left_comm (weight _) (K : ENNReal), Finset.mul_sum]

end Submission.Lib.K4PotentialStripAtlas
