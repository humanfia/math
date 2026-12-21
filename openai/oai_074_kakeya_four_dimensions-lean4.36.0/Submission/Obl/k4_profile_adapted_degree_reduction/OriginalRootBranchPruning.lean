import Submission.Obl.k4_profile_adapted_degree_reduction.CoarseQueryPruning
import Submission.Obl.k4_clean_cover_graph_atlas.EntryBudgets
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.SignedReferenceFloors

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

noncomputable section

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {κ : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {f : ℝ → ℝ} {κ₁ δ₀ σ : ℝ} {Mp Dp : ℕ}
    {par : Fin C → Fin C} {c u : Fin C → P2}
    {Q : Fin C → Matrix (Fin 2) (Fin 2) ℝ}
    {lst : ℕ → Fin W → Ob → Finset (Fin C)}

/-- Prune light ORIGINAL root branches before selecting any intercept
window. Every branch touched by a surviving point has a genuine floor
against the unchanged FULL original packet reference. The total bill is
only twice the threshold, independently of the number of packets. -/
theorem original_root_branch_reference_cut
    (hpath : Ψ Nk L W ω ν E B f κ₁ m s δ₀ Mp Dp σ r T nw κ C
      lev par γ j c u Q R A F lst)
    (hprob : ∀ w, IsProbabilityMeasure (ν w))
    (hω : ∀ w, 0 ≤ ω w) (hωsum : ∑ w,ω w = 1)
    (iFine : ℕ) (threshold : ENNReal) :
    ∃ bad : Fin W → Set Ev, (∀ w, MeasurableSet (bad w)) ∧
      (∑ w,ENNReal.ofReal (ω w)*originalLaw ν E w (bad w)) ≤ 2*threshold ∧
      ∀ b : Fin C, lev b = iFine → ∀ sign : Bool, ∀ p ∈ F b ∩ originalSignBranch (R b) sign,
        p ∉ bad (γ b) → threshold*(ENNReal.ofReal (((2 : ℝ)^T iFine)⁻¹)*ν (γ b) (A b)) ≤
          originalLaw ν E (γ b) (F b ∩ originalSignBranch (R b) sign) := by
  classical
  let J := {b : Fin C // lev b = iFine}
  let world (z : J × Bool) := γ z.1.val
  let Branch (z : J × Bool) := F z.1.val ∩ originalSignBranch (R z.1.val) z.2
  let reference (b : J) := ENNReal.ofReal (((2 : ℝ)^T iFine)⁻¹)*ν (γ b.val) (A b.val)
  let μ := originalLaw ν E
  let omitted (z : J × Bool) := if μ (world z) (Branch z) < reference z.1*threshold then Branch z else ∅
  have hBranch z : MeasurableSet (Branch z) :=
    ((hpath.2.2.2.2.2.2.2 z.1.val).2.2.2.2.2.2.2.2.2.1).inter
      (measurableSet_originalSignBranch _ _)
  have hOm z : MeasurableSet (omitted z) := by
    dsimp only [omitted]
    split_ifs
    · exact hBranch z
    · exact MeasurableSet.empty
  have hbudget : (∑ b : J,ENNReal.ofReal (ω (γ b.val))*reference b) ≤ 1 := by
    apply Submission.Obl.k4_clean_cover_graph_atlas.normalized_level_assignment_budget
      lev j γ A ν ω hprob hω hωsum
    · intro b hb
      simpa only [hb] using (hpath.2.2.2.2.2.2.2 b).2.1
    · intro b _
      exact (hpath.2.2.2.2.2.2.2 b).2.2.2.2.2.2.2.2.1
    · intro b b' hb hb' hne hw hj
      exact hpath.2.2.2.2.2.2.1 b b' hne (hb.trans hb'.symm) hw hj
  have hlight z : μ (world z) (omitted z) ≤ reference z.1*threshold := by
    dsimp only [omitted]
    split_ifs with h
    · exact h.le
    · simp
  let bad := worldOmission world omitted
  have hloss : (∑ w,ENNReal.ofReal (ω w)*μ w (bad w)) ≤ 2*threshold := by
    calc
      _ ≤ ∑ z : J × Bool,ENNReal.ofReal (ω (world z))*μ (world z) (omitted z) :=
        worldOmission_mass μ (fun w => ENNReal.ofReal (ω w)) world omitted
      _ ≤ ∑ z : J × Bool,ENNReal.ofReal (ω (world z))*(reference z.1*threshold) :=
        Finset.sum_le_sum (fun z _ => mul_le_mul' le_rfl (hlight z))
      _ = (2*threshold)*(∑ b : J,ENNReal.ofReal (ω (γ b.val))*reference b) := by
        rw [Fintype.sum_prod_type]
        simp only [world,Finset.sum_const,Finset.card_univ,Fintype.card_bool,nsmul_eq_mul]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        ring
      _ ≤ (2*threshold)*1 := mul_le_mul' le_rfl hbudget
      _ = _ := mul_one _
  refine ⟨bad,worldOmission_measurable world omitted hOm,hloss,?_⟩
  intro b hb sign p hp hnot
  by_contra hn
  have hlt : μ (γ b) (F b ∩ originalSignBranch (R b) sign) <
      reference (⟨b,hb⟩ : J)*threshold := by
    simpa only [reference,mul_comm] using lt_of_not_ge hn
  apply hnot
  refine ⟨((⟨b,hb⟩ : J),sign),rfl,?_⟩
  change p ∈ if μ (γ b) (F b ∩ originalSignBranch (R b) sign) <
    reference (⟨b,hb⟩ : J)*threshold then F b ∩ originalSignBranch (R b) sign else ∅
  rw [ite_eq_left hlt]
  exact hp

end
end Submission.Obl.k4_profile_adapted_degree_reduction
