import Submission.Obl.Clifford__trialGrowth.Repair.Partial

/-! ## Summing estimates on derivatives -/
open Set
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__trialGrowth.Repair

structure Estimate (i j : ℕ) (M : ℝ) (f : Pt → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  bound : ∀ p ∈ unitSq, |part i j f p| ≤ M

namespace Estimate

variable {i j : ℕ} {M N : ℝ} {f g : Pt → ℝ}

theorem mono (h : Estimate i j M f) (ha : M ≤ N) : Estimate i j N f :=
  ⟨h.smooth,fun p hp => (h.bound p hp).trans ha⟩

theorem congr (h : Estimate i j M f) (hg : ContDiff ℝ ∞ g)
    (he : EqOn f g unitSq) : Estimate i j M g :=
  ⟨hg,fun p hp => by rw [← part_eq h.smooth hg he i j hp]; exact h.bound p hp⟩

theorem replace (h : Estimate i j M f) (he : ∀ p, f p = g p) : Estimate i j M g :=
  funext he ▸ h

theorem add (h : Estimate i j M f) (k : Estimate i j N g) :
    Estimate i j (M+N) (f+g) := by
  refine ⟨h.smooth.add k.smooth,fun p hp => ?_⟩
  have e := part_perturb h.smooth k.smooth 1 i j
  simp only [one_smul] at e
  rw [e,Pi.add_apply]
  exact (abs_add_le _ _).trans (add_le_add (h.bound p hp) (k.bound p hp))

theorem zero : Estimate i j 0 (fun _ => 0) := by
  have hs : ContDiff ℝ ∞ (0 : Pt → ℝ) := contDiff_const
  have e := part_perturb hs hs 1 i j
  simp only [one_smul,zero_add] at e
  change Estimate i j 0 (0 : Pt → ℝ)
  have hz : part i j 0 = 0 := add_left_cancel (e.symm.trans (add_zero _).symm)
  exact ⟨hs,fun p _ => by simp [hz]⟩

theorem sum {α : Type} (S : Finset α) (f : α → Pt → ℝ) (A : α → ℝ)
    (h : ∀ a ∈ S, Estimate i j (A a) (f a)) :
    Estimate i j (∑ a ∈ S, A a) (fun p => ∑ a ∈ S, f a p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (zero (i := i) (j := j))
  | @insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).add (ih (fun b hb => h b (Finset.mem_insert_of_mem hb)))

theorem basisTerm (w : ℝ) (n m : ℕ) :
    Estimate i j (|w| * (2*(n:ℝ)^2)^i * (2*(m:ℝ)^2)^j) (term w n m) := by
  refine ⟨term_smooth _ _ _,fun p hp => ?_⟩
  rw [part_term]
  simp only [abs_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (basis_le i n hp.1) (abs_nonneg _))
    (basis_le j m hp.2) (abs_nonneg _) (by positivity)

end Estimate

end Submission.Obl.Clifford__trialGrowth.Repair
