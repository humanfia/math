import Submission.Obl.k4_scalar_guarded_tangent_preparation.PaletteTruncation
import Submission.Obl.k4_scalar_guarded_tangent_preparation.EntropyWindow
import Submission.Obl.k4_matching_palette_likelihood.Telescope

namespace Submission.Obl.k4_scalar_guarded_tangent_preparation.PaletteTruncation

open Submission.Obl.k4_matching_palette_likelihood

noncomputable section

variable {α : Type*} [Fintype α]

/-- Retain a fine-history atom only when its velocity likelihood is
bounded against the unchanged palette of its original parent history. -/
def relativeRetained (p : α → ℝ) (parent fine Z : α → ℕ) (R : ℝ) (x : α) : ℝ := by
  classical
  exact if colorMass p fine Z (fine x) (Z x) ≤
    R * fiberMass p fine (fine x) * posterior p parent Z x then p x else 0

theorem relativeRetained_nonneg (p : α → ℝ) (parent fine Z : α → ℕ) (R : ℝ)
    (hp : ∀ x, 0 ≤ p x) (x : α) : 0 ≤ relativeRetained p parent fine Z R x := by
  classical
  unfold relativeRetained
  split_ifs
  · exact hp x
  · exact le_rfl

theorem relativeRetained_le (p : α → ℝ) (parent fine Z : α → ℕ) (R : ℝ)
    (hp : ∀ x, 0 ≤ p x) (x : α) : relativeRetained p parent fine Z R x ≤ p x := by
  classical
  unfold relativeRetained
  split_ifs <;> simp_all

/-- Joint caps refer to the old fine-state mass and the old parent
palette. No probability is recomputed after likelihood truncation. -/
theorem relativeRetained_joint_le (p : α → ℝ) (parent fine Z : α → ℕ) {R : ℝ}
    (hp : ∀ x, 0 ≤ p x) (hR : 0 ≤ R)
    (hnest : ∀ x y, fine x = fine y → parent x = parent y) (x₀ : α) (z : ℕ) :
    colorMass (relativeRetained p parent fine Z R) fine Z (fine x₀) z ≤
      R * fiberMass p fine (fine x₀) *
        (colorMass p parent Z (parent x₀) z / fiberMass p parent (parent x₀)) := by
  classical
  by_cases h : colorMass p fine Z (fine x₀) z ≤
      R * fiberMass p fine (fine x₀) *
        (colorMass p parent Z (parent x₀) z / fiberMass p parent (parent x₀))
  · exact (Finset.sum_le_sum (fun x _ => relativeRetained_le p parent fine Z R hp x)).trans h
  · have hzero : colorMass (relativeRetained p parent fine Z R) fine Z (fine x₀) z = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      obtain ⟨_, hEx, hZx⟩ := Finset.mem_filter.mp hx
      have hparent := hnest x x₀ hEx
      simp only [relativeRetained, posterior, hEx, hZx, hparent, ite_eq_right h]
    rw [hzero]
    exact mul_nonneg (mul_nonneg hR (fiberMass_nonneg p fine hp _))
      (div_nonneg (colorMass_nonneg p parent Z hp _ _) (fiberMass_nonneg p parent hp _))

theorem relative_removed_log_gain (p : α → ℝ) (parent fine Z : α → ℕ) {R : ℝ}
    (hp : ∀ x, 0 ≤ p x) (hR : 0 < R)
    (x : α) (hx : relativeRetained p parent fine Z R x < p x) :
    Real.log R < max 0 (Real.log (posterior p fine Z x / posterior p parent Z x)) := by
  classical
  have hpx : 0 < p x := lt_of_le_of_lt (relativeRetained_nonneg p parent fine Z R hp x) hx
  have hbad : R * fiberMass p fine (fine x) * posterior p parent Z x <
      colorMass p fine Z (fine x) (Z x) := by
    by_contra! hgood
    have hself : p x < p x := by simpa only [relativeRetained, ite_eq_left hgood] using hx
    exact lt_irrefl _ hself
  have hf : 0 < fiberMass p fine (fine x) := hpx.trans_le
    ((self_le_colorMass p fine Z hp x).trans (colorMass_le_fiberMass p fine Z hp _ _))
  have hq := posterior_pos p parent Z hp x hpx
  have hmul : R * posterior p parent Z x < posterior p fine Z x := by
    apply (lt_div_iff₀ hf).2
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hbad
  have hratio : R < posterior p fine Z x / posterior p parent Z x :=
    (lt_div_iff₀ hq).2 hmul
  exact (Real.log_lt_log hR hratio).trans_le (le_max_right _ _)

/-- The deletion budget uses the original parent-to-fine information
increment, averaged under the single fixed reference probability. -/
theorem relative_removed_mass_le_score (p : α → ℝ) (parent fine Z : α → ℕ) {R : ℝ}
    (hp : ∀ x, 0 ≤ p x) (hR : 1 < R) :
    (∑ x, (p x - relativeRetained p parent fine Z R x)) ≤
      (∑ x, p x * max 0 (Real.log
        (posterior p fine Z x / posterior p parent Z x))) / Real.log R := by
  classical
  have hlog : 0 < Real.log R := Real.log_pos hR
  have hpoint (x : α) :
      (p x - relativeRetained p parent fine Z R x) * Real.log R ≤
        p x * max 0 (Real.log (posterior p fine Z x / posterior p parent Z x)) := by
    by_cases hx : relativeRetained p parent fine Z R x = p x
    · rw [hx, sub_self, zero_mul]
      exact mul_nonneg (hp x) (le_max_left _ _)
    · have hlt := lt_of_le_of_ne (relativeRetained_le p parent fine Z R hp x) hx
      have hzero : relativeRetained p parent fine Z R x = 0 := by
        by_cases h : colorMass p fine Z (fine x) (Z x) ≤
            R * fiberMass p fine (fine x) * posterior p parent Z x
        · exact False.elim (hx (by simp only [relativeRetained, ite_eq_left h]))
        · simp only [relativeRetained, ite_eq_right h]
      rw [hzero, sub_zero]
      exact mul_le_mul_of_nonneg_left
        (relative_removed_log_gain p parent fine Z hp (by linarith) x hlt).le (hp x)
  apply (le_div_iff₀ hlog).2
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum (fun x _ => hpoint x)

theorem relative_removed_mass_le (p : α → ℝ) (parent fine Z : α → ℕ) {R : ℝ}
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (hR : 1 < R)
    (hnest : ∀ x y, fine x = fine y → parent x = parent y) :
    (∑ x, (p x - relativeRetained p parent fine Z R x)) ≤
      (entropy p parent Z - entropy p fine Z + 1) / Real.log R := by
  apply (relative_removed_mass_le_score p parent fine Z hp hR).trans
  exact div_le_div_of_nonneg_right (positive_log_window_le p parent fine Z hp hp1 hnest)
    (Real.log_pos hR).le

/-- Select a low-information window before restriction, keeping the
original palette in each parent. The deleted mass is charged globally
under the original reference probability, without reweighting parents. -/
theorem exists_low_loss_window
    (n L C M : ℕ) (p : Fin n → ℝ) (F : ℕ → Fin n → ℕ) (Z : Fin n → ℕ)
    (hL : 0 < L) (hC : 1 ≤ C) (hM : 1 ≤ M)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hnest : ∀ k x y, F (k + 1) x = F (k + 1) y → F k x = F k y)
    (hsupp : ∀ x, ((Finset.univ.filter
      (fun y => 0 < p y ∧ F 0 y = F 0 x)).image Z).card ≤ M)
    {R : ℝ} (hR : 1 < R) :
    ∃ a : ℕ, a < L ∧
      (∑ x, (p x - relativeRetained p (F a) (F (a + C)) Z R x)) ≤
        ((C : ℝ) * Real.log (M : ℝ) / (L : ℝ) + 1) / Real.log R ∧
      ∀ (x₀ : Fin n) (z : ℕ),
        colorMass (relativeRetained p (F a) (F (a + C)) Z R) (F (a + C)) Z
          (F (a + C) x₀) z ≤
        R * fiberMass p (F (a + C)) (F (a + C) x₀) *
          (colorMass p (F a) Z (F a x₀) z / fiberMass p (F a) (F a x₀)) := by
  obtain ⟨a, ha, hscore⟩ := exists_low_information_window n L C M p F Z
    hL hC hM hp hp1 hnest hsupp
  refine ⟨a, ha, ?_, ?_⟩
  · exact (relative_removed_mass_le_score p (F a) (F (a + C)) Z hp hR).trans
      (div_le_div_of_nonneg_right hscore (Real.log_pos hR).le)
  · exact relativeRetained_joint_le p (F a) (F (a + C)) Z hp (by linarith)
      (fun x y hxy => nested_record F hnest a (a + C) (Nat.le_add_right a C) x y hxy)

end

end Submission.Obl.k4_scalar_guarded_tangent_preparation.PaletteTruncation
