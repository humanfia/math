import Submission.Obl.br3_isotropic_uniform_rate_gap.ObsEntropy

-- Adapted from this tree's obligation o054 (`br3_unit_shape_cap_transport`), branch x0202,
-- file `Submission/Obl/br3_unit_shape_cap_transport/Counting.lean` (session x0202, own work on
-- Mathlib and the accepted lib only); renamed into this obligation's namespace.


/-!
# Elementary projection counts (Section 5 of the paper)

Shearer's inequality for three observations and the discrete Loomis--Whitney
inequality `|Y|^2 ≤ |π₁₂ Y| |π₁₃ Y| |π₂₃ Y|`, proved with the finite entropy
calculus.
-/

namespace Submission.Obl.br3_isotropic_uniform_rate_gap

namespace Obs

open Finset Submission.Lib.BR3Transport

variable {Ω : Type*} [Fintype Ω]

/-- Shearer's inequality for three observations. -/
theorem shearer3 {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    2 * ent P (fun ω => (X ω, Y ω, Z ω)) ≤
      ent P (fun ω => (X ω, Y ω)) + ent P (fun ω => (X ω, Z ω)) +
        ent P (fun ω => (Y ω, Z ω)) := by
  have h1 := condMutInf_nonneg hP hP1 X Y Z
  unfold condMutInf at h1
  have h2 := ent_pair_le hP hP1 (fun ω => (X ω, Y ω)) Z
  have e : ent P (fun ω => ((X ω, Y ω), Z ω)) = ent P (fun ω => (X ω, Y ω, Z ω)) :=
    ent_congr P _ _ fun _ _ => by simp only [Prod.mk.injEq, and_assoc]
  rw [e] at h2
  linarith

/-- The entropy of an injective observation under the uniform law. -/
theorem ent_uniform_injective [Nonempty Ω] {α : Type*} [DecidableEq α] (X : Ω → α)
    (hX : Function.Injective X) :
    ent (fun _ : Ω => (1 : ℝ) / Fintype.card Ω) X = Real.log (Fintype.card Ω) := by
  have hcard : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  have hfib : ∀ ω, fiberMass (fun _ : Ω => (1 : ℝ) / Fintype.card Ω) X (X ω) =
      1 / Fintype.card Ω := by
    intro ω
    unfold fiberMass
    rw [sum_eq_single ω]
    · simp
    · intro b _ hb
      simp [hX.ne hb]
    · simp
  unfold ent
  have hterm : ∀ ω, (1 : ℝ) / Fintype.card Ω *
      -Real.log (fiberMass (fun _ : Ω => (1 : ℝ) / Fintype.card Ω) X (X ω)) =
        1 / Fintype.card Ω * Real.log (Fintype.card Ω) := by
    intro ω
    rw [hfib ω, one_div, Real.log_inv, neg_neg]
  rw [sum_congr rfl fun ω _ => hterm ω, sum_const, card_univ, nsmul_eq_mul]
  field_simp

theorem image_univ_subtype {ι δ : Type*} [DecidableEq δ] (S : Finset ι) (f : ι → δ) :
    ((univ : Finset S).image fun ω => f ω.1) = S.image f := by
  ext d
  simp only [mem_image, mem_univ, true_and, Subtype.exists]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩

/-- The discrete Loomis--Whitney inequality. -/
theorem loomis_whitney {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (S : Finset (α × β × γ)) :
    ((S.card : ℝ)) ^ 2 ≤
      ((S.image fun v => (v.1, v.2.1)).card : ℝ) *
        ((S.image fun v => (v.1, v.2.2)).card : ℝ) *
          ((S.image fun v => v.2).card : ℝ) := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp [hS]
  have : Nonempty S := ⟨⟨hS.choose, hS.choose_spec⟩⟩
  set P : S → ℝ := fun _ => (1 : ℝ) / Fintype.card S with hPdef
  have hcard : (0 : ℝ) < Fintype.card S := Nat.cast_pos.mpr Fintype.card_pos
  have hP : ∀ ω, 0 ≤ P ω := fun _ => by positivity
  have hP1 : ∑ ω, P ω = 1 := by
    simp only [hPdef, sum_const, card_univ, nsmul_eq_mul]
    field_simp
  let X : S → α := fun v => v.1.1
  let Y : S → β := fun v => v.1.2.1
  let Z : S → γ := fun v => v.1.2.2
  have hsh := shearer3 hP hP1 X Y Z
  have hfull : ent P (fun ω => (X ω, Y ω, Z ω)) = Real.log (S.card) := by
    have := ent_uniform_injective (Ω := S) (fun ω => (X ω, Y ω, Z ω)) (by
      intro a b hab
      apply Subtype.ext
      simpa [X, Y, Z] using hab)
    rw [this, Fintype.card_coe]
  have b12 := ent_le_log_card hP hP1 (fun ω => (X ω, Y ω))
  have b13 := ent_le_log_card hP hP1 (fun ω => (X ω, Z ω))
  have b23 := ent_le_log_card hP hP1 (fun ω => (Y ω, Z ω))
  rw [image_univ_subtype S (fun v => (v.1, v.2.1))] at b12
  rw [image_univ_subtype S (fun v => (v.1, v.2.2))] at b13
  rw [image_univ_subtype S (fun v => (v.2.1, v.2.2))] at b23
  have e23 : (S.image fun v : α × β × γ => (v.2.1, v.2.2)) = S.image fun v => v.2 := rfl
  rw [e23] at b23
  have p12 : (0 : ℝ) < (S.image fun v => (v.1, v.2.1)).card := by
    exact_mod_cast (hS.image _).card_pos
  have p13 : (0 : ℝ) < (S.image fun v => (v.1, v.2.2)).card := by
    exact_mod_cast (hS.image _).card_pos
  have p23 : (0 : ℝ) < (S.image fun v => v.2).card := by
    exact_mod_cast (hS.image _).card_pos
  have hlog : 2 * Real.log (S.card) ≤ Real.log (((S.image fun v => (v.1, v.2.1)).card : ℝ) *
      ((S.image fun v => (v.1, v.2.2)).card : ℝ) * ((S.image fun v => v.2).card : ℝ)) := by
    rw [Real.log_mul (mul_pos p12 p13).ne' p23.ne', Real.log_mul p12.ne' p13.ne']
    linarith
  rw [← Real.log_rpow (by exact_mod_cast hS.card_pos), Real.rpow_two] at hlog
  have hSpos : (0 : ℝ) < (S.card : ℝ) ^ 2 := by
    have : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
    positivity
  exact (Real.log_le_log_iff hSpos
    (mul_pos (mul_pos p12 p13) p23)).mp hlog

end Obs

end Submission.Obl.br3_isotropic_uniform_rate_gap
