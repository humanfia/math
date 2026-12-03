import Submission.Obl.br3_isotropic_grid_projections.Bounds

set_option linter.unusedVariables false

noncomputable section

namespace Submission.Obl.br3_isotropic_grid_projections

open Finset

/-- Coordinate deletion on an integer triple. -/
def eraseCoord (j : Fin 3) (x : Fin 3 → ℤ) : Fin 2 → ℤ :=
  fun k => x (j.succAbove k)

/-- The triple-product formulation of discrete Loomis--Whitney implies its coordinate form. -/
theorem loomis_whitney_coords
    (LW : ∀ S : Finset (ℤ × ℤ × ℤ),
      (S.card : ℝ) ^ 2 ≤
        ((S.image (fun p => (p.1, p.2.1))).card : ℝ) *
        ((S.image (fun p => (p.1, p.2.2))).card : ℝ) *
        ((S.image (fun p => p.2)).card : ℝ))
    (Y : Finset (Fin 3 → ℤ)) :
    (Y.card : ℝ) ^ 2 ≤ ∏ j : Fin 3, ((Y.image (eraseCoord j)).card : ℝ) := by
  classical
  let T : Finset (ℤ × ℤ × ℤ) := Y.image (fun x => (x 0, x 1, x 2))
  have hinj : Function.Injective (fun x : Fin 3 → ℤ => (x 0, x 1, x 2)) := by
    intro a b hab
    funext i
    fin_cases i
    · exact congrArg (fun p : ℤ × ℤ × ℤ => p.1) hab
    · exact congrArg (fun p : ℤ × ℤ × ℤ => p.2.1) hab
    · exact congrArg (fun p : ℤ × ℤ × ℤ => p.2.2) hab
  have hT : T.card = Y.card := card_image_of_injective _ hinj
  have h01 : T.image (fun p => (p.1, p.2.1)) =
      (Y.image (eraseCoord 2)).image (fun x => (x 0, x 1)) := by
    simp only [T, image_image]
    rfl
  have h02 : T.image (fun p => (p.1, p.2.2)) =
      (Y.image (eraseCoord 1)).image (fun x => (x 0, x 1)) := by
    simp only [T, image_image]
    rfl
  have h12 : T.image (fun p => p.2) =
      (Y.image (eraseCoord 0)).image (fun x => (x 0, x 1)) := by
    simp only [T, image_image]
    rfl
  have hc (j : Fin 3) :
      (((Y.image (eraseCoord j)).image (fun x => (x 0, x 1))).card : ℝ) ≤
        ((Y.image (eraseCoord j)).card : ℝ) := by
    exact_mod_cast card_image_le
  calc
    (Y.card : ℝ) ^ 2 = (T.card : ℝ) ^ 2 := by rw [hT]
    _ ≤ ((T.image (fun p => (p.1, p.2.1))).card : ℝ) *
        ((T.image (fun p => (p.1, p.2.2))).card : ℝ) *
        ((T.image (fun p => p.2)).card : ℝ) := LW T
    _ ≤ ((Y.image (eraseCoord 2)).card : ℝ) *
        ((Y.image (eraseCoord 1)).card : ℝ) *
        ((Y.image (eraseCoord 0)).card : ℝ) := by
      rw [h01, h02, h12]
      exact mul_le_mul (mul_le_mul (hc 2) (hc 1) (by positivity) (by positivity))
        (hc 0) (by positivity) (by positivity)
    _ = ∏ j : Fin 3, ((Y.image (eraseCoord j)).card : ℝ) := by
      simp [Fin.prod_univ_succ]
      ring

/-- The quantitative geometry and discrete Loomis--Whitney give the d=2 bound. -/
theorem d2_bound_of_loomis_whitney
    (LW : ∀ S : Finset (ℤ × ℤ × ℤ),
      (S.card : ℝ) ^ 2 ≤
        ((S.image (fun p => (p.1, p.2.1))).card : ℝ) *
        ((S.image (fun p => (p.1, p.2.2))).card : ℝ) *
        ((S.image (fun p => p.2)).card : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : Fin 3 → Fin 2 → ℝ,
      (∀ j k, |v j k| ≤ 2) → ∀ D : ℝ, 0 < D →
      D ≤ |Matrix.det (fun i j : Fin 3 => Fin.cases (1 : ℝ) (fun k => v j k) i)| →
      ∀ E : Finset (Fin 3 → ℤ), (E.card : ℝ) ^ 2 ≤ C / D ^ 6 *
      ∏ j : Fin 3, ((E.image (fun x => fun k : Fin 2 =>
        ⌊(x k.succ : ℝ) - v j k * (x 0 : ℝ)⌋)).card : ℝ) := by
  classical
  refine ⟨(84 : ℝ) ^ 6 * 441 ^ 3, by positivity, ?_⟩
  intro v hv D hD hdet E
  have hdet' : D ≤ |directionDet v| := by rwa [directionDet_eq]
  have hE := card_le_adjugate_image v hv hD hdet' E
  have hLW := loomis_whitney_coords LW (E.image (adjGrid v))
  have hproj (j : Fin 3) :
      (E.image (adjGrid v)).image (eraseCoord j) = E.image (deletedGrid v j) := by
    rw [image_image]
    rfl
  simp only [hproj] at hLW
  have hprod : (∏ j : Fin 3, ((E.image (deletedGrid v j)).card : ℝ)) ≤
      441 ^ 3 * ∏ j : Fin 3, ((E.image (interceptGrid v j)).card : ℝ) := by
    calc
      _ ≤ ∏ j : Fin 3, 441 * ((E.image (interceptGrid v j)).card : ℝ) := by
        apply prod_le_prod₀
        · intro j hj
          positivity
        · intro j hj
          exact deletedGrid_image_card v hv j E
      _ = _ := by rw [prod_mul_distrib]; simp
  change (E.card : ℝ) ^ 2 ≤ (84 ^ 6 * 441 ^ 3) / D ^ 6 *
    ∏ j : Fin 3, ((E.image (interceptGrid v j)).card : ℝ)
  calc
    (E.card : ℝ) ^ 2 ≤ ((84 / D) ^ 3 * (E.image (adjGrid v)).card) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hE 2
    _ = (84 / D) ^ 6 * ((E.image (adjGrid v)).card : ℝ) ^ 2 := by ring
    _ ≤ (84 / D) ^ 6 *
        (441 ^ 3 * ∏ j : Fin 3, ((E.image (interceptGrid v j)).card : ℝ)) :=
      mul_le_mul_of_nonneg_left (hLW.trans hprod) (by positivity)
    _ = _ := by rw [div_pow]; ring

end Submission.Obl.br3_isotropic_grid_projections
