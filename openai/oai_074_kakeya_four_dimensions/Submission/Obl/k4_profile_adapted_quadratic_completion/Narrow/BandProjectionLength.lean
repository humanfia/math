import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.PlaneProjectionLength
import Submission.Lib.K4PolynomialPotential.Coordinate

/-!
The literal two-band/relative-Jacobian projection estimate. Its five sign
tests are manufactured from the two actual polynomials and the numerical
cutoffs, so no bounded-format representation is left for the caller.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow

open MeasureTheory Set MvPolynomial

noncomputable section

def bandPlaneRegion (Q R : MvPolynomial (Fin 3) ℝ)
    (eQ eR U V G x w : ℝ) : Prop :=
  |eval ![x, w, 0] Q| ≤ eQ ∧ |eval ![x, w, 0] R| ≤ eR ∧
  |eval ![x, w, 0] (pderiv 1 Q)| ≤ U ∧
  |eval ![x, w, 0] (pderiv 1 R)| ≤ V ∧
  G ≤ |eval ![x, w, 0] (relativePlaneJacobian Q R)|

def bandSquareTests (Q R : MvPolynomial (Fin 3) ℝ) (eQ eR U V G : ℝ) :
    Fin 5 → MvPolynomial (Fin 3) ℝ :=
  ![Q ^ 2 - C (eQ ^ 2), R ^ 2 - C (eR ^ 2),
    (pderiv 1 Q) ^ 2 - C (U ^ 2), (pderiv 1 R) ^ 2 - C (V ^ 2),
    (relativePlaneJacobian Q R) ^ 2 - C (G ^ 2)]

def bandSquareSigns : Set (Fin 5 → SignType) :=
  {σ | σ 0 ≤ 0 ∧ σ 1 ≤ 0 ∧ σ 2 ≤ 0 ∧ σ 3 ≤ 0 ∧ 0 ≤ σ 4}

theorem bandSquareTests_degree (D : ℕ) (Q R : MvPolynomial (Fin 3) ℝ)
    (hQ : Q.totalDegree ≤ D) (hR : R.totalDegree ≤ D) (eQ eR U V G : ℝ)
    (i : Fin 5) : (bandSquareTests Q R eQ eR U V G i).totalDegree ≤ 4 * D := by
  have hpQ (i : Fin 3) : (pderiv i Q).totalDegree ≤ D :=
    (Submission.Lib.K4PolynomialPotential.totalDegree_pderiv_le _ _).trans
      ((Nat.sub_le _ _).trans hQ)
  have hpR (i : Fin 3) : (pderiv i R).totalDegree ≤ D :=
    (Submission.Lib.K4PolynomialPotential.totalDegree_pderiv_le _ _).trans
      ((Nat.sub_le _ _).trans hR)
  have hJ : (relativePlaneJacobian Q R).totalDegree ≤ 2 * D := by
    apply (totalDegree_sub _ _).trans
    apply max_le
    · exact (totalDegree_mul _ _).trans (by have := hpQ 1; have := hpR 0; omega)
    · exact (totalDegree_mul _ _).trans (by have := hpR 1; have := hpQ 0; omega)
  have hsq (F : MvPolynomial (Fin 3) ℝ) (hF : F.totalDegree ≤ 2 * D) (c : ℝ) :
      (F ^ 2 - C c).totalDegree ≤ 4 * D := by
    apply (totalDegree_sub _ _).trans
    apply max_le
    · exact (totalDegree_pow _ _).trans (by omega)
    · simp
  fin_cases i <;> dsimp only [bandSquareTests, Matrix.cons_val_zero, Matrix.cons_val_succ]
  · exact hsq Q (by omega) _
  · exact hsq R (by omega) _
  · exact hsq (pderiv 1 Q) (by have := hpQ 1; omega) _
  · exact hsq (pderiv 1 R) (by have := hpR 1; omega) _
  · exact hsq _ hJ _

theorem planeSignRelation_bandSquareTests (Q R : MvPolynomial (Fin 3) ℝ)
    (eQ eR U V G : ℝ) (heQ : 0 ≤ eQ) (heR : 0 ≤ eR)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hG : 0 ≤ G) (x w : ℝ) :
    planeSignRelation (bandSquareTests Q R eQ eR U V G) bandSquareSigns x w ↔
      bandPlaneRegion Q R eQ eR U V G x w := by
  have hlo (a b : ℝ) (hb : 0 ≤ b) : a ^ 2 - b ^ 2 ≤ 0 ↔ |a| ≤ b := by
    rw [sub_nonpos, ← sq_abs a]
    exact sq_le_sq₀ (abs_nonneg a) hb
  have hhi (a b : ℝ) (hb : 0 ≤ b) : 0 ≤ a ^ 2 - b ^ 2 ↔ b ≤ |a| := by
    rw [sub_nonneg, ← sq_abs a]
    exact sq_le_sq₀ hb (abs_nonneg a)
  change (SignType.sign (eval ![x, w, 0] (Q ^ 2 - C (eQ ^ 2))) ≤ 0 ∧
    SignType.sign (eval ![x, w, 0] (R ^ 2 - C (eR ^ 2))) ≤ 0 ∧
    SignType.sign (eval ![x, w, 0] ((pderiv 1 Q) ^ 2 - C (U ^ 2))) ≤ 0 ∧
    SignType.sign (eval ![x, w, 0] ((pderiv 1 R) ^ 2 - C (V ^ 2))) ≤ 0 ∧
    0 ≤ SignType.sign (eval ![x, w, 0] ((relativePlaneJacobian Q R) ^ 2 - C (G ^ 2)))) ↔ _
  simp only [eval_sub, eval_pow, eval_C,
    sign_nonpos_iff, sign_nonneg_iff]
  exact and_congr (hlo _ _ heQ) (and_congr (hlo _ _ heR)
    (and_congr (hlo _ _ hU) (and_congr (hlo _ _ hV) (hhi _ _ hG))))

/-- A coefficient-uniform inverse-tilt length bound for the ACTUAL
projection of two polynomial bands with a relative Jacobian cutoff. -/
theorem uniform_band_projection_length (D : ℕ) :
    ∃ M : ℕ, 0 < M ∧
      ∀ Q R : MvPolynomial (Fin 3) ℝ,
      Q.totalDegree ≤ D → R.totalDegree ≤ D →
      ∀ eQ eR U V G : ℝ, 0 ≤ eQ → 0 ≤ eR → 0 ≤ U → 0 ≤ V → 0 ≤ G →
      ENNReal.ofReal G * volume {x : ℝ | ∃ w, bandPlaneRegion Q R eQ eR U V G x w} ≤
        ENNReal.ofReal U * ((M : ENNReal) * ENNReal.ofReal (2 * eR)) +
        ENNReal.ofReal V * ((M : ENNReal) * ENNReal.ofReal (2 * eQ)) := by
  obtain ⟨M, hM, hbound⟩ := uniform_plane_projection_length 5 (4 * D) D
  refine ⟨M, hM, ?_⟩
  intro Q R hQ hR eQ eR U V G heQ heR hU hV hG
  have h := hbound (bandSquareTests Q R eQ eR U V G) bandSquareSigns Q R
    (bandSquareTests_degree D Q R hQ hR eQ eR U V G) hQ hR eQ eR U V G hU hV
    (fun x w hx => (planeSignRelation_bandSquareTests Q R eQ eR U V G
      heQ heR hU hV hG x w).mp hx)
  simpa only [planeSignRelation_bandSquareTests Q R eQ eR U V G heQ heR hU hV hG] using h

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
