/- Adapted from: here:o267
   Session x0945, commit 0ec669f1, Submission/Obl/k4_original_potential_reference_completion/PlaneTailTransport.lean.
   General library export; earlier provenance comments are retained below. -/
import Submission.Lib.K4PotentialPlaneMenus.Basic
import Submission.Lib.K4PotentialPlaneMenus.PlaneRestriction
import Submission.Lib.K4PolynomialRemezThree.PolynomialNorm

namespace Submission.Lib.K4PotentialPlaneMenus.PlaneTailTransport

open MvPolynomial Set
open scoped BigOperators

noncomputable section

def lowQuadraticPart {σ : Type*} (P : MvPolynomial σ ℝ) : MvPolynomial σ ℝ :=
  ∑ k ∈ Finset.range 3, homogeneousComponent k P

def higherPart {σ : Type*} (P : MvPolynomial σ ℝ) : MvPolynomial σ ℝ :=
  P - lowQuadraticPart P

theorem lowQuadraticPart_degree {σ : Type*} (P : MvPolynomial σ ℝ) :
    (lowQuadraticPart P).totalDegree ≤ 2 := by
  apply totalDegree_finsetSum_le
  intro k hk
  exact (homogeneousComponent_isHomogeneous k P).totalDegree_le.trans
    (by have hh := Finset.mem_range.mp hk; omega)

theorem lowQuadraticPart_coeff {σ : Type*} (P : MvPolynomial σ ℝ) (m : σ →₀ ℕ) :
    (lowQuadraticPart P).coeff m = if m.degree ≤ 2 then P.coeff m else 0 := by
  simp only [lowQuadraticPart, coeff_sum, coeff_homogeneousComponent,
    Finset.sum_ite_eq, Finset.mem_range]
  by_cases h : m.degree ≤ 2
  · simp only [if_pos h, if_pos (show m.degree < 3 by omega)]
  · simp only [if_neg h, if_neg (show ¬m.degree < 3 by omega)]

theorem higherPart_coeff {σ : Type*} (P : MvPolynomial σ ℝ) (m : σ →₀ ℕ) :
    (higherPart P).coeff m = if 3 ≤ m.degree then P.coeff m else 0 := by
  change P.coeff m - (lowQuadraticPart P).coeff m = _
  rw [lowQuadraticPart_coeff]
  by_cases h : 3 ≤ m.degree
  · simp [h, show ¬m.degree ≤ 2 by omega]
  · simp [h, show m.degree ≤ 2 by omega]

def rowShift (s : ℝ) (P : MvPolynomial (Fin 2) ℝ) : MvPolynomial (Fin 2) ℝ :=
  bind₁ ![X 0 + C s, X 1] P

theorem rowShift_degree (s : ℝ) (P : MvPolynomial (Fin 2) ℝ) :
    (rowShift s P).totalDegree ≤ P.totalDegree := by
  apply Submission.Lib.K4PotentialPlaneMenus.totalDegree_bind_affine
  intro i
  fin_cases i
  · exact (totalDegree_add _ _).trans (by simp)
  · simp

theorem eval_rowShift (s : ℝ) (P : MvPolynomial (Fin 2) ℝ) (z : Fin 2 → ℝ) :
    eval z (rowShift s P) = eval ![z 0 + s, z 1] P := by
  change eval₂Hom (RingHom.id ℝ) z (bind₁ _ P) = _
  rw [eval₂Hom_bind₁]
  apply congrArg (fun f : Fin 2 → ℝ => eval₂Hom (RingHom.id ℝ) f P)
  funext i
  fin_cases i <;> simp

private theorem eval_complex_real (P : MvPolynomial (Fin 2) ℝ) (z : Fin 2 → ℝ) :
    eval₂ (algebraMap ℝ ℂ) (fun i => (z i : ℂ)) P = (eval z P : ℂ) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP => simp [hP]

theorem abs_eval_le_of_coefficient_bound (q : ℕ) (P : MvPolynomial (Fin 2) ℝ)
    (hP : P.totalDegree ≤ q) (E K : ℝ) (hE : 0 ≤ E) (hK : 1 ≤ K)
    (hcoeff : ∀ m, |P.coeff m| ≤ E) (z : Fin 2 → ℝ) (hz : ∀ i, |z i| ≤ K) :
    |eval z P| ≤ ((q : ℝ) + 1) ^ 2 * K ^ q * E := by
  have hb := Submission.Lib.K4PolynomialRemezThree.norm_complex_eval_le_of_coeff_bound
    2 q P hP hE hK hcoeff (fun i => (z i : ℂ))
    (fun i => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hz i)
  rw [eval_complex_real] at hb
  simpa only [Complex.norm_real, Real.norm_eq_abs, Nat.cast_add, Nat.cast_one] using hb

/-- Moving the plane origin along its fixed actual row preserves all
cubic-and-higher coefficient bounds with a degree-only loss. The quadratic
part cancels exactly, regardless of its size. -/
theorem higher_coefficients_after_row_shift (q : ℕ) (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : MvPolynomial (Fin 2) ℝ), P.totalDegree ≤ q →
      ∀ (K E s : ℝ), 1 ≤ K → 0 ≤ E → 1 + |s| ≤ K →
      (∀ m : Fin 2 →₀ ℕ, 3 ≤ m.degree → |P.coeff m| ≤ E) →
      ∀ m : Fin 2 →₀ ℕ, 3 ≤ m.degree →
        |(rowShift s P).coeff m| ≤ C * K ^ q * E := by
  obtain ⟨C0, hC0, hcoeff⟩ :=
    Submission.Lib.K4PolynomialRemezThree.exists_coefficient_bound_on_unit_cube 2 q
  let C := C0 * ((q : ℝ) + 1) ^ 2
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro P hP K E s hK hE hs hhigh m hm
  let W := higherPart P
  have hW : W.totalDegree ≤ q := (totalDegree_sub _ _).trans
    (max_le hP ((lowQuadraticPart_degree P).trans hq))
  have hWcoeff (d : Fin 2 →₀ ℕ) : |W.coeff d| ≤ E := by
    dsimp only [W]
    rw [higherPart_coeff]
    split_ifs with hd
    · exact hhigh d hd
    · simpa using hE
  have hval (z : Fin 2 → ℝ) (hz : z ∈ Icc (0 : Fin 2 → ℝ) 1) :
      |eval z (rowShift s W)| ≤ ((q : ℝ) + 1) ^ 2 * K ^ q * E := by
    rw [eval_rowShift]
    let zz : Fin 2 → ℝ := ![z 0 + s, z 1]
    have hz0 : ∀ i, |z i| ≤ 1 := by
      intro i
      have hlo : 0 ≤ z i := by simpa using hz.1 i
      have hhi : z i ≤ 1 := by simpa using hz.2 i
      exact abs_le.mpr ⟨by linarith, hhi⟩
    have hzz : ∀ i, |zz i| ≤ K := by
      intro i
      fin_cases i
      · exact (abs_add_le _ _).trans ((add_le_add (hz0 0) le_rfl).trans hs)
      · exact (hz0 1).trans hK
    have hb := Submission.Lib.K4PolynomialRemezThree.norm_complex_eval_le_of_coeff_bound
      2 q W hW hE hK hWcoeff (fun i => (zz i : ℂ))
      (fun i => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hzz i)
    rw [eval_complex_real] at hb
    simpa only [Complex.norm_real, Real.norm_eq_abs, Nat.cast_add, Nat.cast_one] using hb
  have hb := hcoeff (rowShift s W) ((rowShift_degree s W).trans hW)
    (((q : ℝ) + 1) ^ 2 * K ^ q * E) (by positivity) hval m
  have hlow : (rowShift s (lowQuadraticPart P)).coeff m = 0 :=
    coeff_eq_zero_of_totalDegree_lt (by
      change (rowShift s (lowQuadraticPart P)).totalDegree < m.degree
      have hd := (rowShift_degree s (lowQuadraticPart P)).trans (lowQuadraticPart_degree P)
      omega)
  have heq : rowShift s W = rowShift s P - rowShift s (lowQuadraticPart P) := by
    simp only [W, higherPart, rowShift, map_sub]
  rw [heq] at hb
  change |(rowShift s P).coeff m - (rowShift s (lowQuadraticPart P)).coeff m| ≤ _ at hb
  rw [hlow, sub_zero] at hb
  exact hb.trans_eq (by dsimp only [C]; ring)

/-- The algebraic row shift is exactly the change of origin along the
original affine plane. This is the time consistency identity. -/
theorem affinePlaneRestriction_row_shift {σ : Type*} (P : MvPolynomial σ ℝ)
    (x a b : σ → ℝ) (s : ℝ) :
    affinePlaneRestriction P (fun i => x i + s * a i) a b =
      rowShift s (affinePlaneRestriction P x a b) := by
  apply MvPolynomial.funext
  intro z
  have hz : z = ![z 0, z 1] := by funext i; fin_cases i <;> simp
  rw [hz, eval_rowShift, eval_affinePlaneRestriction, eval_affinePlaneRestriction]
  apply congrArg (fun y : σ → ℝ => eval y P)
  funext i
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

end

end Submission.Lib.K4PotentialPlaneMenus.PlaneTailTransport
