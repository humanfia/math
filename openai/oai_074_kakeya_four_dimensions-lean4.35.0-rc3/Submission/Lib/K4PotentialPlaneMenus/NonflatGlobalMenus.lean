/- Adapted from: here:o267
   Session x0945, commit 0ec669f1, Submission/Obl/k4_original_potential_reference_completion/NonflatGlobalMenus.lean.
   General library export; earlier provenance comments are retained below. -/
import Submission.Lib.K4PotentialPlaneMenus.Basic
import Submission.Lib.K4PotentialPlaneMenus.DominantPolynomialLayer
import Submission.Lib.K4PotentialPlaneMenus.GlobalPlaneMenus

namespace Submission.Lib.K4PotentialPlaneMenus.GlobalPlaneMenus

open MvPolynomial Set
open Submission.Lib.K4ChartLifting

noncomputable section

/-- A nontrivial global higher part gives a GLOBAL degree-sized code menu.
The larger power of K pays for selecting the dominant homogeneous layer;
it eliminates the nearby-base precision requirement entirely. -/
theorem nonflat_global_template_codes_card (q : ℕ) (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} [Fintype ι]
      (F : Frame) (P : MvPolynomial (Fin 3) ℝ), P.totalDegree ≤ q →
      ∀ (K ε B : ℝ) (code : ι → ℤ × ℤ),
      1 ≤ K → 0 ≤ ε → 0 ≤ B → 2 * B ≤ K →
      C * K ^ (2 * q * (q + 1)) * (1 + B) ^ (2 * q * (q + 1)) * ε <
        coeffL1 (PlaneTailTransport.higherPart P) →
      Function.Injective code →
      (∀ i, ∃ (s : ℝ) (l : Line), |s| ≤ 1 ∧
        l ∈ TrajectoryPlaneTemplates.midpointPlaneGood F P q ![1, s] ε ∧
        |(F.normTraj l).2 3| ≤ B ∧ |(F.normTraj l).2 4| ≤ B ∧
        (∀ j, |TrajectoryPlaneTemplates.nativeBase F l (1 / 2) j| ≤ B) ∧
        code i = (⌊K * s⌋, ⌊K * ((F.normTraj l).2 4 - s * (F.normTraj l).2 3)⌋)) →
      Fintype.card ι ≤ 9 * q := by
  obtain ⟨C, hC, hmenu⟩ := global_template_codes_card q hq
  let S : ℝ := ((q : ℝ) + 1) ^ 3
  let A : ℝ := max 1 (4 * C * S)
  have hA : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  have hS : 0 < S := by dsimp only [S]; positivity
  refine ⟨2 * C * S * A ^ q, by positivity, ?_⟩
  intro ι inst F P hP K ε B code hK hε hB hBK hlarge hcode hw
  let U : ℝ := K ^ (2 * q) * (1 + B) ^ (2 * q)
  have hU1 : 1 ≤ U := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ hK) (one_le_pow₀ (by linarith))
  have hU : 0 < U := zero_lt_one.trans_le hU1
  let T : ℝ := A * U
  have hT1 : 1 ≤ T := one_le_mul_of_one_le_of_one_le (le_max_left _ _) hU1
  have hT : 0 < T := zero_lt_one.trans_le hT1
  have hpower : U ^ (q + 1) =
      K ^ (2 * q * (q + 1)) * (1 + B) ^ (2 * q * (q + 1)) := by
    dsimp only [U]
    rw [mul_pow, ← pow_mul, ← pow_mul]
  have hin : 2 * C * S * A ^ q * U ^ (q + 1) * ε <
      coeffL1 (PlaneTailTransport.higherPart P) := by
    rw [hpower]
    convert hlarge using 1 <;> ring
  have hL : 0 < coeffL1 (PlaneTailTransport.higherPart P) :=
    (by positivity : 0 ≤ 2 * C * S * A ^ q * U ^ (q + 1) * ε).trans_lt hin
  obtain ⟨k, hk, hkq, hak, hmass, htail⟩ :=
    GlobalJetControl.exists_dominant_polynomial_layer P hP hT1 hL
  let ak := coeffL1 (homogeneousComponent k P)
  have hak' : 0 < ak := hak
  have hmass' : coeffL1 (PlaneTailTransport.higherPart P) ≤ S * T ^ q * ak := hmass
  have htail' : coeffL1 (GlobalJetControl.tail P k) ≤ S * (ak / T) := htail
  have hepsprod : (2 * C * U * ε) * (S * T ^ q) < ak * (S * T ^ q) := by
    convert hin.trans_le hmass' using 1 <;> dsimp only [T] <;>
      simp only [mul_pow, pow_succ] <;> ring
  have heps : 2 * C * U * ε < ak :=
    (mul_lt_mul_iff_left₀ (mul_pos hS (pow_pos hT q))).mp hepsprod
  have htailbudget : C * U * coeffL1 (GlobalJetControl.tail P k) ≤ ak / 4 := by
    apply (mul_le_mul_of_nonneg_left htail' (mul_nonneg hC.le hU.le)).trans
    have hid : C * U * (S * (ak / T)) = C * S * ak / A := by
      dsimp only [T]
      field_simp
    rw [hid]
    apply (div_le_iff₀ hA).mpr
    have hh := mul_le_mul_of_nonneg_right (le_max_right 1 (4 * C * S)) hak'.le
    dsimp only [A] at *
    nlinarith
  have hbudget : C * K ^ (2 * q) * (1 + B) ^ (2 * q) *
      (ε + coeffL1 (GlobalJetControl.tail P k)) < coeffL1 (homogeneousComponent k P) := by
    have heq : C * K ^ (2 * q) * (1 + B) ^ (2 * q) *
        (ε + coeffL1 (GlobalJetControl.tail P k)) =
        C * U * ε + C * U * coeffL1 (GlobalJetControl.tail P k) := by
      dsimp only [U]
      ring
    rw [heq]
    change _ < ak
    linarith
  exact hmenu F P hP k hk hkq K ε B code hK hε hB hBK hbudget hcode hw

end

end Submission.Lib.K4PotentialPlaneMenus.GlobalPlaneMenus
