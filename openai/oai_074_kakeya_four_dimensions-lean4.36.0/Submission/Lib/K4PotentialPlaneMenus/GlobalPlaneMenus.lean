/- Adapted from: here:o267
   Session x0945, commit 0ec669f1, Submission/Obl/k4_original_potential_reference_completion/GlobalPlaneMenus.lean.
   General library export; earlier provenance comments are retained below. -/
import Submission.Lib.K4PotentialPlaneMenus.Basic
import Submission.Lib.K4PotentialPlaneMenus.GlobalJetControl
import Submission.Lib.K4PotentialPlaneMenus.AllOrderPlaneMenus

namespace Submission.Lib.K4PotentialPlaneMenus.GlobalPlaneMenus

open MvPolynomial Set
open Submission.Lib.K4ChartLifting
open scoped BigOperators

noncomputable section

/-- A single globally dominant homogeneous layer controls ALL actual
plane codes. No common observed point or nearby-base assumption occurs. -/
theorem global_template_codes_card (q : ℕ) (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} [Fintype ι]
      (F : Frame) (P : MvPolynomial (Fin 3) ℝ), P.totalDegree ≤ q →
      ∀ (k : ℕ), 3 ≤ k → k ≤ q →
      ∀ (K ε B : ℝ) (code : ι → ℤ × ℤ),
      1 ≤ K → 0 ≤ ε → 0 ≤ B → 2 * B ≤ K →
      C * K ^ (2 * q) * (1 + B) ^ (2 * q) *
          (ε + coeffL1 (GlobalJetControl.tail P k)) <
        coeffL1 (homogeneousComponent k P) →
      Function.Injective code →
      (∀ i, ∃ (s : ℝ) (l : Line), |s| ≤ 1 ∧
        l ∈ TrajectoryPlaneTemplates.midpointPlaneGood F P q ![1, s] ε ∧
        |(F.normTraj l).2 3| ≤ B ∧ |(F.normTraj l).2 4| ≤ B ∧
        (∀ j, |TrajectoryPlaneTemplates.nativeBase F l (1 / 2) j| ≤ B) ∧
        code i = (⌊K * s⌋, ⌊K * ((F.normTraj l).2 4 - s * (F.normTraj l).2 3)⌋)) →
      Fintype.card ι ≤ 9 * q := by
  obtain ⟨Ch, hCh, hhom⟩ := HomogeneousTimeSliceNorming.homogeneous_coefficients_from_time_one q
  obtain ⟨Cf, hCf, hfactor⟩ := quantized_polynomial_factors_card q
  obtain ⟨Cl, hCl, hline⟩ := AllOrderPlaneMenus.midpoint_plane_velocity_jet_fit q hq
  let D := Cl + (2 : ℝ) ^ q
  refine ⟨((q : ℝ) + 1) ^ 3 * Ch * Cf * D, by dsimp only [D]; positivity, ?_⟩
  intro ι inst F P hP k hk hkq K ε B code hK hε hB hBK hlarge hcode hw
  classical
  let H := homogeneousComponent k P
  let Q := bind₁ PotentialThirdJets.timeOneSubstitution H
  let E := D * (1 + B) ^ (2 * q) * (ε + coeffL1 (GlobalJetControl.tail P k))
  have hD : 0 < D := by dsimp only [D]; positivity
  have htail0 := coeffL1_nonneg (GlobalJetControl.tail P k)
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hQdeg : Q.totalDegree ≤ q :=
    (totalDegree_bind₁_le_of_le_one _ (by
      intro i
      fin_cases i <;> simp [PotentialThirdJets.timeOneSubstitution]) H).trans
      ((homogeneousComponent_isHomogeneous k P).totalDegree_le.trans hkq)
  have hQeval (v : Fin 2 → ℝ) : eval v Q = eval ![1, v 0, v 1] H := by
    dsimp only [Q]
    rw [eval_bind₁']
    apply congrArg (fun z : Fin 3 → ℝ => eval z H)
    funext i
    fin_cases i <;> simp [PotentialThirdJets.timeOneSubstitution]
  have hlargeH : ((q : ℝ) + 1) ^ 3 * Ch * (Cf * K ^ (2 * q) * E) < coeffL1 H := by
    convert hlarge using 1
    dsimp only [E]
    ring
  have hex : ∃ v ∈ Icc (0 : Fin 2 → ℝ) 1, Cf * K ^ (2 * q) * E < |eval v Q| := by
    by_contra hn
    push_neg at hn
    have hcoeff := hhom k hkq H (homogeneousComponent_isHomogeneous k P)
      (Cf * K ^ (2 * q) * E) (by positivity) (by
        intro v hv
        rw [← hQeval]
        exact hn v hv)
    have hh := coeffL1_le_of_coeff_le H
      ((homogeneousComponent_isHomogeneous k P).totalDegree_le.trans hkq) _ hcoeff
    have hbound : coeffL1 H ≤ ((q : ℝ) + 1) ^ 3 * Ch * (Cf * K ^ (2 * q) * E) := by
      simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one, mul_assoc] using hh
    exact (not_lt_of_ge hbound) hlargeH
  obtain ⟨v, hv, hpoint⟩ := hex
  choose slope line hslope hgood hv0 hv1 hbase hcodeeq using hw
  let intercept (i : ι) := (F.normTraj (line i)).2 4 - slope i * (F.normTraj (line i)).2 3
  have hintercept (i : ι) : |intercept i| ≤ 2 * B := by
    have hprod : |slope i * (F.normTraj (line i)).2 3| ≤ B := by
      rw [abs_mul]
      simpa only [one_mul] using mul_le_mul (hslope i) (hv0 i)
        (abs_nonneg _) zero_le_one
    exact (abs_sub _ _).trans ((add_le_add (hv1 i) hprod).trans_eq (by ring))
  have hcoord (i : ι) : |slope i| ≤ K ∧ |intercept i| ≤ K :=
    ⟨(hslope i).trans hK, (hintercept i).trans hBK⟩
  have hfit (i : ι) (z : ℝ) (hz : z ∈ Icc (-1 : ℝ) 1) :
      |eval ![z, slope i * z + intercept i] Q| ≤ E := by
    let x := TrajectoryPlaneTemplates.nativeBase F (line i) (1 / 2)
    let w : Fin 3 → ℝ := ![1, z, slope i * z + intercept i]
    have hint : |intercept i| ≤ 2 * B := hintercept i
    have hwbound (j : Fin 3) : |w j| ≤ 1 + 2 * B := by
      fin_cases j
      · change |(1 : ℝ)| ≤ _
        simpa using (by linarith : (1 : ℝ) ≤ 1 + 2 * B)
      · exact (abs_le.mpr hz).trans (by linarith)
      · exact (abs_add_le _ _).trans (by
          have hh : |slope i * z| ≤ 1 := by
            rw [abs_mul]
            simpa only [one_mul] using mul_le_mul (hslope i) (abs_le.mpr hz)
              (abs_nonneg z) zero_le_one
          linarith)
    have ht := hline F P hP (slope i) ε B hε hB (line i) (hgood i) (hv0 i)
      (1 / 2) (by norm_num) k hk hkq z hz
    have he := GlobalJetControl.jet_approximation P hP hkq x w hB (by linarith) (hbase i) hwbound
    have hpow : (1 + 2 * B) ^ q ≤ 2 ^ q * (1 + B) ^ q := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) q
    have he' : |eval w (AllOrderJets.jet P x k) - eval w H| ≤
        2 ^ q * (1 + B) ^ (2 * q) * coeffL1 (GlobalJetControl.tail P k) := by
      apply he.trans
      have hh := mul_le_mul_of_nonneg_left hpow
        (mul_nonneg htail0 (pow_nonneg (show 0 ≤ 1 + B by linarith) q))
      convert hh using 1 <;> rw [show 2 * q = q + q by omega, pow_add] <;> ring
    have ht' : |eval w (AllOrderJets.jet P x k)| ≤ Cl * (1 + B) ^ q * ε := by
      rw [AllOrderJets.eval_jet]
      rw [AllOrderJets.eval_velocityJet] at ht
      exact ht
    rw [hQeval]
    change |eval w H| ≤ _
    have htri : |eval w H| ≤ |eval w (AllOrderJets.jet P x k)| +
        |eval w (AllOrderJets.jet P x k) - eval w H| := by
      have hh := abs_sub (eval w (AllOrderJets.jet P x k))
        (eval w (AllOrderJets.jet P x k) - eval w H)
      simpa only [sub_sub_cancel] using hh
    apply htri.trans
    have hp : (1 + B) ^ q ≤ (1 + B) ^ (2 * q) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    calc
      _ ≤ Cl * (1 + B) ^ (2 * q) * ε +
          2 ^ q * (1 + B) ^ (2 * q) * coeffL1 (GlobalJetControl.tail P k) := by
        exact add_le_add (ht'.trans (by gcongr)) he'
      _ ≤ E := by
        dsimp only [E, D]
        nlinarith [mul_nonneg (mul_nonneg hCl.le (by positivity : 0 ≤ (1 + B) ^ (2 * q)))
          (coeffL1_nonneg (GlobalJetControl.tail P k)),
          mul_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ q * (1 + B) ^ (2 * q)) hε]
  have hcode' : Function.Injective (fun i => (⌊K * slope i⌋, ⌊K * intercept i⌋)) := by
    intro i j hij
    apply hcode
    rw [hcodeeq i, hcodeeq j]
    exact hij
  have hve : (![v 0, v 1] : Fin 2 → ℝ) = v := by ext i; fin_cases i <;> simp
  apply hfactor Q hQdeg slope intercept K E (v 0) (v 1) hK hE
    (abs_le.mpr ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans (hv.1 0), hv.2 0⟩)
    (abs_le.mpr ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans (hv.1 1), hv.2 1⟩)
    (by simpa only [hve] using hpoint) hcoord hfit hcode'

end

end Submission.Lib.K4PotentialPlaneMenus.GlobalPlaneMenus
