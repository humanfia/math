/- Adapted from: here:o267
   Session x0945, commit 0ec669f1, Submission/Obl/k4_original_potential_reference_completion/AllOrderCoefficientRecovery.lean.
   General library export; earlier provenance comments are retained below. -/
import Submission.Lib.K4PotentialPlaneMenus.Basic
import Submission.Lib.K4PotentialPlaneMenus.HomogeneousTimeSliceNorming

namespace Submission.Lib.K4PotentialPlaneMenus.AllOrderCoefficientRecovery

open MvPolynomial Set
open Submission.Lib.K4ChartLifting
open scoped BigOperators

noncomputable section

theorem coeffL1_translate_le {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ)
    (B : ℝ) (hB : 0 ≤ B) (hx : ∀ i, |x i| ≤ B) :
    coeffL1 (AllOrderJets.translate P x) ≤ coeffL1 P * (1 + B) ^ P.totalDegree := by
  apply coeffL1_bind₁_le _ (1 + B) (by linarith)
  intro i
  exact (coeffL1_add_le _ _).trans (by rw [coeffL1_X, coeffL1_C]; linarith [hx i])

/-- The quadratic part never contributes a high coefficient after an
origin translation. Only the actual higher coefficient bound is charged. -/
theorem higher_coefficient_after_translate (q : ℕ) (hq : 2 ≤ q)
    (P : MvPolynomial (Fin 3) ℝ) (hP : P.totalDegree ≤ q)
    (x : Fin 3 → ℝ) (B E : ℝ) (hB : 0 ≤ B) (hE : 0 ≤ E) (hx : ∀ i, |x i| ≤ B)
    (hhigh : ∀ m : Fin 3 →₀ ℕ, 3 ≤ m.degree → |P.coeff m| ≤ E)
    (m : Fin 3 →₀ ℕ) (hm : 3 ≤ m.degree) :
    |(AllOrderJets.translate P x).coeff m| ≤ ((q : ℝ) + 1) ^ 3 * (1 + B) ^ q * E := by
  let Q := PlaneTailTransport.lowQuadraticPart P
  let H := PlaneTailTransport.higherPart P
  have hQ : Q.totalDegree ≤ 2 := PlaneTailTransport.lowQuadraticPart_degree P
  have hH : H.totalDegree ≤ q := (totalDegree_sub _ _).trans (max_le hP (hQ.trans hq))
  have hHcoeff (d : Fin 3 →₀ ℕ) : |H.coeff d| ≤ E := by
    rw [PlaneTailTransport.higherPart_coeff]
    split_ifs with hd
    · exact hhigh d hd
    · simpa using hE
  have hmass := coeffL1_le_of_coeff_le H hH E hHcoeff
  have hshift := coeffL1_translate_le H x B hB hx
  have hpow : (1 + B) ^ H.totalDegree ≤ (1 + B) ^ q := pow_le_pow_right₀ (by linarith) hH
  have hQzero : (AllOrderJets.translate Q x).coeff m = 0 :=
    coeff_eq_zero_of_totalDegree_lt (lt_of_le_of_lt ((AllOrderJets.translate_degree Q x).trans hQ)
      (by simpa only [Finsupp.degree_apply, Finsupp.sum] using (show 2 < m.degree by omega)))
  have he : AllOrderJets.translate P x = AllOrderJets.translate Q x + AllOrderJets.translate H x := by
    have hdecomp : P = Q + H := by dsimp only [Q, H, PlaneTailTransport.higherPart]; ring
    rw [hdecomp]
    simp only [AllOrderJets.translate, map_add]
  rw [he]
  change |(AllOrderJets.translate Q x).coeff m + (AllOrderJets.translate H x).coeff m| ≤ _
  rw [hQzero, zero_add]
  apply ((abs_coeff_le_coeffL1 _ m).trans hshift).trans
  have hh := mul_le_mul hmass hpow (by positivity) (by positivity)
  apply hh.trans_eq
  push_cast
  ring

/-- Higher velocity jets at ANY bounded point recover the entire original
nonquadratic coefficient norm. No exceptional small-cubic region occurs. -/
theorem higher_mass_of_small_velocity_jets (q : ℕ) (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : MvPolynomial (Fin 3) ℝ), P.totalDegree ≤ q →
      ∀ (x : Fin 3 → ℝ) (B E : ℝ), 0 ≤ B → 0 ≤ E → (∀ i, |x i| ≤ B) →
      (∀ k : ℕ, 3 ≤ k → k ≤ q → ∀ v ∈ Icc (0 : Fin 2 → ℝ) 1,
        |eval v (AllOrderJets.velocityJet P x k)| ≤ E) →
      coeffL1 (PlaneTailTransport.higherPart P) ≤ C * (1 + B) ^ q * E := by
  obtain ⟨Ch, hCh, hhom⟩ := HomogeneousTimeSliceNorming.homogeneous_coefficients_from_time_one q
  refine ⟨((q : ℝ) + 1) ^ 6 * Ch, by positivity, ?_⟩
  intro P hP x B E hB hE hx hjets
  have hshiftdeg : (AllOrderJets.translate P x).totalDegree ≤ q :=
    (AllOrderJets.translate_degree P x).trans hP
  have htrans (m : Fin 3 →₀ ℕ) (hm : 3 ≤ m.degree) :
      |(AllOrderJets.translate P x).coeff m| ≤ Ch * E := by
    by_cases hmq : m.degree ≤ q
    · have hh := hhom m.degree hmq (AllOrderJets.jet P x m.degree)
        (AllOrderJets.jet_homogeneous P x m.degree) E hE ?_ m
      · simpa [AllOrderJets.jet, coeff_homogeneousComponent] using hh
      · intro v hv
        rw [AllOrderJets.eval_jet, ← AllOrderJets.eval_velocityJet]
        exact hjets m.degree hm hmq v hv
    · have hz : (AllOrderJets.translate P x).coeff m = 0 :=
        coeff_eq_zero_of_totalDegree_lt (lt_of_le_of_lt hshiftdeg
          (by simpa only [Finsupp.degree_apply, Finsupp.sum] using (show q < m.degree by omega)))
      rw [hz, abs_zero]
      positivity
  have horig (m : Fin 3 →₀ ℕ) (hm : 3 ≤ m.degree) :
      |P.coeff m| ≤ ((q : ℝ) + 1) ^ 3 * (1 + B) ^ q * (Ch * E) := by
    have hh := higher_coefficient_after_translate q hq (AllOrderJets.translate P x) hshiftdeg
      (fun i => -x i) B (Ch * E) hB (by positivity) (by intro i; simpa only [abs_neg] using hx i)
      htrans m hm
    rw [AllOrderJets.translate_inverse] at hh
    exact hh
  let H := PlaneTailTransport.higherPart P
  have hH : H.totalDegree ≤ q := (totalDegree_sub _ _).trans
    (max_le hP ((PlaneTailTransport.lowQuadraticPart_degree P).trans hq))
  have hHcoeff (m : Fin 3 →₀ ℕ) :
      |H.coeff m| ≤ ((q : ℝ) + 1) ^ 3 * (1 + B) ^ q * (Ch * E) := by
    rw [PlaneTailTransport.higherPart_coeff]
    split_ifs with hm
    · exact horig m hm
    · rw [abs_zero]
      positivity
  have hh := coeffL1_le_of_coeff_le H hH _ hHcoeff
  apply hh.trans_eq
  push_cast
  ring

/-- Some higher tensor is large at every bounded base point whenever the
potential has a nontrivial higher part. The order may vary with the point. -/
theorem exists_large_velocity_jet (q : ℕ) (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : MvPolynomial (Fin 3) ℝ), P.totalDegree ≤ q →
      ∀ (x : Fin 3 → ℝ) (B E : ℝ), 0 ≤ B → 0 ≤ E → (∀ i, |x i| ≤ B) →
      C * (1 + B) ^ q * E < coeffL1 (PlaneTailTransport.higherPart P) →
      ∃ k : ℕ, 3 ≤ k ∧ k ≤ q ∧ ∃ v ∈ Icc (0 : Fin 2 → ℝ) 1,
        E < |eval v (AllOrderJets.velocityJet P x k)| := by
  obtain ⟨C, hC, hbound⟩ := higher_mass_of_small_velocity_jets q hq
  refine ⟨C, hC, ?_⟩
  intro P hP x B E hB hE hx hlarge
  by_contra hn
  push_neg at hn
  exact (not_lt_of_ge (hbound P hP x B E hB hE hx hn)) hlarge

end

end Submission.Lib.K4PotentialPlaneMenus.AllOrderCoefficientRecovery
