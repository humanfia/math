-- Adapted from LOT o060, session x0227, commit 8ab1402, CoefficientInterpolation.lean.
import Submission.Obl.br3_weighted_coefficients_of_unit_populations.CoefficientScales

namespace Submission.Obl.br3_weighted_coefficients_of_unit_populations.Coefficients

open Finset

theorem moment_partition_bound {n m : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (T : Fin n → Fin m → ℂ) (co : Fin n → ℂ) (tag : Fin n → κ) :
    moment T univ co ≤ (Fintype.card κ : ℝ) ^ 2 *
      ∑ k, moment T (univ.filter (fun i => tag i = k)) co := by
  classical
  have hpart (j : Fin m) : (∑ i, co i * T i j) =
      ∑ k, ∑ i ∈ univ.filter (fun i => tag i = k), co i * T i j :=
    (sum_fiberwise univ tag (fun i => co i * T i j)).symm
  unfold moment
  simp_rw [hpart]
  calc
    _ ≤ ∑ j, (Fintype.card κ : ℝ) ^ 2 *
        ∑ k, ‖∑ i ∈ univ.filter (fun i => tag i = k), co i * T i j‖ ^ 3 := by
      apply sum_le_sum
      intro j _
      simpa only [card_univ] using cube_sum_bound univ
        (fun k => ∑ i ∈ univ.filter (fun i => tag i = k), co i * T i j)
    _ = _ := by rw [← mul_sum, sum_comm]

/-- A unit-population cubic estimate implies the weighted estimate, with an
arbitrarily small additional polynomial loss. -/
theorem weighted_of_unit (C₀ Q Cu B δ : ℝ)
    (hC₀ : 1 ≤ C₀) (hQ : 0 ≤ Q) (hCu : 0 < Cu) (hB : 1 ≤ B) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ lam : ℝ, 2 ≤ lam →
      ∀ (n m : ℕ) (V : Fin n → E2) (T : Fin n → Fin m → ℂ),
      (n : ℝ) ≤ C₀ * lam ^ Q → UnitBound lam Cu δ V T →
      ∀ (co : Fin n → ℂ) (s : ℝ), 0 < s →
      energy univ co ≤ B * s → (energy univ co) ^ ((3 : ℝ) / 2) ≤ B * s →
      EnergyCap lam B V co → moment T univ co ≤ C * lam ^ (2 * δ) * s := by
  classical
  let P := 2 * Q + 1
  have hP : 0 ≤ P := by dsimp [P]; linarith
  obtain ⟨D, hD, hCut⟩ := exists_dyadic_cutoff_constant P δ hP hδ
  let Z : ℝ := 8 * Real.sqrt B * B + C₀ ^ 2 * B
  have hBpos : 0 < B := by linarith
  have hC₀pos : 0 < C₀ := by linarith
  have hZ : 0 < Z := by dsimp [Z]; positivity
  refine ⟨D * Cu * Z, by positivity, ?_⟩
  intro lam hlam n m V T hn hunit co s hs htotal hnorm hcap
  have hlam0 : 0 < lam := by linarith
  have hlam1 : 1 ≤ lam := by linarith
  let E := energy univ co
  have hE0 : 0 ≤ E := sum_nonneg fun i _ => sq_nonneg _
  by_cases hEzero : E = 0
  · have hco (i : Fin n) : co i = 0 := by
      have hi : ‖co i‖ ^ 2 ≤ E :=
        single_le_sum (f := fun j : Fin n => ‖co j‖ ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)
      rw [hEzero] at hi
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (co i)])
    simp only [moment, hco, zero_mul, sum_const_zero, norm_zero, zero_pow (by norm_num : (3 : ℕ) ≠ 0)]
    positivity
  have hE : 0 < E := lt_of_le_of_ne hE0 (Ne.symm hEzero)
  let top := Real.sqrt E
  have htop : 0 < top := Real.sqrt_pos.mpr hE
  have hco (i : Fin n) : ‖co i‖ ≤ top := by
    have hi : ‖co i‖ ^ 2 ≤ E :=
      single_le_sum (f := fun j : Fin n => ‖co j‖ ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)
    have ht : top ^ 2 = E := Real.sq_sqrt hE0
    nlinarith [norm_nonneg (co i)]
  obtain ⟨L, hL, hcut, hLcard⟩ := hCut lam hlam
  obtain ⟨tag, hbin, htail⟩ := exists_dyadic_partition co htop hco L
  let F : Fin (L + 1) → Finset (Fin n) := fun k => univ.filter (fun i => tag i = k)
  have hEn (k : Fin (L + 1)) : 0 ≤ energy (F k) co := sum_nonneg fun i _ => sq_nonneg _
  have hTailFactor : (n : ℝ) ^ 2 * Real.sqrt lam * lam ^ (-P) ≤ C₀ ^ 2 := by
    have hp : (lam ^ Q) ^ 2 * Real.sqrt lam * lam ^ (-P) = lam ^ (-(1 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (lam ^ Q) 2,
        ← Real.rpow_mul hlam0.le, ← Real.rpow_add hlam0, ← Real.rpow_add hlam0]
      congr 1
      dsimp [P]
      ring
    calc
      _ ≤ (C₀ * lam ^ Q) ^ 2 * Real.sqrt lam * lam ^ (-P) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hn 2)
            (Real.sqrt_nonneg _)) (Real.rpow_nonneg hlam0.le _)
      _ = C₀ ^ 2 * ((lam ^ Q) ^ 2 * Real.sqrt lam * lam ^ (-P)) := by ring
      _ = C₀ ^ 2 * lam ^ (-(1 : ℝ) / 2) := by rw [hp]
      _ ≤ C₀ ^ 2 := mul_le_of_le_one_right (sq_nonneg _) <|
        Real.rpow_le_one_of_one_le_of_nonpos hlam1 (by norm_num)
  have hGroup (k : Fin (L + 1)) : moment T (F k) co ≤
      (Cu * lam ^ δ * (8 * Real.sqrt B + C₀ ^ 2 * top)) * energy (F k) co := by
    by_cases hk : k.val < L
    · let a : ℝ := top / (2 : ℝ) ^ k.val
      have ha : 0 < a := by dsimp [a]; positivity
      have hlo : ∀ i ∈ F k, a / 2 < ‖co i‖ := by
        intro i hi
        have heq := (mem_filter.mp hi).2
        have hv := congrArg Fin.val heq
        have hb := (hbin i (by omega)).1
        rw [hv] at hb
        convert hb using 1
        dsimp [a]
        rw [pow_succ]
        ring
      have hhi : ∀ i ∈ F k, ‖co i‖ ≤ a := by
        intro i hi
        have hv := congrArg Fin.val (mem_filter.mp hi).2
        simpa only [hv] using (hbin i (by omega)).2
      have hb := bin_moment_bound hlam1 hCu.le hBpos ha V T hunit co hcap (F k) hlo hhi
      apply hb.trans
      apply mul_le_mul_of_nonneg_right _ (hEn k)
      nlinarith [mul_nonneg (mul_nonneg hCu.le (Real.rpow_nonneg hlam0.le δ))
        (mul_nonneg (sq_nonneg C₀) htop.le)]
    · have hkL : k.val = L := by omega
      have hsmall : ∀ i ∈ F k, ‖co i‖ ≤ top * lam ^ (-P) := by
        intro i hi
        have hv := congrArg Fin.val (mem_filter.mp hi).2
        have ht := htail i (by omega)
        calc
          _ ≤ top / (2 : ℝ) ^ L := ht
          _ = top * (1 / (2 : ℝ) ^ L) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hcut htop.le
      have hb := small_coefficients_bound hlam1 hCu.le V T hunit (F k) co
        (by positivity) hsmall
      have hc : ((F k).card : ℝ) ^ 2 * Real.sqrt lam * lam ^ (-P) ≤ C₀ ^ 2 := by
        apply le_trans _ hTailFactor
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hlam0.le _)
        apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
        apply pow_le_pow_left₀ (Nat.cast_nonneg _)
        have hc : (F k).card ≤ n := by
          simpa only [card_univ, Fintype.card_fin] using card_le_card (subset_univ (F k))
        exact_mod_cast hc
      calc
        _ ≤ ((F k).card : ℝ) ^ 2 * (Cu * lam ^ δ * Real.sqrt lam) *
            (top * lam ^ (-P)) * energy (F k) co := hb
        _ = (Cu * lam ^ δ * top) *
            (((F k).card : ℝ) ^ 2 * Real.sqrt lam * lam ^ (-P)) * energy (F k) co := by ring
        _ ≤ (Cu * lam ^ δ * top) * C₀ ^ 2 * energy (F k) co := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by positivity)) (hEn k)
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (hEn k)
          nlinarith [mul_nonneg (mul_nonneg hCu.le (Real.rpow_nonneg hlam0.le δ))
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (Real.sqrt_nonneg B))]
  have hsumEnergy : (∑ k, energy (F k) co) = E := sum_fiberwise univ tag (fun i => ‖co i‖ ^ 2)
  have hsumGroup : (∑ k, moment T (F k) co) ≤
      (Cu * lam ^ δ * (8 * Real.sqrt B + C₀ ^ 2 * top)) * E := by
    calc
      _ ≤ ∑ k, (Cu * lam ^ δ * (8 * Real.sqrt B + C₀ ^ 2 * top)) * energy (F k) co :=
        sum_le_sum fun k _ => hGroup k
      _ = _ := by rw [← mul_sum, hsumEnergy]
  have hEpow : top * E = E ^ ((3 : ℝ) / 2) := by
    calc
      _ = E ^ ((1 : ℝ) / 2) * E ^ (1 : ℝ) := by rw [Real.rpow_one, ← Real.sqrt_eq_rpow]
      _ = _ := by rw [← Real.rpow_add hE]; congr 1 <;> norm_num
  have hBudget : (8 * Real.sqrt B + C₀ ^ 2 * top) * E ≤ Z * s := by
    calc
      _ = (8 * Real.sqrt B) * E + C₀ ^ 2 * (top * E) := by ring
      _ = (8 * Real.sqrt B) * E + C₀ ^ 2 * E ^ ((3 : ℝ) / 2) := by rw [hEpow]
      _ ≤ (8 * Real.sqrt B) * (B * s) + C₀ ^ 2 * (B * s) :=
        add_le_add (mul_le_mul_of_nonneg_left htotal (by positivity))
          (mul_le_mul_of_nonneg_left hnorm (sq_nonneg _))
      _ = _ := by dsimp [Z]; ring
  have hpartition := moment_partition_bound T co tag
  change moment T univ co ≤ _
  calc
    _ ≤ ((L : ℝ) + 1) ^ 2 * ∑ k, moment T (F k) co := by
      simpa only [F, Fintype.card_fin, Nat.cast_add, Nat.cast_one] using hpartition
    _ ≤ ((L : ℝ) + 1) ^ 2 * ((Cu * lam ^ δ * (8 * Real.sqrt B + C₀ ^ 2 * top)) * E) :=
      mul_le_mul_of_nonneg_left hsumGroup (sq_nonneg _)
    _ ≤ ((L : ℝ) + 1) ^ 2 * (Cu * lam ^ δ * (Z * s)) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hBudget (by positivity : 0 ≤ Cu * lam ^ δ)
    _ ≤ (D * lam ^ δ) * (Cu * lam ^ δ * (Z * s)) :=
      mul_le_mul_of_nonneg_right hLcard (by positivity)
    _ = _ := by
      rw [show 2 * δ = δ + δ by ring, Real.rpow_add hlam0]
      ring

end Submission.Obl.br3_weighted_coefficients_of_unit_populations.Coefficients
