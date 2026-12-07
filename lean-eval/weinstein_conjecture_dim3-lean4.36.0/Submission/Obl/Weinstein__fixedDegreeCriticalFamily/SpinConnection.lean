import Submission.Lib.ContactMonopole

/-! # Local zeroth-order spin connection terms -/

namespace Submission.Obl.Weinstein__fixedDegreeCriticalFamily

open Submission.Lib.MonopoleVortices Submission.Lib.ContactMonopole
open Set Filter Metric
open scoped Topology ContDiff

noncomputable section

/-- Each fixed coefficient of a spin connection and its first derivative have
one bound on the double box, including points arbitrarily close to its edge. -/
private theorem coefficient_bound (a : BoxSpace → ℂ)
    (ha : ∀ p ∈ closedBall (0 : BoxSpace) 2, ContDiffAt ℝ 1 a p) :
    ∃ L ≥ (1 : ℝ), ∀ p ∈ wideBox,
      DifferentiableAt ℝ a p ∧ ‖a p‖ ≤ L ∧ ‖fderiv ℝ a p‖ ≤ L := by
  let N (p : BoxSpace) := ‖a p‖ + ‖fderiv ℝ a p‖
  have hc : ContinuousOn N (closedBall 0 2) := fun p hp =>
    (((ha p hp).continuousAt.norm).add
      ((ha p hp).continuousAt_fderiv one_ne_zero).norm).continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_closedBall _ _).bddAbove_image hc
  refine ⟨max 1 C, le_max_left _ _, ?_⟩
  intro p hp
  have hm := ball_subset_closedBall hp
  have hb : N p ≤ max 1 C := (hC (mem_image_of_mem _ hm)).trans (le_max_right _ _)
  exact ⟨(ha p hm).differentiableAt one_ne_zero,
    (le_add_of_nonneg_right (norm_nonneg _)).trans hb,
    (le_add_of_nonneg_left (norm_nonneg _)).trans hb⟩

/-- Covariant product rule for a row of the spin connection matrix. The
connection term acts once on each spinor, and does not act on the coefficients. -/
theorem cov_row {a b α β : BoxSpace → ℂ} (A : BoxSpace → BoxSpace →L[ℝ] ℝ) {p : BoxSpace}
    (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p)
    (hα : DifferentiableAt ℝ α p) (hβ : DifferentiableAt ℝ β p) (v : BoxSpace) :
    cov A (fun x => a x * α x + b x * β x) p v =
      ((fderiv ℝ a p v) * α p + a p * cov A α p v) +
      ((fderiv ℝ b p v) * β p + b p * cov A β p v) := by
  change cov A (a * α + b * β) p v = _
  simp only [cov, fderiv_add (ha.mul hα) (hb.mul hβ), fderiv_mul ha hα, fderiv_mul hb hβ,
    add_apply, smul_apply, smul_eq_mul, Pi.add_apply, Pi.mul_apply]
  ring

/-- A smooth row of zeroth-order coefficients bounds both the Dirac residual
and its directional covariant derivative, uniformly over spinors and potentials. -/
theorem dirac_row_estimate (a b : BoxSpace → ℂ)
    (ha : ∀ p ∈ closedBall (0 : BoxSpace) 2, ContDiffAt ℝ 1 a p)
    (hb : ∀ p ∈ closedBall (0 : BoxSpace) 2, ContDiffAt ℝ 1 b p) :
    ∃ L ≥ (1 : ℝ), ∀ (u : Field) (res : BoxSpace → ℂ),
      EqOn res (fun x => a x * u.α x + b x * u.β x) wideBox →
      ∀ p ∈ wideBox, DifferentiableAt ℝ u.α p → DifferentiableAt ℝ u.β p →
      ∀ B, ‖u.α p‖ ≤ B → ‖u.β p‖ ≤ B →
        ‖res p‖ ≤ L * B ∧ ∀ v, ‖cov u.A res p v‖ ≤
          L * (B * ‖v‖ + ‖cov u.A u.α p v‖ + ‖cov u.A u.β p v‖) := by
  obtain ⟨P, hP, hPa⟩ := coefficient_bound a ha
  obtain ⟨Q, hQ, hQb⟩ := coefficient_bound b hb
  refine ⟨P + Q, by linarith, ?_⟩
  intro u res hres p hp hα hβ B hαB hβB
  obtain ⟨had, haP, hadP⟩ := hPa p hp
  obtain ⟨hbd, hbQ, hbdQ⟩ := hQb p hp
  have hB := (norm_nonneg _).trans hαB
  have heq := hres.eventuallyEq_of_mem ((isOpen_ball : IsOpen wideBox).mem_nhds hp)
  constructor
  · rw [hres hp]
    calc
      _ ≤ ‖a p * u.α p‖ + ‖b p * u.β p‖ := norm_add_le _ _
      _ ≤ P * B + Q * B := by
        simp only [norm_mul]
        gcongr
      _ = _ := (add_mul _ _ _).symm
  · intro v
    have hrow : cov u.A res p v =
        cov u.A (fun x => a x * u.α x + b x * u.β x) p v := by
      rw [cov, heq.fderiv_eq, heq.self_of_nhds]
      rfl
    rw [hrow, cov_row u.A had hbd hα hβ v]
    calc
      _ ≤ (‖fderiv ℝ a p v * u.α p‖ + ‖a p * cov u.A u.α p v‖) +
          (‖fderiv ℝ b p v * u.β p‖ + ‖b p * cov u.A u.β p v‖) :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
      _ ≤ (P * ‖v‖ * B + P * ‖cov u.A u.α p v‖) +
          (Q * ‖v‖ * B + Q * ‖cov u.A u.β p v‖) := by
        simp only [norm_mul]
        have hdP := ((fderiv ℝ a p).le_opNorm v).trans (mul_le_mul_of_nonneg_right hadP (norm_nonneg v))
        have hdQ := ((fderiv ℝ b p).le_opNorm v).trans (mul_le_mul_of_nonneg_right hbdQ (norm_nonneg v))
        gcongr
      _ ≤ _ := by nlinarith [mul_nonneg (show 0 ≤ P by linarith) (norm_nonneg (cov u.A u.β p v)),
        mul_nonneg (show 0 ≤ Q by linarith) (norm_nonneg (cov u.A u.α p v))]

/-- The bounds for a local monopole in a unitary frame. The coefficient matrix
of the spin connection is fixed as the coupling varies. The mixed curvature
components need only satisfy the algebraic estimate from the curvature equation. -/
theorem fieldEquations_of_spin_connection (τ : ℝ) (q : BoxFrame)
    (a b c d : BoxSpace → ℂ)
    (ha : ∀ p ∈ closedBall (0 : BoxSpace) 2, ContDiffAt ℝ 1 a p)
    (hb : ∀ p ∈ closedBall (0 : BoxSpace) 2, ContDiffAt ℝ 1 b p)
    (hc : ∀ p ∈ closedBall (0 : BoxSpace) 2, ContDiffAt ℝ 1 c p)
    (hd : ∀ p ∈ closedBall (0 : BoxSpace) 2, ContDiffAt ℝ 1 d p)
    {C : ℝ} (hC : 1 ≤ C) :
    ∃ K > (0 : ℝ), ∀ (r : ℝ) (u : Field), 1 ≤ r →
      ContDiffOn ℝ ∞ u.α wideBox → ContDiffOn ℝ ∞ u.β wideBox → ContDiffOn ℝ ∞ u.A wideBox →
      EqOn (diracTop τ q u) (fun p => a p * u.α p + b p * u.β p) wideBox →
      EqOn (diracBot τ q u) (fun p => c p * u.α p + d p * u.β p) wideBox →
      (∀ p ∈ wideBox,
        let F := curv u.A p
        let W : BoxSpace := (τ⁻¹, 0)
        let B := C * (1 + r * ‖u.α p‖ * ‖u.β p‖)
        ‖u.α p‖ ≤ 1 + C / r ∧ ‖u.β p‖ ≤ C / Real.sqrt r ∧
        |F (q.X p) (q.Y p) - r * (‖u.α p‖ ^ 2 - ‖u.β p‖ ^ 2 - 1)| ≤ C ∧
        |F (q.Y p) W| ≤ B ∧ |F W (q.X p)| ≤ B) →
      FieldEquations τ q K r u := by
  obtain ⟨L, hL, htop⟩ := dirac_row_estimate a b ha hb
  obtain ⟨N, hN, hbot⟩ := dirac_row_estimate c d hc hd
  let B := 1 + C
  let K := max C (max ((L + N) * B) (C * (1 + B * C)))
  have hCK : C ≤ K := le_max_left _ _
  have hDK : (L + N) * B ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hMK : C * (1 + B * C) ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hC₀ : 0 ≤ C := by linarith
  have hB : 1 ≤ B := by dsimp [B]; linarith
  have hB₀ : 0 ≤ B := by linarith
  refine ⟨K, lt_of_lt_of_le (by linarith) hCK, ?_⟩
  intro r u hr hα hβ hA htopEq hbotEq hfield
  refine ⟨hα, hβ, hA, ?_⟩
  intro p hp
  obtain ⟨hsa, hsb, hF, hFW, hWF⟩ := hfield p hp
  have hr₀ : 0 < r := by linarith
  have hsqrt := Real.one_le_sqrt.mpr hr
  have hsqrt₀ := Real.sqrt_pos.mpr hr₀
  have hαB : ‖u.α p‖ ≤ B :=
    hsa.trans (add_le_add_right (div_le_self hC₀ hr) _)
  have hβB : ‖u.β p‖ ≤ B := hsb.trans ((div_le_self hC₀ hsqrt).trans (by dsimp [B]; linarith))
  have hnh := (isOpen_ball : IsOpen wideBox).mem_nhds hp
  have had := ((hα p hp).contDiffAt hnh).differentiableAt (by simp)
  have hbd := ((hβ p hp).contDiffAt hnh).differentiableAt (by simp)
  obtain ⟨hT, hDT⟩ := htop u _ htopEq p hp had hbd B hαB hβB
  obtain ⟨hD, hDD⟩ := hbot u _ hbotEq p hp had hbd B hαB hβB
  have hmix : C * (1 + r * ‖u.α p‖ * ‖u.β p‖) ≤ K * Real.sqrt r := by
    have hscaled : r * (C / Real.sqrt r) = C * Real.sqrt r := by
      rw [← mul_div_assoc, div_eq_iff hsqrt₀.ne', mul_assoc, Real.mul_self_sqrt hr₀.le, mul_comm]
    calc
      _ ≤ C * (1 + r * B * (C / Real.sqrt r)) := by gcongr
      _ = C * (1 + B * (C * Real.sqrt r)) := by rw [← hscaled]; ring
      _ ≤ C * (Real.sqrt r + B * (C * Real.sqrt r)) := by gcongr
      _ = C * (1 + B * C) * Real.sqrt r := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hMK hsqrt₀.le
  refine ⟨hsa.trans (by gcongr), hsb.trans (by gcongr), hT.trans ?_, hD.trans ?_,
    hF.trans hCK, hFW.trans hmix, hWF.trans hmix, ?_⟩
  · apply le_trans _ hDK
    gcongr
    linarith
  · apply le_trans _ hDK
    gcongr
    linarith
  · intro v
    let X := ‖cov u.A u.α p v‖
    let Y := ‖cov u.A u.β p v‖
    have hs : X + Y ≤ B * (X + Y) := le_mul_of_one_le_left (by dsimp [X, Y]; positivity) hB
    calc
      _ ≤ L * (B * ‖v‖ + X + Y) + N * (B * ‖v‖ + X + Y) := add_le_add (hDT v) (hDD v)
      _ = (L + N) * (B * ‖v‖ + (X + Y)) := by ring
      _ ≤ (L + N) * (B * ‖v‖ + B * (X + Y)) := by gcongr
      _ = ((L + N) * B) * (‖v‖ + X + Y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hDK (by dsimp [X, Y]; positivity)

end

end Submission.Obl.Weinstein__fixedDegreeCriticalFamily
