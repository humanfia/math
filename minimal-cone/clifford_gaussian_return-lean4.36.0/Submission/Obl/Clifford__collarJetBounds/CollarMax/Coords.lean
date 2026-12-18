import Submission.Lib.CliffordCollarForm
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # Comparing coordinate partials with Fréchet derivatives -/

open CliffordGaussianReturn Submission.Lib.CliffordProfile Submission.Lib.CliffordJacobi
open Submission.Lib.CliffordSamples Filter Set
open scoped Topology ContDiff

set_option autoImplicit false
noncomputable section
open Submission.Lib.CliffordCollarForm
namespace Submission.Obl.Clifford__collarJetBounds.CollarMax

variable {V : Profile} {p : Point} {n : ℕ}

theorem smooth_word (h : ContDiffAt ℝ ∞ V p) (w : Word) :
    ContDiffAt ℝ ∞ (partials V w) p := by
  induction w with
  | nil => exact h
  | cons i w ih => exact dir_smooth ih _

theorem unit_basis (i : I) : ‖basis i‖ ≤ 1 := by
  cases i with
  | none =>
    change ‖((0,1) : Point)‖ ≤ 1
    simp [Prod.norm_def]
  | some i =>
    change ‖((axis i,0) : Point)‖ ≤ 1
    rw [Prod.norm_def,max_le_iff]
    refine ⟨(pi_norm_le_iff_of_nonneg zero_le_one).mpr ?_, by simp⟩
    intro j
    delta axis
    simp only [Pi.single_apply]
    split <;> simp

theorem norm_word (h : ContDiffAt ℝ ∞ V p) (w : Word) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (partials V w) p‖ ≤ ‖iteratedFDeriv ℝ (j+w.length) V p‖ := by
  induction w generalizing j with
  | nil => exact le_rfl
  | cons i w ih =>
    apply (norm_iteratedFDeriv_clm_apply_const (n := j) (c := basis i)
      (deriv_smooth (smooth_word h w)) (by simp)).trans
    rw [norm_iteratedFDeriv_fderiv]
    apply (mul_le_of_le_one_left (norm_nonneg _) (unit_basis _)).trans
    rw [show j + (i :: w).length = j+1+w.length by simp; omega]
    exact ih (j+1)

theorem clm_bound (L : Point →L[ℝ] ℝ) {D : ℝ} (hd : 0 ≤ D)
    (h : ∀ i, ‖L (basis i)‖ ≤ D) : ‖L‖ ≤ 6 * D := by
  apply L.opNorm_le_bound (by positivity)
  intro v
  have he : v = (∑ i, v.1 i • space i) + v.2 • timeDir := by
    delta space timeDir axis
    apply Prod.ext
    · ext j
      simp [Prod.fst_sum,Finset.sum_apply,Pi.single_apply]
    · simp [Prod.snd_sum]
  conv => lhs; rw [he,map_add,map_sum]
  apply (norm_add_le _ _).trans
  have h1 : ‖v.1‖ ≤ ‖v‖ := le_max_left _ _
  have h2 : ‖v.2‖ ≤ ‖v‖ := le_max_right _ _
  have ht : ‖L (v.2 • timeDir)‖ ≤ ‖v‖ * D := by
    rw [map_smul,norm_smul]
    exact mul_le_mul h2 (h none) (norm_nonneg _) (norm_nonneg _)
  have hx : ‖∑ i, L (v.1 i • space i)‖ ≤ ∑ _ : Idx, ‖v‖ * D := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [map_smul,norm_smul]
    exact mul_le_mul ((norm_le_pi_norm _ _).trans h1) (h (some i))
      (norm_nonneg _) (norm_nonneg _)
  apply (add_le_add hx ht).trans
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by norm_num; ring)

theorem norm_from_word (h : ContDiffAt ℝ ∞ V p) {D : ℝ} (hd : 0 ≤ D)
    (hw : ∀ w ∈ words n, ‖partials V w p‖ ≤ D) (j : ℕ) (w : Word) (hj : j+w.length ≤ n) :
    ‖iteratedFDeriv ℝ j (partials V w) p‖ ≤ 6^j * D := by
  induction j generalizing w with
  | zero =>
    rw [norm_iteratedFDeriv_zero,pow_zero,one_mul]
    exact hw w (mem_words.mpr (by omega))
  | succ j ih =>
    rw [← norm_iteratedFDeriv_fderiv]
    apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
    intro v
    rw [pow_succ',mul_assoc,mul_assoc]
    apply clm_bound _ (by positivity)
    intro i
    have h₁ := ih (i :: w) (by simp; omega)
    have h₂ := (iteratedFDeriv ℝ j (partials V (i :: w)) p).le_opNorm v
    rw [← mul_assoc]
    have hl := h₂.trans (mul_le_mul_of_nonneg_right h₁ (Finset.prod_nonneg fun _ _ => norm_nonneg _))
    let e := ContinuousLinearMap.apply ℝ ℝ (basis i)
    change ‖iteratedFDeriv ℝ j (e ∘ fderiv ℝ (partials V w)) p v‖ ≤ _ at hl
    rw [e.iteratedFDeriv_comp_left (deriv_smooth (smooth_word h w)) (by simp)] at hl
    exact hl

theorem energy_one (n : ℕ) (V : Profile) (p : Point) : 1 ≤ energy n V p :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem energy_controls (h : ContDiffAt ℝ ∞ V p) {j : ℕ} (hj : j ≤ n) :
    ‖iteratedFDeriv ℝ j V p‖ ^ 2 ≤ ((6:ℝ)^n)^2 * energy n V p := by
  have hw (w : Word) (hmem : w ∈ words n) :
      ‖partials V w p‖ ≤ Real.sqrt (energy n V p) := by
    apply Real.le_sqrt_of_sq_le
    rw [Real.norm_eq_abs,sq_abs]
    exact (Finset.single_le_sum (f := fun u => partials V u p ^ 2)
      (fun _ _ => sq_nonneg _) hmem).trans (le_add_of_nonneg_left zero_le_one)
  have he : ‖iteratedFDeriv ℝ j V p‖ ≤ 6^n * Real.sqrt (energy n V p) :=
    (norm_from_word h (Real.sqrt_nonneg _) hw j [] hj).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (Real.sqrt_nonneg _))
  have hh := pow_le_pow_left₀ (norm_nonneg _) he 2
  rwa [mul_pow,Real.sq_sqrt (zero_le_one.trans (energy_one _ _ _))] at hh

theorem energy_smooth (h : ContDiffAt ℝ ∞ V p) (n : ℕ) :
    ContDiffAt ℝ ∞ (energy n V) p :=
  contDiffAt_const.add (ContDiffAt.sum fun w _ => (smooth_word h w).pow 2)

end Submission.Obl.Clifford__collarJetBounds.CollarMax
