import Submission.Obl.k4_contact_fine_labels_from_coarse_cover.LabelAdapter

namespace Submission.Obl.k4_contact_regular_quadratic_reconstruction.ShiftedPalette

open MeasureTheory Set MvPolynomial
open Submission.Lib.K4ContactNormalization
open Submission.Lib.K4QuadraticSheetCore
open Submission.Obl.k4_contact_fine_labels_from_coarse_cover

noncomputable section

/-- Normalize only the fine hidden width, leaving the original base chart intact. -/
def unitTest (a : ℝ) (G : MvPolynomial (Fin 4) ℝ) : MvPolynomial (Fin 4) ℝ :=
  residualLift (fun _ => 0) a⁻¹ G

theorem residualCoeff_cancel_scale (L : Fin 4 → ℝ) {a : ℝ} (ha : a ≠ 0)
    (b : Fin 6 → ℝ) :
    residualCoeff (fun _ => 0) a⁻¹ (residualCoeff L a b) = residualCoeff L 1 b := by
  funext i
  fin_cases i <;> simp [residualCoeff] <;> field_simp [ha] <;> ring

theorem eval_unitTest (L : Fin 4 → ℝ) {a : ℝ} (ha : a ≠ 0)
    (G : MvPolynomial (Fin 4) ℝ) (b : Fin 6 → ℝ) (t : ℝ) :
    eval (point (residualCoeff L a b) t) (unitTest a G) =
      a⁻¹ * eval (point (residualCoeff L 1 b) t) G := by
  rw [unitTest, eval_residualLift, residualCoeff_cancel_scale L ha]

theorem eval_pderiv_unitTest (L : Fin 4 → ℝ) {a : ℝ} (ha : a ≠ 0)
    (G : MvPolynomial (Fin 4) ℝ) (b : Fin 6 → ℝ) (t : ℝ) :
    eval (point (residualCoeff L a b) t) (pderiv (3 : Fin 4) (unitTest a G)) =
      eval (point (residualCoeff L 1 b) t) (pderiv (3 : Fin 4) G) := by
  rw [unitTest, eval_pderiv_residualLift _ (inv_ne_zero ha), residualCoeff_cancel_scale L ha]

theorem eval_second_pderiv_unitTest (L : Fin 4 → ℝ) {a : ℝ} (ha : a ≠ 0)
    (G : MvPolynomial (Fin 4) ℝ) (b : Fin 6 → ℝ) (t : ℝ) :
    eval (point (residualCoeff L a b) t) (pderiv (3 : Fin 4) (pderiv 3 (unitTest a G))) =
      a * eval (point (residualCoeff L 1 b) t) (pderiv (3 : Fin 4) (pderiv 3 G)) := by
  rw [unitTest, eval_second_pderiv_residualLift _ (inv_ne_zero ha), inv_inv,
    residualCoeff_cancel_scale L ha]

/-- The accepted original-label adapter also applies at an independent fine
hidden width after an arbitrary affine subtraction. The affine coefficients
are unrestricted throughout. -/
theorem shifted_label_palette
    (K a q g ε θ δ lam t₀ : ℝ) (box : Fin 5 → ℝ)
    (L : Fin 4 → ℝ) (G : MvPolynomial (Fin 4) ℝ)
    (SA SB SW : Set (Fin 6 → ℝ)) (E₀ : Set (Fin 3 → ℝ))
    (hK : 1 ≤ K) (ha : 0 < a) (hq : 0 < q) (hq1 : q ≤ 1) (hgq : g ≤ K * q) (hg0 : 0 ≤ g)
    (hε : 0 ≤ ε) (hεq : ε ≤ q) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hδ : 0 ≤ δ)
    (hlam : 0 < lam) (hlam1 : lam ≤ 1) (ht₀ : t₀ ∈ Icc (0 : ℝ) 1)
    (hc : ∀ e, |box e| ≤ K) (hG : G.totalDegree ≤ 2)
    (hbox : ∀ b ∈ SA, ∀ t ∈ Icc t₀ (t₀ + q),
      |b 0 + t * b 3 - box 0 - t * box 1| ≤ K * q ∧
      |b 1 + t * b 4 - box 2 - t * box 3 - box 4 * (b 0 + t * b 3)| ≤ K * q * g ∧
      |b 4 - box 3 - box 4 * b 3| ≤ K * g)
    (hBA : SB ⊆ SA) (hWB : SW ⊆ SB)
    (hfit : ∀ b ∈ SB, ∀ t ∈ Icc t₀ (t₀ + q),
      |eval (point (residualCoeff L 1 b) t) G| ≤ K * a ∧
      |eval (point (residualCoeff L 1 b) t) (pderiv (3 : Fin 4) G)| ≤ K ∧
      |eval (point (residualCoeff L 1 b) t) (pderiv (3 : Fin 4) (pderiv 3 G))| ≤ K / a)
    (hW : ∀ b ∈ SW, |b 4 + b 0| ≤ ε ∧ |b 3| ≤ K)
    (hE₀ : ∀ p ∈ E₀, p 0 ∈ Icc t₀ (t₀ + q)) (hδq : 56 * K * δ ≤ q ^ 2)
    (hvol : ENNReal.ofReal (lam * q ^ 4) ≤ volume E₀)
    (hwit : ∀ p ∈ E₀, ∃ b₁ ∈ SW, ∃ b₂ ∈ SW, ∃ b₃ ∈ SW,
      ∃ τ₁ ∈ Icc t₀ (t₀ + q), ∃ τ₂ ∈ Icc t₀ (t₀ + q), ∃ τ₃ ∈ Icc t₀ (t₀ + q),
        (∀ i, |basePt b₁ τ₁ i - p i| ≤ δ) ∧
        (∀ i, |basePt b₂ τ₂ i - p i| ≤ δ) ∧
        (∀ i, |basePt b₃ τ₃ i - p i| ≤ δ) ∧
        θ ≤ |b₁ 3 - b₂ 3| ∧ θ ≤ |b₁ 3 - b₃ 3| ∧ θ ≤ |b₂ 3 - b₃ 3| ∧
        K⁻¹ ≤ |eval (point (residualCoeff L 1 b₁) τ₁) (pderiv (3 : Fin 4) G)|)
    (Cs : ℝ) (hCs : CoefCtrl Cs) (hCs0 : 0 < Cs)
    (hs1 : 4 * Cs * remezC 4 (labelΛ K θ lam) * (7 * K * δ / q ^ 2) ≤ 1)
    (hs2 : 8 * discBudget Cs (labelΛ K θ lam) * (7 * K * δ / q ^ 2) * labelΛ K θ lam ^ 2 ≤ 1)
    (hs3 : 192 * Cs * sffKappa Cs (labelΛ K θ lam) *
      (ε / (q * labelμ K θ) + 7 * K * δ / q ^ 2) * labelΛ K θ lam ^ 2 ≤ 1) :
    ∃ Lf : Fin 3 → Fin 4 → ℝ, ∀ b ∈ SB,
      (∃ τ ∈ Icc t₀ (t₀ + q),
        K⁻¹ ≤ |eval (point (residualCoeff L 1 b) τ) (pderiv (3 : Fin 4) G)|) →
      ∃ u : Fin 3, ∀ t ∈ Icc t₀ (t₀ + q),
        |point b t 3 - eval (point b t) (affineBase (Lf u))| ≤
          cubeErr Cs (labelΛ K θ lam) * a := by
  let f := residualCoeff L a
  have hfit' : ∀ b ∈ f '' SB, ∀ t ∈ Icc t₀ (t₀ + q),
      |eval (point b t) (unitTest a G)| ≤ K * 1 ∧
      |eval (point b t) (pderiv (3 : Fin 4) (unitTest a G))| ≤ K ∧
      |eval (point b t) (pderiv (3 : Fin 4) (pderiv 3 (unitTest a G)))| ≤ K / 1 := by
    rintro _ ⟨b, hb, rfl⟩ t ht
    obtain ⟨hv, hd, hdd⟩ := hfit b hb t ht
    dsimp only [f]
    rw [eval_unitTest L ha.ne', eval_pderiv_unitTest L ha.ne',
      eval_second_pderiv_unitTest L ha.ne', abs_mul, abs_of_pos (inv_pos.mpr ha),
      abs_mul, abs_of_pos ha, mul_one, div_one]
    refine ⟨?_, hd, ?_⟩
    · calc
        a⁻¹ * |eval (point (residualCoeff L 1 b) t) G| ≤ a⁻¹ * (K * a) :=
          mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr ha.le)
        _ = K := by field_simp [ha.ne']
    · calc
        a * |eval (point (residualCoeff L 1 b) t) (pderiv (3 : Fin 4) (pderiv 3 G))| ≤
            a * (K / a) := mul_le_mul_of_nonneg_left hdd ha.le
        _ = K := by field_simp [ha.ne']
  have hbox' : ∀ b ∈ f '' SA, ∀ t ∈ Icc t₀ (t₀ + q),
      |b 0 + t * b 3 - box 0 - t * box 1| ≤ K * q ∧
      |b 1 + t * b 4 - box 2 - t * box 3 - box 4 * (b 0 + t * b 3)| ≤ K * q * g ∧
      |b 4 - box 3 - box 4 * b 3| ≤ K * g := by
    rintro _ ⟨b, hb, rfl⟩ t ht
    simpa only [f, residualCoeff, Matrix.cons_val] using hbox b hb t ht
  have hW' : ∀ b ∈ f '' SW, |b 4 + b 0| ≤ ε ∧ |b 3| ≤ K := by
    rintro _ ⟨b, hb, rfl⟩
    simpa only [f, residualCoeff, Matrix.cons_val] using hW b hb
  have hwit' : ∀ p ∈ E₀, ∃ b₁ ∈ f '' SW, ∃ b₂ ∈ f '' SW, ∃ b₃ ∈ f '' SW,
      ∃ τ₁ ∈ Icc t₀ (t₀ + q), ∃ τ₂ ∈ Icc t₀ (t₀ + q), ∃ τ₃ ∈ Icc t₀ (t₀ + q),
        (∀ i, |basePt b₁ τ₁ i - p i| ≤ δ) ∧
        (∀ i, |basePt b₂ τ₂ i - p i| ≤ δ) ∧
        (∀ i, |basePt b₃ τ₃ i - p i| ≤ δ) ∧
        θ ≤ |b₁ 3 - b₂ 3| ∧ θ ≤ |b₁ 3 - b₃ 3| ∧ θ ≤ |b₂ 3 - b₃ 3| ∧
        K⁻¹ ≤ |eval (point b₁ τ₁) (pderiv (3 : Fin 4) (unitTest a G))| := by
    intro p hp
    obtain ⟨b₁, hb₁, b₂, hb₂, b₃, hb₃, τ₁, hτ₁, τ₂, hτ₂, τ₃, hτ₃,
      hnear₁, hnear₂, hnear₃, hsep₁₂, hsep₁₃, hsep₂₃, hreg⟩ := hwit p hp
    refine ⟨f b₁, ⟨b₁, hb₁, rfl⟩, f b₂, ⟨b₂, hb₂, rfl⟩,
      f b₃, ⟨b₃, hb₃, rfl⟩, τ₁, hτ₁, τ₂, hτ₂, τ₃, hτ₃, ?_⟩
    dsimp only [f]
    rw [eval_pderiv_unitTest L ha.ne']
    simpa only [basePt, residualCoeff, Matrix.cons_val] using
      (show (∀ i, |basePt b₁ τ₁ i - p i| ≤ δ) ∧
        (∀ i, |basePt b₂ τ₂ i - p i| ≤ δ) ∧
        (∀ i, |basePt b₃ τ₃ i - p i| ≤ δ) ∧
        θ ≤ |b₁ 3 - b₂ 3| ∧ θ ≤ |b₁ 3 - b₃ 3| ∧ θ ≤ |b₂ 3 - b₃ 3| ∧
        K⁻¹ ≤ |eval (point (residualCoeff L 1 b₁) τ₁) (pderiv (3 : Fin 4) G)| from
        ⟨hnear₁, hnear₂, hnear₃, hsep₁₂, hsep₁₃, hsep₂₃, hreg⟩)
  obtain ⟨Ls, hLs⟩ := label_palette K 1 q g ε θ δ lam t₀ box (unitTest a G)
    (f '' SA) (f '' SB) (f '' SW) E₀ hK (by norm_num) hq hq1 hgq hg0 hε hεq
    hθ hθ1 hδ hlam hlam1 ht₀ hc ((residualLift_degree _ _ _).trans hG)
    hbox' (image_mono hBA) (image_mono hWB) hfit' hW' hE₀ hδq hvol hwit'
    Cs hCs hCs0 hs1 hs2 hs3
  let Lf : Fin 3 → Fin 4 → ℝ := fun u i => L i + a * Ls u i
  refine ⟨Lf, ?_⟩
  intro b hb hregular
  have hregular' : ∃ τ ∈ Icc t₀ (t₀ + q),
      K⁻¹ ≤ |eval (point (f b) τ) (pderiv (3 : Fin 4) (unitTest a G))| := by
    obtain ⟨τ, hτ, hreg⟩ := hregular
    refine ⟨τ, hτ, ?_⟩
    simpa only [f, eval_pderiv_unitTest L ha.ne'] using hreg
  obtain ⟨u, hu⟩ := hLs (f b) ⟨b, hb, rfl⟩ hregular'
  refine ⟨u, ?_⟩
  intro t ht
  have hgap : point b t 3 - eval (point b t) (affineBase (Lf u)) =
      a * (point (f b) t 3 -
        (Ls u 0 + Ls u 1 * t + Ls u 2 * point (f b) t 1 + Ls u 3 * point (f b) t 2)) := by
    simp [point, affineBase, Lf, f, residualCoeff]
    field_simp [ha.ne']
    ring
  rw [hgap, abs_mul, abs_of_pos ha]
  exact (mul_le_mul_of_nonneg_left (hu t ht) ha.le).trans_eq (by rw [mul_one, mul_comm])

end

end Submission.Obl.k4_contact_regular_quadratic_reconstruction.ShiftedPalette
