import Mathlib
import Submission.Obl.br3_symbol_dyadic_decomposition.ShellAmplitude

/-!
# The dyadic decomposition of a kernel with endpoint symbols

Our own code (session x0005). Given a bounded continuous kernel `K` which, for `‖x‖ ≥ 1`, is
`c (e^{2πi‖x‖} b₊(‖x‖) + e^{-2πi‖x‖} b₋(‖x‖))` with symbols `b_±` of order `-2-δ`, we write
`K = K₀ + ∑ₙ (H₊ₙ + H₋ₙ)` with `K₀ = K φ` and the shells
`H_{±,n}(x) = λ^{-2-δ} e^{±2πi‖x‖} a_{±,n}(x/λ)`, `λ = 2^{n+1}`, whose amplitudes are admissible
for the unit-shell hypothesis with λ-uniform derivative bounds (`ShellAmplitude.lean`).
This is the frozen statement of o013 (`br3_symbol_dyadic_decomposition`).
-/

open MeasureTheory Set Metric Filter Topology
open scoped ContDiff Nat

namespace Submission.Obl.br3_symbol_dyadic_decomposition

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- Symbol bounds survive multiplication by a constant. -/
theorem symbol_const_mul {δ : ℝ} {b : ℝ → ℂ} (c : ℂ)
    (hsym : ∀ j : ℕ, ∃ C : ℝ, ∀ R : ℝ, 1 ≤ R →
      ‖iteratedDeriv j b R‖ ≤ C * R ^ (-2 - δ - (j : ℝ))) :
    ∀ j : ℕ, ∃ C : ℝ, ∀ R : ℝ, 1 ≤ R →
      ‖iteratedDeriv j (fun R => c * b R) R‖ ≤ C * R ^ (-2 - δ - (j : ℝ)) := by
  intro j
  obtain ⟨C, hC⟩ := hsym j
  refine ⟨‖c‖ * C, fun R hR => ?_⟩
  rw [iteratedDeriv_const_mul_field, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC R hR) (norm_nonneg c)

/-- The two shells at `λ = 2^{n+1}` add up to `K ψ(x/λ)`. -/
theorem shell_pair_eq {δ : ℝ} (c : ℂ) (bp bm : ℝ → ℂ) (K : E3 → ℂ)
    (hK : ∀ x : E3, 1 ≤ ‖x‖ → K x = c * (Complex.exp (2 * Real.pi * Complex.I * (‖x‖ : ℂ)) *
      bp ‖x‖ + Complex.exp (-(2 * Real.pi * Complex.I * (‖x‖ : ℂ))) * bm ‖x‖))
    (n : ℕ) (x : E3) :
    ((((2 : ℝ) ^ (n + 1)) ^ (-2 - δ) : ℝ) : ℂ) *
        Complex.exp ((1 : ℂ) * (2 * Real.pi * Complex.I * (‖x‖ : ℂ))) *
        shellAmp δ ((2 : ℝ) ^ (n + 1)) (fun R => c * bp R) (((2 : ℝ) ^ (n + 1))⁻¹ • x) +
      ((((2 : ℝ) ^ (n + 1)) ^ (-2 - δ) : ℝ) : ℂ) *
        Complex.exp ((-1 : ℂ) * (2 * Real.pi * Complex.I * (‖x‖ : ℂ))) *
        shellAmp δ ((2 : ℝ) ^ (n + 1)) (fun R => c * bm R) (((2 : ℝ) ^ (n + 1))⁻¹ • x) =
      K x * (psiCut (((2 : ℝ) ^ (n + 1))⁻¹ • x) : ℂ) := by
  set lam : ℝ := (2 : ℝ) ^ (n + 1) with hlam
  have hlam0 : 0 < lam := by positivity
  have hlam2 : 2 ≤ lam := by
    rw [hlam]
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hnorm : lam * ‖lam⁻¹ • x‖ = ‖x‖ := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hlam0.le, ← mul_assoc,
      mul_inv_cancel₀ hlam0.ne', one_mul]
  have hpow : ((lam ^ (-2 - δ) : ℝ) : ℂ) * ((lam ^ (2 + δ) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add hlam0]
    norm_num
  by_cases hpsi : psiCut (lam⁻¹ • x) = 0
  · simp [shellAmp, hpsi]
  have hx : 1 ≤ ‖x‖ := by
    have h1 : 1 / 2 < ‖lam⁻¹ • x‖ := by
      by_contra h
      exact hpsi (psiCut_eq_zero_of_le (not_lt.mp h))
    rw [← hnorm]
    nlinarith
  rw [hK x hx]
  simp only [shellAmp, hnorm, one_mul, neg_one_mul]
  linear_combination (c * (Complex.exp (2 * Real.pi * Complex.I * (‖x‖ : ℂ)) * bp ‖x‖ +
    Complex.exp (-(2 * Real.pi * Complex.I * (‖x‖ : ℂ))) * bm ‖x‖) *
    (psiCut (lam⁻¹ • x) : ℂ)) * hpow

end Submission.Obl.br3_symbol_dyadic_decomposition

open Submission.Obl.br3_symbol_dyadic_decomposition in
/-- **o013** (`br3_symbol_dyadic_decomposition`). -/
theorem Submission.br3_symbol_dyadic_decomposition : ∀ δ : ℝ, 0 < δ → ∀ (c : ℂ) (bp bm : ℝ → ℂ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) bp → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) bm → (∀ j : ℕ, ∃ C : ℝ, ∀ R : ℝ, 1 ≤ R → ‖iteratedDeriv j bp R‖ ≤ C * R ^ (-2 - δ - (j : ℝ)) ∧ ‖iteratedDeriv j bm R‖ ≤ C * R ^ (-2 - δ - (j : ℝ))) → ∀ K : EuclideanSpace ℝ (Fin 3) → ℂ, Continuous K → (∃ B : ℝ, ∀ x : EuclideanSpace ℝ (Fin 3), ‖K x‖ ≤ B) → (∀ x : EuclideanSpace ℝ (Fin 3), 1 ≤ ‖x‖ → K x = c * (Complex.exp (2 * Real.pi * Complex.I * (‖x‖ : ℂ)) * bp ‖x‖ + Complex.exp (-(2 * Real.pi * Complex.I * (‖x‖ : ℂ))) * bm ‖x‖)) → ∃ (M : ℕ → ℝ) (K0 : EuclideanSpace ℝ (Fin 3) → ℂ) (a H : Bool → ℕ → EuclideanSpace ℝ (Fin 3) → ℂ), MeasureTheory.Integrable K0 MeasureTheory.volume ∧ (∀ (s : Bool) (n : ℕ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (a s n) ∧ tsupport (a s n) ⊆ {z : EuclideanSpace ℝ (Fin 3) | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} ∧ (∀ (k : ℕ) (z : EuclideanSpace ℝ (Fin 3)), ‖iteratedFDeriv ℝ k (a s n) z‖ ≤ M k)) ∧ (∀ (s : Bool) (n : ℕ) (x : EuclideanSpace ℝ (Fin 3)), H s n x = ((((2 : ℝ) ^ (n + 1)) ^ (-2 - δ) : ℝ) : ℂ) * Complex.exp ((if s then (1 : ℂ) else -1) * (2 * Real.pi * Complex.I * (‖x‖ : ℂ))) * (a s n) (((2 : ℝ) ^ (n + 1))⁻¹ • x)) ∧ (∀ (s : Bool) (n : ℕ), Continuous (H s n) ∧ HasCompactSupport (H s n)) ∧ (∀ x : EuclideanSpace ℝ (Fin 3), Filter.Tendsto (fun N : ℕ => (K0 x + ∑ n ∈ Finset.range N, (H true n x + H false n x))) Filter.atTop (nhds (K x))) ∧ (∃ B : ℝ, ∀ (N : ℕ) (x : EuclideanSpace ℝ (Fin 3)), ‖(K0 x + ∑ n ∈ Finset.range N, (H true n x + H false n x))‖ ≤ B) := by
  intro δ hδ c bp bm hbp hbm hsym K hKc hKb hK
  have hsymp : ∀ j : ℕ, ∃ C : ℝ, ∀ R : ℝ, 1 ≤ R →
      ‖iteratedDeriv j bp R‖ ≤ C * R ^ (-2 - δ - (j : ℝ)) := fun j => by
    obtain ⟨C, hC⟩ := hsym j
    exact ⟨C, fun R hR => (hC R hR).1⟩
  have hsymm : ∀ j : ℕ, ∃ C : ℝ, ∀ R : ℝ, 1 ≤ R →
      ‖iteratedDeriv j bm R‖ ≤ C * R ^ (-2 - δ - (j : ℝ)) := fun j => by
    obtain ⟨C, hC⟩ := hsym j
    exact ⟨C, fun R hR => (hC R hR).2⟩
  have hcbp : ContDiff ℝ ∞ (fun R => c * bp R) := contDiff_const.mul hbp
  have hcbm : ContDiff ℝ ∞ (fun R => c * bm R) := contDiff_const.mul hbm
  obtain ⟨Mp, hMp⟩ := shellAmp_uniform hδ hcbp (symbol_const_mul c hsymp)
  obtain ⟨Mm, hMm⟩ := shellAmp_uniform hδ hcbm (symbol_const_mul c hsymm)
  -- the data
  let lam : ℕ → ℝ := fun n => (2 : ℝ) ^ (n + 1)
  have hlam2 : ∀ n, 2 ≤ lam n := fun n => by
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hlam0 : ∀ n, 0 < lam n := fun n => by positivity
  let a : Bool → ℕ → EuclideanSpace ℝ (Fin 3) → ℂ := fun s n =>
    shellAmp δ (lam n) (if s then (fun R => c * bp R) else (fun R => c * bm R))
  let H : Bool → ℕ → EuclideanSpace ℝ (Fin 3) → ℂ := fun s n x =>
    ((((2 : ℝ) ^ (n + 1)) ^ (-2 - δ) : ℝ) : ℂ) *
      Complex.exp ((if s then (1 : ℂ) else -1) * (2 * Real.pi * Complex.I * (‖x‖ : ℂ))) *
      (a s n) (((2 : ℝ) ^ (n + 1))⁻¹ • x)
  let K0 : EuclideanSpace ℝ (Fin 3) → ℂ := fun x => K x * (phiCut x : ℂ)
  have hphiC : Continuous fun x : EuclideanSpace ℝ (Fin 3) => (phiCut x : ℂ) :=
    Complex.continuous_ofReal.comp phiCut_contDiff.continuous
  have hphiS : HasCompactSupport fun x : EuclideanSpace ℝ (Fin 3) => (phiCut x : ℂ) :=
    phiCut_hasCompactSupport.comp_left Complex.ofReal_zero
  -- partial sums
  have hpartial : ∀ (N : ℕ) (x : EuclideanSpace ℝ (Fin 3)), K0 x + ∑ n ∈ Finset.range N, (H true n x + H false n x) =
      K x * (phiCut (((2 : ℝ) ^ N)⁻¹ • x) : ℂ) := by
    intro N x
    have hpair : ∀ n, H true n x + H false n x = K x * (psiCut (((2 : ℝ) ^ (n + 1))⁻¹ • x) : ℂ) :=
      fun n => shell_pair_eq c bp bm K hK n x
    rw [Finset.sum_congr rfl fun n _ => hpair n, ← Finset.mul_sum, phiCut_telescope x N]
    simp only [K0, Complex.ofReal_add, Complex.ofReal_sum]
    ring
  obtain ⟨B, hB⟩ := hKb
  refine ⟨fun k => max (Mp k) (Mm k), K0, a, H, ?_, ?_, fun s n x => rfl, ?_, ?_, ?_⟩
  · -- `K₀ = K φ` is integrable
    exact (hKc.mul hphiC).integrable_of_hasCompactSupport hphiS.mul_left
  · intro s n
    cases s
    · obtain ⟨h1, h2, h3⟩ := hMm (lam n) (hlam2 n)
      exact ⟨h1, h2, fun k z => (h3 k z).trans (le_max_right _ _)⟩
    · obtain ⟨h1, h2, h3⟩ := hMp (lam n) (hlam2 n)
      exact ⟨h1, h2, fun k z => (h3 k z).trans (le_max_left _ _)⟩
  · intro s n
    have hac : ContDiff ℝ ∞ (a s n) := by
      cases s
      · exact (hMm (lam n) (hlam2 n)).1
      · exact (hMp (lam n) (hlam2 n)).1
    have has : HasCompactSupport (a s n) :=
      isCompact_annulus.of_isClosed_subset (isClosed_tsupport _)
        (tsupport_shellAmp_subset δ (lam n) _)
    constructor
    · apply Continuous.mul
      · exact continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul (continuous_const.mul
            (Complex.continuous_ofReal.comp continuous_norm))))
      · exact hac.continuous.comp (continuous_const_smul _)
    · have h := has.comp_smul (inv_ne_zero (hlam0 n).ne')
      exact h.mul_left
  · intro x
    have hev : ∀ᶠ N : ℕ in atTop,
        K0 x + ∑ n ∈ Finset.range N, (H true n x + H false n x) = K x := by
      filter_upwards [phiCut_dilate_eventually_one x] with N hN
      rw [hpartial N x, hN, Complex.ofReal_one, mul_one]
    exact tendsto_const_nhds.congr' (hev.mono fun N hN => hN.symm)
  · refine ⟨B, fun N x => ?_⟩
    rw [hpartial N x, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (phiCut_nonneg _)]
    calc ‖K x‖ * phiCut (((2 : ℝ) ^ N)⁻¹ • x) ≤ ‖K x‖ * 1 :=
          mul_le_mul_of_nonneg_left (phiCut_le_one _) (norm_nonneg _)
      _ ≤ B := by rw [mul_one]; exact hB x

