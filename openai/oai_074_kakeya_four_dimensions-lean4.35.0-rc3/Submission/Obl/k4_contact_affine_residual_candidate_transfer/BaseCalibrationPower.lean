import Submission.Obl.k4_contact_affine_residual_candidate_transfer.CoefficientNumerics
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval

namespace Submission.Obl.k4_contact_affine_residual_candidate_transfer

open MeasureTheory Set Filter MvPolynomial

/-- Uniform power absorption of mesh calibration on all original sublaws.
Only the original base-cell ceilings and base support enter this estimate. -/
theorem source_base_polynomial_power_bound {Ω : Type} [MeasurableSpace Ω]
    (N K : ℕ → ℝ) (μ : ℕ → Measure Ω) (Z : ℕ → Ω → Fin 3 → ℝ)
    (hN : ∀ k, 2 ≤ N k) (hNt : Tendsto N atTop atTop)
    (hK : ∀ k, 1 ≤ K k)
    (hsub : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, K k ≤ N k ^ ε)
    (hfinite : ∀ k, IsFiniteMeasure (μ k)) (hZ : ∀ k, Measurable (Z k))
    (hsupport : ∀ k, ∀ᵐ x ∂μ k, ∀ i, |Z k x i| ≤ K k)
    (hbase : ∀ r : ℝ, 0 < r → ∀ᶠ k in atTop, ∀ q : Fin 3 → ℤ,
      μ k {x | (fun i : Fin 3 => ⌊Z k x i / N k ^ (-r)⌋) = q} ≤
        ENNReal.ofReal (((2 * K k + 5) * K k) * (N k ^ (-r)) ^ (3 : ℕ)))
    (hcal : ∃ C : ℝ, 1 ≤ C ∧ ∀ (τ : Measure Ω) [IsFiniteMeasure τ]
      (z : Ω → Fin 3 → ℝ), Measurable z → ∀ K β m E δ : ℝ,
      1 ≤ K → 0 < β → 0 < m → 0 ≤ E → 0 < δ →
      C * (1 + K) ^ C * (1 + β / m) ^ (6 : ℕ) * δ ≤ (1 : ℝ) / 2 →
      ENNReal.ofReal m ≤ τ univ →
      (∀ q : Fin 3 → ℤ, τ {x | (fun i : Fin 3 => ⌊z x i / δ⌋) = q} ≤
        ENNReal.ofReal (β * δ ^ (3 : ℕ))) →
      ∀ G : MvPolynomial (Fin 3) ℝ, G.totalDegree ≤ 2 →
      (∀ᵐ x ∂τ, (∀ i, |z x i| ≤ K) ∧ |eval (z x) G| ≤ E) →
      ∀ e, |G.coeff e| ≤ C * (1 + K) ^ C * (1 + β / m) ^ (6 : ℕ) * E)
    {B E : ℝ} (hB : 0 ≤ B) (hE : 0 ≤ E) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ k in atTop, ∀ (τ : Measure Ω), τ ≤ μ k →
      ENNReal.ofReal (N k ^ (-B)) ≤ τ univ →
      ∀ G : MvPolynomial (Fin 3) ℝ, G.totalDegree ≤ 2 →
      (∀ᵐ x ∂τ, |eval (Z k x) G| ≤ N k ^ E) → ∀ e, |G.coeff e| ≤ N k ^ R := by
  obtain ⟨C, hC, hcal⟩ := hcal
  have hC₀ : 0 ≤ C := by linarith
  let r₀ : ℝ := 1 + (B + 6) * C + (B + 6) * 6
  have hr₀ : 1 ≤ r₀ := by
    dsimp [r₀]
    nlinarith [mul_nonneg (by linarith : 0 ≤ B + 6) hC₀]
  have hrmesh : 0 < r₀ + 1 := by linarith
  refine ⟨r₀ + E, by linarith, ?_⟩
  filter_upwards [hbase (r₀ + 1) hrmesh, hsub 1 (by norm_num),
    hNt.eventually (eventually_ge_atTop C)] with k hbasek hKN hCN
  intro τ hτ hmass G hG htrace
  have hN₀ : 0 < N k := lt_of_lt_of_le (by norm_num) (hN k)
  have hN₁ : 1 ≤ N k := le_trans (by norm_num) (hN k)
  have hK₀ : 0 < K k := lt_of_lt_of_le (by norm_num) (hK k)
  have hKN' : K k ≤ N k := by simpa only [Real.rpow_one] using hKN
  let β : ℝ := (2 * K k + 5) * K k
  let m : ℝ := N k ^ (-B)
  let δ : ℝ := N k ^ (-(r₀ + 1))
  let A : ℝ := C * (1 + K k) ^ C * (1 + β / m) ^ (6 : ℕ)
  have hβ : 0 < β := by dsimp [β]; positivity
  have hm : 0 < m := Real.rpow_pos_of_pos hN₀ _
  have hδ : 0 < δ := Real.rpow_pos_of_pos hN₀ _
  have hratio : β / m ≤ N k ^ (B + 5) :=
    native_base_ratio_power_bound (hN k) (hK k) hKN'
  have hKNbig : K k ≤ N k ^ (B + 5) := by
    apply hKN'.trans
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith : (1 : ℝ) ≤ B + 5)
  have hA : A ≤ N k ^ r₀ := by
    have hh := mesh_multiplier_bound (B := B + 5) (hN k) hC hCN hK₀.le
      (by positivity) (by linarith) hKNbig hratio
    have he : 1 + ((B + 5) + 1) * C + ((B + 5) + 1) * 6 = r₀ := by
      dsimp [r₀]
      ring
    simpa only [he] using hh
  have hsmall : A * δ ≤ 1 / 2 := calibration_absorption (hN k) hδ.le hA
    (by dsimp [δ]; apply Real.rpow_le_rpow_of_exponent_le hN₁; linarith)
  have := hfinite k
  have := isFiniteMeasure_of_le (μ k) hτ
  have hgood : ∀ᵐ x ∂τ, (∀ i, |Z k x i| ≤ K k) ∧ |eval (Z k x) G| ≤ N k ^ E := by
    filter_upwards [ae_mono hτ (hsupport k), htrace] with x hx ht
    exact ⟨hx, ht⟩
  have hcoeff := hcal τ (Z k) (hZ k) (K k) β m (N k ^ E) δ
    (hK k) hβ hm (Real.rpow_nonneg hN₀.le _) hδ hsmall hmass
    (fun q => (hτ _).trans (hbasek q)) G hG hgood
  intro e
  calc
    _ ≤ A * N k ^ E := hcoeff e
    _ ≤ N k ^ r₀ * N k ^ E :=
      mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg hN₀.le _)
    _ = _ := (Real.rpow_add hN₀ r₀ E).symm

end Submission.Obl.k4_contact_affine_residual_candidate_transfer
