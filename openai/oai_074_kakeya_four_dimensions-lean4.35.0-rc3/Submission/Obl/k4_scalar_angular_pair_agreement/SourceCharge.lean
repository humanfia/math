import Submission.Obl.k4_scalar_angular_pair_agreement.SourceCap
import Submission.Obl.k4_scalar_angular_pair_agreement.PowerBounds

namespace Submission.Obl.k4_scalar_angular_pair_agreement

open Set MeasureTheory
open Submission.Obl.k4_scalar_linear_critical_extremizers.Split
open Submission.Obl.k4_scalar_terminal_chart_packet_extraction

section Charts

variable {p : Code} {B k T n : ℕ} {h θ : ℝ}
  {γ : Fin n → Fin (W p k)} {j : Fin n → Fin (2 ^ T)}
  {A : Fin n → Set (ℕ × (Fin 5 → ℝ))}
  {C : Fin n → Set ((ℕ × (Fin 5 → ℝ)) × ℝ)}
  {u v J : Fin n → ℝ} {P : Fin n → MvPolynomial (Fin 2) ℝ}
  {Λ : Fin (W p k) → ((Fin 2 → ℝ) × ℤ) → Finset (Fin n)}

/-- The normalized fixed-source angular cap is charged to its original true mass. -/
theorem source_bad_known_charge
    (hdata : ChartData p B (L p) (L p) h θ true k T n γ j A C u v J P Λ)
    (hN : 1 ≤ N p k) (hθ : 0 ≤ θ)
    {T₁ : ℕ} (hT : T₁ ≤ T) (b : Fin (2 ^ T₁)) (i : Fin n)
    (hi : I T (j i) ⊆ I T₁ b) {depth a e Sg τ : ℝ}
    (hdepth : 0 ≤ depth) (he : 0 ≤ e)
    (hR : (2 : ℝ) ^ (T - T₁) ≤ 2 * N p k ^ e) (hθe : θ ≤ e / 40)
    (hallow : 3 * e + 9 * depth ≤ a * e)
    (hconst : geometryConstant ≤ N p k ^ (e / 2))
    (Gρ : (((Fin 2 → ℝ) × ℤ) × ℤ) → ENNReal) (hGρ : Measurable Gρ)
    (hmap : (mu p k (γ i)).map (obsG (N p k ^ (-L p)) (N p k ^ (-depth))) =
      ((volume.prod Measure.count).prod Measure.count).withDensity Gρ) :
    ENNReal.ofReal (((2 : ℝ) ^ T)⁻¹ / ((2 : ℝ) ^ T₁)⁻¹) * mu p k (γ i)
      (sourceBadKnownIncidences p k T n γ j A u v P Λ a e T₁ b i \
        {q | ENNReal.ofReal (N p k ^ (-f p (L p) - Sg * depth + τ)) <
          Gρ (obsG (N p k ^ (-L p)) (N p k ^ (-depth)) q)}) ≤
      ENNReal.ofReal (3564 * ((2 : ℝ) ^ (T - T₁)) ^ 3 *
        N p k ^ (4 * θ + τ - Sg * depth)) * mu p k (γ i) (C i) := by
  have hNp : 0 < N p k := lt_of_lt_of_le zero_lt_one hN
  have hw : 0 < N p k ^ (-depth) := Real.rpow_pos_of_pos hNp _
  have hw1 : N p k ^ (-depth) ≤ 1 := by
    calc
      _ ≤ N p k ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN (by linarith)
      _ = 1 := Real.rpow_zero _
  have hR0 : 0 ≤ (2 : ℝ) ^ (T - T₁) := by positivity
  have hR1 : 1 ≤ (2 : ℝ) ^ (T - T₁) := one_le_pow₀ (by norm_num)
  obtain ⟨_, hJ, _, _, _, _, _, _, _, _, _, hfl⟩ := hdata.2.2.2.2.2.1 i
  have hfloor : ENNReal.ofReal (N p k ^ (-f p (L p)) * J i * ((2 : ℝ) ^ T)⁻¹ /
      N p k ^ θ) ≤ mu p k (γ i) (C i) := by
    convert hfl rfl using 1
    congr 1
    field_simp
  have hcap := source_bad_known_mass_le hdata hN hθ hT b i hi hw hw1
    (geometry_power_bound hN he hR0 hR hθe hallow hconst) Gρ hGρ hmap
    (ENNReal.ofReal (N p k ^ (-f p (L p) - Sg * depth + τ)))
  rw [show 2 * (48 * ((2 : ℝ) ^ (T - T₁)) ^ 2 * N p k ^ θ) + 3 =
    96 * ((2 : ℝ) ^ (T - T₁)) ^ 2 * N p k ^ θ + 3 by ring] at hcap
  calc
    _ ≤ ENNReal.ofReal (((2 : ℝ) ^ T)⁻¹ / ((2 : ℝ) ^ T₁)⁻¹) *
        (ENNReal.ofReal (N p k ^ (-f p (L p) - Sg * depth + τ)) *
          (ENNReal.ofReal (96 * ((2 : ℝ) ^ (T - T₁)) ^ 2 * N p k ^ θ + 3) *
            (ENNReal.ofReal (N p k ^ θ) * 6) *
            ENNReal.ofReal (((2 : ℝ) ^ T₁)⁻¹ *
              (2 * ((1 + 2 * (2 : ℝ) ^ (T - T₁)) * (N p k ^ θ * J i)))))) := by
      gcongr
    _ = ENNReal.ofReal ((((2 : ℝ) ^ T)⁻¹ / ((2 : ℝ) ^ T₁)⁻¹) *
        (N p k ^ (-f p (L p) - Sg * depth + τ) *
          (96 * ((2 : ℝ) ^ (T - T₁)) ^ 2 * N p k ^ θ + 3) * (N p k ^ θ * 6) *
          (((2 : ℝ) ^ T₁)⁻¹ *
            (2 * ((1 + 2 * (2 : ℝ) ^ (T - T₁)) * (N p k ^ θ * J i)))))) := by
      repeat rw [ENNReal.ofReal_mul (by positivity)]
      norm_num
      ring
    _ ≤ _ := source_cap_cancel_floor_ennreal hN hθ hR1 hJ.le (by positivity) (by positivity) hfloor

end Charts

end Submission.Obl.k4_scalar_angular_pair_agreement
