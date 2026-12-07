import Submission.Obl.k4_profile_adapted_degree_reduction.ProblemSources
import Submission.Obl.k4_quadratic_atlas_normalization.MassSelection

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open MeasureTheory Set Filter

noncomputable section

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}

/-- The genuine terminal lists bound the total selected source mass without
using the total number of atlas labels. -/
theorem AtlasData.Valid.mask_mass_le_original
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (keep : Fin d.C₂ → Prop) (hH : ∀ w, MeasurableSet (H w)) :
    (d.mask keep).mass ω ν γ H ≤
      (⌈Nk ^ α⌉₊ : ENNReal) * ∑ w, ENNReal.ofReal (ω w) * originalLaw ν E w univ := by
  classical
  have hmask : (d.mask keep).mass ω ν γ H ≤ d.mass ω ν γ H := by
    rw [AtlasData.mass_mask]
    apply Finset.sum_le_sum
    intro b _
    split_ifs
    · exact le_rfl
    · exact zero_le
  have hcap := hd.original_exception_charge hH (fun _ => univ) (fun _ => MeasurableSet.univ)
  exact hmask.trans (by simpa only [AtlasData.mass, inter_univ, originalLaw] using hcap)

/-- A single numerical original budget pays all three preparation deletions. -/
theorem retain_original_prepared_mass {M V total bad budget cutK θ η : ENNReal} {a : ℝ}
    (ha : 0 ≤ a) (hfloor : ENNReal.ofReal a ≤ M) (hM : M ≤ cutK) (htotal : total ≤ 1)
    (hbad : bad ≤ budget)
    (hcover : M ≤ V + cutK * θ * total + cutK * bad + η * M)
    (hbudget : cutK * θ + cutK * budget + η * cutK ≤ ENNReal.ofReal (a / 2)) :
    ENNReal.ofReal (a / 2) ≤ V := by
  apply Submission.Obl.k4_quadratic_atlas_normalization.retain_half_mass
    M V (cutK * θ * total + cutK * bad + η * M) a ha hfloor
    (by simpa only [add_assoc] using hcover)
  calc
    _ ≤ cutK * θ + cutK * budget + η * cutK := by
      exact add_le_add (add_le_add (by simpa only [mul_one] using mul_le_mul' le_rfl htotal)
        (mul_le_mul' le_rfl hbad)) (mul_le_mul' le_rfl hM)
    _ ≤ _ := hbudget

/-- A fixed power margin pays shares, bad density mass, and cell retention
uniformly for every admissible original path constant. -/
theorem preparation_power_budget {N α c κ : ℝ}
    (hN : 1 ≤ N) (hα : 0 ≤ α) (hc : 10 * α ≤ c)
    (hκ : 0 < κ) (hκcap : κ ≤ N ^ α) (hlarge : 512 ≤ N ^ (7 * α)) :
    (⌈N ^ α⌉₊ : ENNReal) * ENNReal.ofReal (N ^ (-10 * α)) +
      (⌈N ^ α⌉₊ : ENNReal) * (2 * ENNReal.ofReal (N ^ (-c))) +
      ENNReal.ofReal (N ^ (-10 * α)) * (⌈N ^ α⌉₊ : ENNReal) ≤
        ENNReal.ofReal (N ^ (-α) * κ⁻¹ / 64) := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hpow : 1 ≤ N ^ α := Real.one_le_rpow hN hα
  have hceil : (⌈N ^ α⌉₊ : ℝ) ≤ 2 * N ^ α := by
    have hh := (Nat.ceil_lt_add_one (Real.rpow_nonneg hN0.le α)).le
    linarith
  have hc' : N ^ (-c) ≤ N ^ (-10 * α) :=
    Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have hprod : N ^ α * N ^ (-10 * α) = N ^ (-9 * α) := by
    rw [← Real.rpow_add hN0]
    congr 1
    ring
  have hmargin : 512 * N ^ (-9 * α) ≤ N ^ (-2 * α) := by
    have hh := mul_le_mul_of_nonneg_right hlarge (Real.rpow_nonneg hN0.le (-9 * α))
    rw [← Real.rpow_add hN0] at hh
    convert hh using 1 <;> congr 1 <;> ring
  have hκinv : N ^ (-α) ≤ κ⁻¹ := by
    rw [Real.rpow_neg hN0.le]
    simpa only [one_div] using one_div_le_one_div_of_le hκ hκcap
  have hfloor : N ^ (-2 * α) ≤ N ^ (-α) * κ⁻¹ := by
    have hh := mul_le_mul_of_nonneg_left hκinv (Real.rpow_nonneg hN0.le (-α))
    rw [← Real.rpow_add hN0] at hh
    convert hh using 1 <;> congr 1 <;> ring
  have hreal : (⌈N ^ α⌉₊ : ℝ) * N ^ (-10 * α) +
      (⌈N ^ α⌉₊ : ℝ) * (2 * N ^ (-c)) +
      N ^ (-10 * α) * (⌈N ^ α⌉₊ : ℝ) ≤ N ^ (-α) * κ⁻¹ / 64 := by
    calc
      _ ≤ 4 * (⌈N ^ α⌉₊ : ℝ) * N ^ (-10 * α) := by
        nlinarith [mul_le_mul_of_nonneg_left hc' (Nat.cast_nonneg ⌈N ^ α⌉₊)]
      _ ≤ 8 * (N ^ α * N ^ (-10 * α)) := by
        nlinarith [mul_le_mul_of_nonneg_right hceil (Real.rpow_nonneg hN0.le (-10 * α))]
      _ = 8 * N ^ (-9 * α) := by rw [hprod]
      _ ≤ N ^ (-2 * α) / 64 := by linarith
      _ ≤ N ^ (-α) * κ⁻¹ / 64 := div_le_div_of_nonneg_right hfloor (by norm_num)
  simpa (disch := positivity) only [ENNReal.ofReal_add, ENNReal.ofReal_mul,
    ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hreal

/-- The numerical margin used above holds eventually along the original N. -/
theorem eventually_preparation_margin {N : ℕ → ℝ} (hN : Tendsto N atTop atTop)
    {α : ℝ} (hα : 0 < α) : ∀ᶠ k in atTop, 512 ≤ N k ^ (7 * α) :=
  ((tendsto_rpow_atTop (by linarith : 0 < 7 * α)).comp hN).eventually (eventually_ge_atTop 512)

end
end Submission.Obl.k4_profile_adapted_degree_reduction
