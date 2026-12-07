module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Poincare.Geometrization.Chapter04.LocalRoughDimension

@[expose] public section

/-!
# GC blueprint, Chapter 4: polynomial packing and rough dimension

This file supplies the final analytic step of AC33.  A small-scale packing
bound of degree `m` has vanishing rough `b`-volume for every `b > m`, hence
rough dimension at most `m`.  The source's `(A + B / ε)^m` bound and the
integer-ceiling bound from a finite Euclidean grid both reduce to a constant
multiple of `ε⁻ᵐ`.  No completeness or compactness of the source is assumed.
-/

open Filter Set
open scoped ENNReal NNReal Topology

namespace Poincare.Geometrization.Chapter04

noncomputable section

/-- Multiplying a degree-`m` inverse-power bound by `εᵇ` leaves the
positive power `ε^(b-m)`. -/
theorem scaled_inv_pow_packing_bound
    {ε C b : ℝ} (hε : 0 < ε) (m : ℕ) :
    (ENNReal.ofReal ε).rpow b * ENNReal.ofReal (C / ε ^ m) =
      ENNReal.ofReal (C * ε ^ (b - (m : ℝ))) := by
  rw [ENNReal.rpow_eq_pow, ENNReal.ofReal_rpow_of_pos hε,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hε.le b)]
  congr 1
  rw [Real.rpow_sub hε, Real.rpow_natCast]
  ring

/-- An eventual inverse-polynomial packing bound makes every higher rough
volume vanish.  The coefficient need not be positive: the assertion also
covers a zero packing bound. -/
theorem roughVolume_eq_zero_of_inv_pow_packing
    {X : Type*} [PseudoMetricSpace X] {W : Set X}
    {m : ℕ} {C : ℝ} {b : ℝ≥0} (hb : (m : ℝ) < (b : ℝ))
    (hpack : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      roughPackingNumber W ε ≤ ENNReal.ofReal (C / ε ^ m)) :
    roughVolume W b = 0 := by
  have hpower : 0 < (b : ℝ) - (m : ℝ) := sub_pos.mpr hb
  have hreal : Tendsto (fun ε : ℝ ↦ C * ε ^ ((b : ℝ) - (m : ℝ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hcont : Continuous (fun ε : ℝ ↦ C * ε ^ ((b : ℝ) - (m : ℝ))) :=
      continuous_const.mul (Real.continuous_rpow_const hpower.le)
    simpa only [Real.zero_rpow hpower.ne', mul_zero] using
      (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hmajorant : Tendsto
      (fun ε : ℝ ↦ ENNReal.ofReal (C * ε ^ ((b : ℝ) - (m : ℝ))))
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ≥0∞)) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hreal
  have hscaled : Tendsto
      (fun ε : ℝ ↦ (ENNReal.ofReal ε).rpow (b : ℝ) * roughPackingNumber W ε)
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ≥0∞)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hmajorant (Eventually.of_forall fun _ ↦ bot_le)
    filter_upwards [hpack, self_mem_nhdsWithin] with ε hεpack hε
    calc
      (ENNReal.ofReal ε).rpow (b : ℝ) * roughPackingNumber W ε ≤
          (ENNReal.ofReal ε).rpow (b : ℝ) * ENNReal.ofReal (C / ε ^ m) :=
        mul_le_mul_right hεpack _
      _ = ENNReal.ofReal (C * ε ^ ((b : ℝ) - (m : ℝ))) :=
        scaled_inv_pow_packing_bound hε m
  exact hscaled.limsup_eq

/-- An eventual degree-`m` inverse-polynomial packing bound gives rough
dimension at most `m`. -/
theorem roughDimension_le_of_inv_pow_packing
    {X : Type*} [PseudoMetricSpace X] {W : Set X}
    {m : ℕ} {C : ℝ}
    (hpack : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      roughPackingNumber W ε ≤ ENNReal.ofReal (C / ε ^ m)) :
    roughDimension W ≤ (m : ℝ≥0∞) := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro b hb
  by_cases hbtop : b = ⊤
  · subst b
    exact le_top
  lift b to ℝ≥0 using hbtop with b
  have hbReal : (m : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hvolume : roughVolume W b = 0 :=
    roughVolume_eq_zero_of_inv_pow_packing hbReal hpack
  unfold roughDimension
  exact iInf_le_of_le b (iInf_le_of_le hvolume le_rfl)

/-- On `0 < ε ≤ 1`, the source polynomial is bounded by a single
degree-`m` inverse power. -/
theorem polynomial_packing_bound_le_inv_pow
    {A B ε : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hε : 0 < ε) (hεone : ε ≤ 1) (m : ℕ) :
    (A + B / ε) ^ m ≤ (A + B) ^ m / ε ^ m := by
  have hbase : A + B / ε ≤ (A + B) / ε := by
    apply (le_div_iff₀ hε).2
    have hAε : A * ε ≤ A := by nlinarith
    calc
      (A + B / ε) * ε = A * ε + B := by field_simp
      _ ≤ A + B := add_le_add_left hAε B
  calc
    (A + B / ε) ^ m ≤ ((A + B) / ε) ^ m :=
      pow_le_pow_left₀ (add_nonneg hA (div_nonneg hB hε.le)) hbase m
    _ = (A + B) ^ m / ε ^ m := div_pow _ _ _

/-- The source polynomial bound implies the eventual inverse-power bound
needed by the analytic limit theorem. -/
theorem eventually_inv_pow_packing_of_polynomial_packing
    {X : Type*} [PseudoMetricSpace X] {W : Set X}
    {m : ℕ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hpack : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      roughPackingNumber W ε ≤ ENNReal.ofReal ((A + B / ε) ^ m)) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      roughPackingNumber W ε ≤ ENNReal.ofReal ((A + B) ^ m / ε ^ m) := by
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < 1 :=
    Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
  filter_upwards [self_mem_nhdsWithin, hsmall] with ε hε hεone
  exact (hpack ε hε hεone.le).trans (ENNReal.ofReal_le_ofReal
    (polynomial_packing_bound_le_inv_pow hA hB hε hεone.le m))

/-- Every exponent above the degree of the source polynomial has zero
rough volume. -/
theorem roughVolume_eq_zero_of_polynomial_packing
    {X : Type*} [PseudoMetricSpace X] {W : Set X}
    {m : ℕ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    {b : ℝ≥0} (hb : (m : ℝ) < (b : ℝ))
    (hpack : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      roughPackingNumber W ε ≤ ENNReal.ofReal ((A + B / ε) ^ m)) :
    roughVolume W b = 0 :=
  roughVolume_eq_zero_of_inv_pow_packing hb
    (eventually_inv_pow_packing_of_polynomial_packing hA hB hpack)

/-- **AC33's analytic conclusion:** the source polynomial packing estimate
gives rough dimension at most its degree. -/
theorem roughDimension_le_of_polynomial_packing
    {X : Type*} [PseudoMetricSpace X] {W : Set X}
    {m : ℕ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hpack : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      roughPackingNumber W ε ≤ ENNReal.ofReal ((A + B / ε) ^ m)) :
    roughDimension W ≤ (m : ℝ≥0∞) :=
  roughDimension_le_of_inv_pow_packing
    (eventually_inv_pow_packing_of_polynomial_packing hA hB hpack)

theorem roughDimension_lt_top_of_polynomial_packing
    {X : Type*} [PseudoMetricSpace X] {W : Set X}
    {m : ℕ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hpack : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      roughPackingNumber W ε ≤ ENNReal.ofReal ((A + B / ε) ^ m)) :
    roughDimension W < ⊤ :=
  (roughDimension_le_of_polynomial_packing hA hB hpack).trans_lt (by simp)

/-- The ceiling count from a finite grid is bounded by the source
polynomial with additive constant two. -/
theorem ceil_packing_bound_le_polynomial
    {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) (m : ℕ) :
    (((1 + Nat.ceil (C / ε) : ℕ) : ℝ≥0∞) ^ m) ≤
      ENNReal.ofReal ((2 + C / ε) ^ m) := by
  have hceil : (Nat.ceil (C / ε) : ℝ) < C / ε + 1 :=
    Nat.ceil_lt_add_one (div_nonneg hC hε.le)
  have hbase : ((1 + Nat.ceil (C / ε) : ℕ) : ℝ) ≤ 2 + C / ε := by
    push_cast
    linarith
  have hpow := pow_le_pow_left₀
    (Nat.cast_nonneg (α := ℝ) (1 + Nat.ceil (C / ε))) hbase m
  have h := ENNReal.ofReal_le_ofReal hpow
  simpa only [← Nat.cast_pow, ENNReal.ofReal_natCast] using h

/-- The exact finite-grid ceiling bound gives the same dimension bound. -/
theorem roughDimension_le_of_ceil_packing
    {X : Type*} [PseudoMetricSpace X] {W : Set X}
    {m : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hpack : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      roughPackingNumber W ε ≤ (((1 + Nat.ceil (C / ε) : ℕ) : ℝ≥0∞) ^ m)) :
    roughDimension W ≤ (m : ℝ≥0∞) := by
  apply roughDimension_le_of_polynomial_packing (by norm_num : (0 : ℝ) ≤ 2) hC
  intro ε hε hεone
  exact (hpack ε hε hεone).trans (ceil_packing_bound_le_polynomial hC hε m)

theorem roughDimension_lt_top_of_ceil_packing
    {X : Type*} [PseudoMetricSpace X] {W : Set X}
    {m : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hpack : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      roughPackingNumber W ε ≤ (((1 + Nat.ceil (C / ε) : ℕ) : ℝ≥0∞) ^ m)) :
    roughDimension W < ⊤ :=
  (roughDimension_le_of_ceil_packing hC hpack).trans_lt (by simp)

/-- A subsingleton space has packing number at most one at every scale. -/
theorem roughPackingNumber_le_one_of_subsingleton
    {X : Type*} [PseudoMetricSpace X] [Subsingleton X] (W : Set X) (ε : ℝ) :
    roughPackingNumber W ε ≤ 1 := by
  unfold roughPackingNumber
  refine iSup_le fun s ↦ iSup_le fun _hs ↦ iSup_le fun _hsep ↦ ?_
  exact_mod_cast Finset.card_le_one_of_subsingleton s

/-- The singleton alternative in AC33 has rough dimension zero. -/
theorem roughDimension_eq_zero_of_subsingleton
    {X : Type*} [PseudoMetricSpace X] [Subsingleton X] (W : Set X) :
    roughDimension W = 0 := by
  have h : roughDimension W ≤ ((0 : ℕ) : ℝ≥0∞) := by
    apply roughDimension_le_of_ceil_packing (m := 0) (C := 0) (by norm_num)
    intro ε _hε _hεone
    simpa only [pow_zero] using roughPackingNumber_le_one_of_subsingleton W ε
  have hzero : roughDimension W ≤ 0 := by simpa only [Nat.cast_zero] using h
  exact le_antisymm hzero zero_le

/-- The subsingleton alternative immediately gives finite rough dimension. -/
theorem roughDimension_lt_top_of_subsingleton
    {X : Type*} [PseudoMetricSpace X] [Subsingleton X] (W : Set X) :
    roughDimension W < ⊤ := by
  rw [roughDimension_eq_zero_of_subsingleton]
  exact bot_lt_top

end

end Poincare.Geometrization.Chapter04
