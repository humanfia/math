import Submission.Obl.br3_selected_profile_affine_block_laws.AffineGridRecovery
import Submission.Obl.br3_selected_profile_affine_block_laws.NestedSurpriseComparison
import Submission.Obl.br3_selected_profile_affine_block_laws.HomogeneousRecovery
import Submission.Obl.br3_isotropic_uniform_rate_gap.NestedGrid
import Submission.Obl.br3_selected_profile_affine_block_laws.ScalarClock
import Submission.Lib.BR3DepthProfiles.PrecisionDiagonal

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Set PhysicalProfile
open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3Homogenization.ProfileSelection
open Submission.Lib.BR3Homogenization.FiniteObservations (surprise)
open Submission.Obl.br3_isotropic_uniform_rate_gap
open scoped Topology Classical

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace PhysicalProfile

noncomputable def floorParameterDepthLevel (ρ a : ℝ) : ℕ :=
  ⌊a * (Real.log (1 / ρ) / Real.log 2)⌋₊

noncomputable def floorDyadicObservation {Ω : Type*} [Fintype Ω] {d : ℕ}
    (ρ a : ℝ) (value : Ω → Fin d → ℝ) :=
  finiteGridTag (fun ω j => scalarPrefix 2 (floorParameterDepthLevel ρ a) (value ω j))

noncomputable def ceilDyadicObservation {Ω : Type*} [Fintype Ω] {d : ℕ}
    (ρ a : ℝ) (value : Ω → Fin d → ℝ) :=
  finiteGridTag (fun ω j => scalarDepthBin ρ a (value ω j))

/-- Floor and ceiling clocks differ by at most one binary digit. -/
theorem floor_ceil_parameter_levels (ρ a : ℝ) :
    floorParameterDepthLevel ρ a ≤ parameterDepthLevel ρ a ∧
    parameterDepthLevel ρ a ≤ floorParameterDepthLevel ρ a + 1 :=
  ⟨Nat.floor_le_ceil _, Nat.ceil_le_floor_add_one _⟩

theorem floorParameterDepthLevel_mono {ρ a b : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hab : a ≤ b) :
    floorParameterDepthLevel ρ a ≤ floorParameterDepthLevel ρ b := by
  apply Nat.floor_mono
  apply mul_le_mul_of_nonneg_right hab
  exact div_nonneg (Real.log_nonneg ((one_le_div hρ).mpr hρ1))
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le

/-- Both finite dyadic observation families are nested, including
boundary atoms and negative parameter values. -/
theorem floorDyadicObservation_factors {Ω : Type*} [Fintype Ω] {d : ℕ}
    (value : Ω → Fin d → ℝ) {ρ a b : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hab : a ≤ b) :
    Function.FactorsThrough (floorDyadicObservation ρ a value)
      (floorDyadicObservation ρ b value) := by
  intro ω ω' h
  apply Subtype.ext
  funext j
  exact scalarPrefix_nested (by norm_num : 0 < 2)
    (floorParameterDepthLevel_mono hρ hρ1 hab) (congrFun (congrArg Subtype.val h) j)

theorem ceilDyadicObservation_factors {Ω : Type*} [Fintype Ω] {d : ℕ}
    (value : Ω → Fin d → ℝ) {ρ a b : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hab : a ≤ b) :
    Function.FactorsThrough (ceilDyadicObservation ρ a value)
      (ceilDyadicObservation ρ b value) := by
  intro ω ω' h
  apply Subtype.ext
  funext j
  exact scalarDepthBin_nesting hρ hρ1 hab (congrFun (congrArg Subtype.val h) j)

/-- Uniform recovery of floor- and ceiling-clock parameter vectors,
conditional on any unchanged finite original parent. -/
theorem floor_ceil_dyadic_recovery {Ω P : Type*} [Fintype Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [Fintype P] [MeasurableSpace P] [MeasurableSingletonClass P] {d : ℕ}
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (parent : Ω → P) (value : Ω → Fin d → ℝ) (ρ a : ℝ) :
    conditional μ (fun ω => (parent ω, floorDyadicObservation ρ a value ω))
        (fun ω => (parent ω, ceilDyadicObservation ρ a value ω)) ≤ (d : ℝ) * Real.log 3 ∧
    conditional μ (fun ω => (parent ω, ceilDyadicObservation ρ a value ω))
        (fun ω => (parent ω, floorDyadicObservation ρ a value ω)) ≤ (d : ℝ) * Real.log 5 := by
  let c := parameterDepthLevel ρ a
  let f := floorParameterDepthLevel ρ a
  let s := fun _ : Fin d => ((2 : ℝ) ^ c)⁻¹
  let t := fun _ : Fin d => ((2 : ℝ) ^ f)⁻¹
  have hc : 0 < (2 : ℝ) ^ c := pow_pos (by norm_num) _
  have hf : 0 < (2 : ℝ) ^ f := pow_pos (by norm_num) _
  have hpow : (2 : ℝ) ^ f ≤ (2 : ℝ) ^ c :=
    pow_le_pow_right₀ (by norm_num) (floor_ceil_parameter_levels ρ a).1
  have hpow' : (2 : ℝ) ^ c ≤ (2 : ℝ) ^ (f + 1) :=
    pow_le_pow_right₀ (by norm_num) (floor_ceil_parameter_levels ρ a).2
  have hlo : ((2 : ℝ) ^ c)⁻¹ ≤ ((2 : ℝ) ^ f)⁻¹ := (inv_le_inv₀ hc hf).mpr hpow
  have hhi : ((2 : ℝ) ^ f)⁻¹ ≤ 2 * ((2 : ℝ) ^ c)⁻¹ := by
    have hx : (1 : ℝ) / 2 ^ f ≤ 2 / 2 ^ c := (div_le_div_iff₀ hf hc).mpr
      (by simpa only [one_mul, pow_succ, mul_comm] using hpow')
    simpa only [one_div, div_eq_mul_inv, one_mul] using hx
  have H := affineGrid_recovery_entropy μ parent (fun _ _ => 0) value value s t (fun _ => 1)
    (fun _ => inv_pos.mpr hc) (fun _ => inv_pos.mpr hf) (fun _ => by norm_num)
    0 2 (fun _ _ => by simp) (fun _ => by simpa only [one_mul] using hlo)
    (fun _ => by simpa only [one_mul, Nat.cast_ofNat] using hhi)
  have hleft : (fun ω j => (⌊value ω j / s j⌋ : ℤ)) =
      (fun ω j => scalarDepthBin ρ a (value ω j)) := by
    funext ω j
    simp only [s, c, scalarDepthBin, div_inv_eq_mul, mul_comm]
  have hright : (fun ω j => (⌊value ω j / t j⌋ : ℤ)) =
      (fun ω j => scalarPrefix 2 (floorParameterDepthLevel ρ a) (value ω j)) := by
    funext ω j
    simp only [t, f, scalarPrefix, Nat.cast_ofNat, div_inv_eq_mul, mul_comm]
  dsimp only at H
  rw [hleft, hright] at H
  simpa only [floorDyadicObservation, ceilDyadicObservation, Nat.reduceAdd, Nat.reduceMul,
    Nat.cast_ofNat] using H

/-- Transferring conditional child surprises from ceiling to floor
levels costs a constant, independent of the original parent and scales. -/
theorem floor_ceil_nested_surprise_difference_le
    {Ω P : Type*} [Fintype Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [Fintype P] [MeasurableSpace P] [MeasurableSingletonClass P] {d : ℕ}
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (parent : Ω → P) (value : Ω → Fin d → ℝ)
    {ε ρ a b : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hab : a ≤ b) :
    (∑ ω, p ω * |surprise ε p
      (fun z => (parent z, floorDyadicObservation ρ a value z)) (floorDyadicObservation ρ b value) ω -
      surprise ε p (fun z => (parent z, ceilDyadicObservation ρ a value z))
        (ceilDyadicObservation ρ b value) ω|) ≤
        (2 * (d : ℝ) * (Real.log 3 + Real.log 5)) / Real.log (1 / ε) := by
  haveI := tableMeasure_probability p hp hp1
  have hrec (q : ℝ) := floor_ceil_dyadic_recovery (tableMeasure p) parent value ρ q
  have hbound := normalized_nested_surprise_mean_difference_le p hp parent
    (floorDyadicObservation ρ a value) (floorDyadicObservation ρ b value)
    (ceilDyadicObservation ρ a value) (ceilDyadicObservation ρ b value)
    (floorDyadicObservation_factors value hρ hρ1 hab)
    (ceilDyadicObservation_factors value hρ hρ1 hab)
    (Real.log_pos ((one_lt_div hε).mpr hε1))
  have hcost := add_le_add (add_le_add (hrec b).1 (hrec b).2)
    (add_le_add (hrec a).1 (hrec a).2)
  simp only [conditional_tableMeasure_eq_obs p hp hp1, obsConditional_canonical] at hcost
  have hcost' : _ ≤ 2 * (d : ℝ) * (Real.log 3 + Real.log 5) := hcost.trans_eq (by ring)
  simp only [obsConditional_canonical] at hbound
  exact hbound.trans (div_le_div_of_nonneg_right hcost'
    (Real.log_pos ((one_lt_div hε).mpr hε1)).le)

end PhysicalProfile

/-- Conditional homogeneity survives the change from the ceiling
clock to the floor clock on the original laws. -/
theorem homogeneous_floor_dyadic_of_ceil
    {Ω P : ℕ → Type*} [∀ l, Fintype (Ω l)] [∀ l, Nonempty (Ω l)]
    [∀ l, MeasurableSpace (Ω l)] [∀ l, MeasurableSingletonClass (Ω l)]
    [∀ l, Fintype (P l)] [∀ l, MeasurableSpace (P l)]
    [∀ l, MeasurableSingletonClass (P l)] {d : ℕ}
    (ε ρ : ℕ → ℝ) (p : ∀ l, Ω l → ℝ) (parent : ∀ l, Ω l → P l)
    (value : ∀ l, Ω l → Fin d → ℝ)
    (hp : ∀ l ω, 0 ≤ p l ω) (hp1 : ∀ l, ∑ ω, p l ω = 1)
    (hε : ∀ l, 0 < ε l) (hε1 : ∀ l, ε l < 1) (hlim : Tendsto ε atTop (𝓝 0))
    (hρ : ∀ l, 0 < ρ l) (hρ1 : ∀ l, ρ l ≤ 1) {a b α : ℝ} (hab : a ≤ b)
    (H : Homogeneous ε p
      (fun l ω => (parent l ω, ceilDyadicObservation (ρ l) a (value l) ω))
      (fun l => ceilDyadicObservation (ρ l) b (value l)) α) :
    Homogeneous ε p
      (fun l ω => (parent l ω, floorDyadicObservation (ρ l) a (value l) ω))
      (fun l => floorDyadicObservation (ρ l) b (value l)) α := by
  apply homogeneous_of_surprise_difference ε p _ _ _ _ hp hp1 hε hε1 H
  apply squeeze_zero
    (fun l => sum_nonneg fun ω _ => mul_nonneg (hp l ω) (abs_nonneg _))
    (fun l => floor_ceil_nested_surprise_difference_le (p l) (hp l) (hp1 l)
      (parent l) (value l) (hε l) (hε1 l) (hρ l) (hρ1 l) hab)
    (show Tendsto (fun l => (2 * (d : ℝ) * (Real.log 3 + Real.log 5)) /
      Real.log (1 / ε l)) atTop (𝓝 (0 : ℝ)) from
      tendsto_const_nhds.div_atTop (Submission.Lib.BR3DepthProfiles.log_precision_tendsto hε hlim))

end Submission.Obl.br3_selected_profile_affine_block_laws
