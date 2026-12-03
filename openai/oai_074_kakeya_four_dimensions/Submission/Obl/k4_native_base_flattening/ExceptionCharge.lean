import Submission.Lib.K4ModelReduction.AveragingComposition
import Submission.Obl.k4_native_grid_profile_extension.DensityEquiv

namespace Submission.Obl.k4_native_base_flattening

open MeasureTheory Set
open Submission.Lib.K4ModelReduction
open scoped ENNReal

/-- An L1 approximation charges both factor-two failures and a lower cutoff.
Only the approximant needs support in `S`; the true density may extend outside it. -/
theorem factor_two_cutoff_charge {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f g : X → ℝ) (hf : Measurable f) (hg : Measurable g)
    (S : Set X) (hS : MeasurableSet S) (hs : ∀ x ∉ S, g x = 0)
    (ε : ℝ) (hε : 0 ≤ ε) :
    μ.withDensity (fun x => ENNReal.ofReal (f x))
        {x | f x < (1 / 2 : ℝ) * g x ∨ 2 * g x < f x ∨ g x < ε} ≤
      2 * densityL1Distance μ f g + ENNReal.ofReal ε * μ S := by
  classical
  let E : Set X := {x | f x < (1 / 2 : ℝ) * g x ∨ 2 * g x < f x ∨ g x < ε}
  have hE : MeasurableSet E :=
    ((measurableSet_lt hf (measurable_const.mul hg)).union
      ((measurableSet_lt (measurable_const.mul hg) hf).union
        (measurableSet_lt hg measurable_const)))
  have hdiff : Measurable (fun x => ENNReal.ofReal |f x - g x|) :=
    ENNReal.measurable_ofReal.comp (hf.sub hg).abs
  have hpoint (x : X) : E.indicator (fun x => ENNReal.ofReal (f x)) x ≤
      2 * ENNReal.ofReal |f x - g x| + ENNReal.ofReal ε * S.indicator 1 x := by
    by_cases hx : x ∈ E
    · rw [indicator_of_mem hx]
      by_cases hxS : x ∈ S
      · simp only [indicator_of_mem hxS, Pi.one_apply, mul_one]
        have hh : f x ≤ 2 * |f x - g x| + ε := by
          rcases hx with hlow | hhigh | hcut <;>
            nlinarith [le_abs_self (f x - g x), neg_le_abs (f x - g x), abs_nonneg (f x - g x)]
        refine (ENNReal.ofReal_le_ofReal hh).trans_eq ?_
        rw [ENNReal.ofReal_add (by positivity) hε,
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      · simp only [indicator_of_notMem hxS, mul_zero, add_zero, hs x hxS, sub_zero]
        calc
          _ ≤ ENNReal.ofReal |f x| := ENNReal.ofReal_le_ofReal (le_abs_self _)
          _ ≤ 2 * ENNReal.ofReal |f x| := by
            simpa only [two_mul] using
              (le_add_self : ENNReal.ofReal |f x| ≤ ENNReal.ofReal |f x| + ENNReal.ofReal |f x|)
    · simp only [indicator_of_notMem hx]
      exact zero_le
  rw [withDensity_apply _ hE]
  change (∫⁻ x in E, ENNReal.ofReal (f x) ∂μ) ≤ _
  calc
    _ = ∫⁻ x, E.indicator (fun x => ENNReal.ofReal (f x)) x ∂μ :=
      (lintegral_indicator hE _).symm
    _ ≤ ∫⁻ x, 2 * ENNReal.ofReal |f x - g x| +
        ENNReal.ofReal ε * S.indicator 1 x ∂μ := lintegral_mono hpoint
    _ = (∫⁻ x, 2 * ENNReal.ofReal |f x - g x| ∂μ) +
        ∫⁻ x, ENNReal.ofReal ε * S.indicator 1 x ∂μ :=
      lintegral_add_left (measurable_const.mul hdiff) _
    _ = _ := by
      rw [lintegral_const_mul _ hdiff, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_indicator_one hS]
      rfl

lemma factor_two_ennreal_iff (a b ε : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (ENNReal.ofReal a < (2 : ENNReal)⁻¹ * ENNReal.ofReal b ∨
      (2 : ENNReal) * ENNReal.ofReal b < ENNReal.ofReal a ∨
      ENNReal.ofReal b < ENNReal.ofReal ε) ↔
    (a < (1 / 2 : ℝ) * b ∨ 2 * b < a ∨ b < ε) := by
  have hhalf : (2 : ENNReal)⁻¹ = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  have htwo : (2 : ENNReal) = ENNReal.ofReal (2 : ℝ) := by norm_num
  rw [hhalf, htwo, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha,
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity : 0 ≤ (2 : ℝ) * b),
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg hb]

/-- The exception estimate pulled back to the incidence law, for every measurable
representative of its observation density. -/
theorem observed_factor_two_cutoff_charge {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ρ : Measure Y) [SigmaFinite ρ]
    (Q : X → Y) (hQ : Measurable Q)
    (f g : Y → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hf0 : ∀ y, 0 ≤ f y) (hg0 : ∀ y, 0 ≤ g y)
    (hfmap : μ.map Q = ρ.withDensity (fun y => ENNReal.ofReal (f y)))
    (S : Set Y) (hS : MeasurableSet S) (hs : ∀ y ∉ S, g y = 0)
    (ε : ℝ) (hε : 0 ≤ ε) (G : Y → ENNReal) (hG : Measurable G)
    (hGmap : μ.map Q = ρ.withDensity G) :
    μ {x | G (Q x) < (2 : ENNReal)⁻¹ * ENNReal.ofReal (g (Q x)) ∨
      (2 : ENNReal) * ENNReal.ofReal (g (Q x)) < G (Q x) ∨
      ENNReal.ofReal (g (Q x)) < ENNReal.ofReal ε} ≤
      2 * densityL1Distance ρ f g + ENNReal.ofReal ε * ρ S := by
  let E : Set Y := {y | f y < (1 / 2 : ℝ) * g y ∨ 2 * g y < f y ∨ g y < ε}
  have hE : MeasurableSet E :=
    ((measurableSet_lt hf (measurable_const.mul hg)).union
      ((measurableSet_lt (measurable_const.mul hg) hf).union
        (measurableSet_lt hg measurable_const)))
  have hv := Submission.Obl.k4_native_grid_profile_extension.observation_density_ae_eq
    μ ρ Q hQ G (fun y => ENNReal.ofReal (f y)) hG
    (ENNReal.measurable_ofReal.comp hf) hGmap hfmap
  calc
    _ = μ (Q ⁻¹' E) := by
      apply measure_congr
      filter_upwards [hv] with x hx
      apply propext
      change (_ ∨ _ ∨ _) ↔ (f (Q x) < (1 / 2 : ℝ) * g (Q x) ∨
        2 * g (Q x) < f (Q x) ∨ g (Q x) < ε)
      rw [hx]
      exact factor_two_ennreal_iff _ _ _ (hf0 _) (hg0 _)
    _ = (μ.map Q) E := (Measure.map_apply hQ hE).symm
    _ = (ρ.withDensity (fun y => ENNReal.ofReal (f y))) E := by rw [hfmap]
    _ ≤ _ := factor_two_cutoff_charge ρ f g hf hg S hS hs ε hε

end Submission.Obl.k4_native_base_flattening
