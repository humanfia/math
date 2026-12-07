-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/SphereCapProfile.lean, DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/SphereCapProfileSmooth.lean, DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/SphereCapRadialDiffeomorph.lean, DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/SphereCapFilling.lean, DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/SphereCapFillingSmooth.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Submission.DG.Topology.ThreeManifold.ConnectedSum.SphereUnitFilling
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Submission.DG.Topology.ThreeManifold.ConnectedSum.UnitFillingSmooth
import Submission.DG.Topology.Manifold.BallChartTransport
import Submission.DG.Topology.ThreeManifold.ConnectedSum.BallChartTransportConnected

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/SphereCapProfile.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace DifferentialGeometry.Topology.SphereUnitFilling

def capWeight (ρ : ℝ) : ℝ := Real.smoothTransition (4 * (ρ - 3 / 2))

def capDensity (ρ : ℝ) : ℝ :=
  (1 - capWeight ρ) * (2 - ρ)⁻¹ + capWeight ρ * ρ⁻¹

def capRadius (ρ : ℝ) : ℝ := Real.exp (-(∫ s in (1 : ℝ)..ρ, capDensity s))

lemma capWeight_of_le {ρ : ℝ} (h : ρ ≤ 3 / 2) : capWeight ρ = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  linarith

lemma capWeight_of_le' {ρ : ℝ} (h : 7 / 4 ≤ ρ) : capWeight ρ = 1 := by
  apply Real.smoothTransition.one_of_one_le
  linarith

lemma capWeight_nonneg (ρ : ℝ) : 0 ≤ capWeight ρ := Real.smoothTransition.nonneg _

lemma capWeight_le_one (ρ : ℝ) : capWeight ρ ≤ 1 := Real.smoothTransition.le_one _

lemma capWeight_lt_one {ρ : ℝ} (h : ρ < 7 / 4) : capWeight ρ < 1 := by
  apply Real.smoothTransition.lt_one_of_lt_one
  linarith

lemma capWeight_contDiff : ContDiff ℝ ∞ capWeight :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))

lemma capDensity_of_le {ρ : ℝ} (h : ρ ≤ 3 / 2) : capDensity ρ = (2 - ρ)⁻¹ := by
  rw [capDensity, capWeight_of_le h]; ring

lemma capDensity_of_le' {ρ : ℝ} (h : 7 / 4 ≤ ρ) : capDensity ρ = ρ⁻¹ := by
  rw [capDensity, capWeight_of_le' h]; ring

lemma capDensity_pos' (ρ : ℝ) : 0 < capDensity ρ := by
  rcases lt_or_ge ρ (3 / 2) with h₁ | h₁
  · rw [capDensity_of_le (le_of_lt h₁)]
    exact inv_pos.mpr (by linarith)
  rcases lt_or_ge ρ (7 / 4) with h₂ | h₂
  · have hw : capWeight ρ < 1 := capWeight_lt_one h₂
    have hw0 : 0 ≤ capWeight ρ := capWeight_nonneg ρ
    have h2ρ : 0 < 2 - ρ := by linarith
    have h1' : (1 - capWeight ρ) * (2 - ρ)⁻¹ > 0 := mul_pos (by linarith) (inv_pos.mpr h2ρ)
    have h2' : 0 ≤ capWeight ρ * ρ⁻¹ := mul_nonneg hw0 (inv_nonneg.mpr (by linarith))
    rw [capDensity]
    linarith
  · rw [capDensity_of_le' h₂]
    exact inv_pos.mpr (by linarith)

lemma capRadius_one : capRadius 1 = 1 := by
  rw [capRadius, intervalIntegral.integral_same, neg_zero, Real.exp_zero]

lemma capRadius_pos (ρ : ℝ) : 0 < capRadius ρ := by
  rw [capRadius]; exact Real.exp_pos _

lemma capRadius_of_le {ρ : ℝ} (h1 : 1 ≤ ρ) (h2 : ρ ≤ 3 / 2) : capRadius ρ = 2 - ρ := by
  have hcongr : (∫ s in (1 : ℝ)..ρ, capDensity s) = ∫ s in (1 : ℝ)..ρ, (2 - s)⁻¹ := by
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' : s ∈ Icc (1 : ℝ) ρ := by simpa [uIcc_of_le h1] using hs
    exact capDensity_of_le (by linarith [hs'.2])
  have hderiv : ∀ s ∈ uIcc (1 : ℝ) ρ,
      HasDerivAt ((-Real.log) ∘ (fun x : ℝ => (2:ℝ) - x)) ((2 - s)⁻¹) s := by
    intro s hs
    have hs' : s ∈ Icc (1 : ℝ) ρ := by simpa [uIcc_of_le h1] using hs
    have h0 : (2 - s) ≠ 0 := by linarith [hs'.2]
    have h1' : HasDerivAt (fun x : ℝ => (2:ℝ) - x) (-1) s := (hasDerivAt_id s).const_sub 2
    exact ((Real.hasDerivAt_log h0).comp s h1').neg.congr_deriv (by ring)
  have hint : IntervalIntegrable (fun s : ℝ => (2 - s)⁻¹) volume 1 ρ := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.inv₀ (G₀ := ℝ)
    · fun_prop
    · intro s hs
      have hs' : s ∈ Icc (1 : ℝ) ρ := by simpa [uIcc_of_le h1] using hs
      linarith [hs'.2]
  have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [capRadius, hcongr, hval]
  simp only [Function.comp_apply, Pi.neg_apply]
  have hlog : Real.log (2 - 1) = 0 := by norm_num
  rw [hlog]
  have harg : -(-Real.log (2 - ρ) - -0) = Real.log (2 - ρ) := by ring
  rw [harg, Real.exp_log]
  linarith


lemma contDiffOn_capDensity : ContDiffOn ℝ ∞ capDensity (Ioi 0) := by
  refine contDiffOn_of_locally_contDiffOn fun x hx => ?_
  rcases lt_or_ge x 2 with hx2 | hx2
  · have hxmem : x ∈ Iio ((x + 2) / 2) := by change x < (x + 2) / 2; linarith
    refine ⟨Iio ((x + 2) / 2), isOpen_Iio, hxmem, ?_⟩
    change ContDiffOn ℝ ∞ (fun y : ℝ => (1 - capWeight y) * (2 - y)⁻¹ + capWeight y * y⁻¹)
      (Ioi 0 ∩ Iio ((x + 2) / 2))
    refine ContDiffOn.add ?_ ?_
    · refine ContDiffOn.mul ?_ ?_
      · exact contDiffOn_const.sub capWeight_contDiff.contDiffOn
      · refine ContDiffOn.inv (𝕜' := ℝ) ?_ ?_
        · fun_prop
        · intro y hy
          have hy2 : y < (x + 2) / 2 := hy.2
          linarith
    · refine ContDiffOn.mul capWeight_contDiff.contDiffOn ?_
      refine ContDiffOn.inv ?_ ?_
      · fun_prop
      · intro y hy
        have hy1 : (0 : ℝ) < y := hy.1
        linarith
  · have hxmem : x ∈ Ioi (7 / 4 : ℝ) := by change (7 : ℝ) / 4 < x; linarith
    refine ⟨Ioi (7 / 4 : ℝ), isOpen_Ioi, hxmem, ?_⟩
    have hcongr : ∀ y ∈ Ioi (0 : ℝ) ∩ Ioi (7 / 4 : ℝ), capDensity y = y⁻¹ := fun y hy =>
      capDensity_of_le' (le_of_lt hy.2)
    refine ContDiffOn.congr ?_ hcongr
    exact contDiffOn_id.inv (fun y hy => by
      have hy2 : (7 : ℝ) / 4 < y := hy.2
      have hpos : (0 : ℝ) < y := by linarith
      exact ne_of_gt hpos)

lemma capRadius_strictAntiOn : StrictAntiOn capRadius (Ici 1) := by
  intro a ha b hb hab
  have ha' : (1 : ℝ) ≤ a := ha
  have h1 : (0 : ℝ) < ∫ s in a..b, capDensity s := by
    refine intervalIntegral.intervalIntegral_pos_of_pos ?_ capDensity_pos' hab
    refine ContinuousOn.intervalIntegrable ?_
    refine contDiffOn_capDensity.continuousOn.mono ?_
    intro y hy
    have hy' : y ∈ Icc (min a b) (max a b) := hy
    have : (1 : ℝ) ≤ a := ha
    rcases le_total a b with h | h
    · have h2 : a ≤ y := by have := hy'.1; rwa [min_eq_left h] at this
      change (0 : ℝ) < y
      linarith
    · have h2 : y ≤ a := by have := hy'.2; rwa [max_eq_left h] at this
      change (0 : ℝ) < y
      linarith
  have hsplit : (∫ s in (1 : ℝ)..b, capDensity s)
      = (∫ s in (1 : ℝ)..a, capDensity s) + ∫ s in a..b, capDensity s := by
    refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm
    · exact ContinuousOn.intervalIntegrable (contDiffOn_capDensity.continuousOn.mono (by
        intro y hy
        have hy' : y ∈ Icc (min 1 a) (max 1 a) := hy
        rcases le_total 1 a with h | h
        · have h2 : (1:ℝ) ≤ y := by have := hy'.1; rwa [min_eq_left h] at this
          change (0 : ℝ) < y
          linarith
        · have h2 : a ≤ y := by have := hy'.1; rwa [min_eq_right h] at this
          change (0 : ℝ) < y
          linarith [ha', h2]))
    · exact ContinuousOn.intervalIntegrable (contDiffOn_capDensity.continuousOn.mono (by
        intro y hy
        have hy' : y ∈ Icc (min a b) (max a b) := hy
        have : (1 : ℝ) ≤ a := ha
        rcases le_total a b with h | h
        · have h2 : a ≤ y := by have := hy'.1; rwa [min_eq_left h] at this
          change (0 : ℝ) < y
          linarith
        · have h2 : y ≤ a := by have := hy'.2; rwa [max_eq_left h] at this
          change (0 : ℝ) < y
          linarith))
  have hb_val : capRadius b
      = Real.exp (-((∫ s in (1 : ℝ)..a, capDensity s) + ∫ s in a..b, capDensity s)) := by
    rw [capRadius, hsplit]
  have ha_val : capRadius a = Real.exp (-(∫ s in (1 : ℝ)..a, capDensity s)) := rfl
  rw [hb_val, ha_val]
  refine Real.exp_lt_exp.mpr ?_
  linarith

lemma capRadius_le_one {ρ : ℝ} (h : 1 ≤ ρ) : capRadius ρ ≤ 1 := by
  rcases eq_or_lt_of_le h with hρ | hρ
  · rw [← hρ, capRadius_one]
  · simpa only [capRadius_one] using
      (capRadius_strictAntiOn (le_refl (1 : ℝ)) h hρ).le

lemma capRadius_lt_one {ρ : ℝ} (h : 1 < ρ) : capRadius ρ < 1 := by
  have h1 : capRadius ρ < capRadius 1 := capRadius_strictAntiOn (le_refl (1 : ℝ)) (le_of_lt h) h
  rwa [capRadius_one] at h1

lemma capRadius_injOn : InjOn capRadius (Ici 1) := capRadius_strictAntiOn.injOn

end DifferentialGeometry.Topology.SphereUnitFilling
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/SphereCapProfile.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/SphereCapProfileSmooth.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace DifferentialGeometry.Topology.SphereUnitFilling

def capPrimitive (ρ : ℝ) : ℝ := ∫ s in (1 : ℝ)..ρ, capDensity s

lemma capDensity_continuousAt {ρ : ℝ} (hρ : 0 < ρ) : ContinuousAt capDensity ρ :=
  contDiffOn_capDensity.continuousOn.continuousAt (isOpen_Ioi.mem_nhds hρ)

lemma intervalIntegrable_capDensity {a ρ : ℝ} (ha : 0 < a) (hρ : 0 < ρ) :
    IntervalIntegrable capDensity volume a ρ := by
  refine ContinuousOn.intervalIntegrable ?_
  refine contDiffOn_capDensity.continuousOn.mono ?_
  intro y hy
  rcases le_total a ρ with h | h
  · rw [uIcc_of_le h] at hy
    exact lt_of_lt_of_le ha hy.1
  · rw [uIcc_of_ge h] at hy
    exact lt_of_lt_of_le hρ hy.1

lemma intervalIntegrable_capDensity_of_pos {ρ : ℝ} (hρ : 0 < ρ) :
    IntervalIntegrable capDensity volume (1 : ℝ) ρ :=
  intervalIntegrable_capDensity (by norm_num) hρ

lemma hasDerivAt_capPrimitive {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt capPrimitive (capDensity ρ) ρ :=
  intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_capDensity_of_pos hρ)
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi contDiffOn_capDensity.continuousOn ρ hρ)
    (capDensity_continuousAt hρ)

lemma contDiffOn_capPrimitive : ContDiffOn ℝ ∞ capPrimitive (Ioi 0) := by
  refine (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mpr ⟨?_, ?_⟩
  · intro x hx
    exact (hasDerivAt_capPrimitive hx).differentiableAt.differentiableWithinAt
  · refine contDiffOn_capDensity.congr ?_
    intro x hx
    exact (hasDerivAt_capPrimitive hx).deriv

lemma hasDerivAt_capRadius {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt capRadius (-(capDensity ρ * capRadius ρ)) ρ := by
  have h := (hasDerivAt_capPrimitive hρ).neg.exp
  have heq : (fun y : ℝ => Real.exp (-(capPrimitive y))) =ᶠ[𝓝 ρ] capRadius :=
    Filter.Eventually.of_forall fun y => rfl
  have hval : Real.exp (-(capPrimitive ρ)) * (-(capDensity ρ)) =
      -(capDensity ρ * capRadius ρ) := by
    have hc : capRadius ρ = Real.exp (-(capPrimitive ρ)) := rfl
    rw [hc]; ring
  exact heq.hasDerivAt_iff.mp (h.congr_deriv hval)

lemma deriv_capRadius {ρ : ℝ} (hρ : 0 < ρ) :
    deriv capRadius ρ = -(capDensity ρ * capRadius ρ) :=
  (hasDerivAt_capRadius hρ).deriv

lemma deriv_capRadius_neg {ρ : ℝ} (hρ : 0 < ρ) : deriv capRadius ρ < 0 := by
  rw [deriv_capRadius hρ]
  nlinarith [capDensity_pos' ρ, capRadius_pos ρ]

lemma contDiffOn_capRadius : ContDiffOn ℝ ∞ capRadius (Ioi 0) :=
  ContDiffOn.exp contDiffOn_capPrimitive.neg

lemma contDiffAt_capRadius {ρ : ℝ} (hρ : 0 < ρ) : ContDiffAt ℝ ∞ capRadius ρ :=
  contDiffOn_capRadius.contDiffAt (isOpen_Ioi.mem_nhds hρ)

lemma capRadius_of_ge_seven_fourths {ρ : ℝ} (h : 7 / 4 ≤ ρ) :
    capRadius ρ = capRadius (7 / 4) * (7 / 4) / ρ := by
  have hcongr : (∫ s in (7 / 4 : ℝ)..ρ, capDensity s) = ∫ s in (7 / 4 : ℝ)..ρ, s⁻¹ := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    exact capDensity_of_le' (by
      have hs' : s ∈ Set.Icc (7 / 4 : ℝ) ρ := by simpa [uIcc_of_le h] using hs
      exact hs'.1)
  have hsplit : (∫ s in (1 : ℝ)..ρ, capDensity s) =
      (∫ s in (1 : ℝ)..(7 / 4), capDensity s) + ∫ s in (7 / 4)..ρ, capDensity s :=
    (intervalIntegral.integral_add_adjacent_intervals (a := (1 : ℝ)) (b := 7 / 4) (c := ρ)
      (intervalIntegrable_capDensity_of_pos (by norm_num))
      (intervalIntegrable_capDensity (a := 7 / 4) (by norm_num) (by linarith))).symm
  have hval : (∫ s in (7 / 4 : ℝ)..ρ, s⁻¹) = Real.log (ρ / (7 / 4)) :=
    integral_inv_of_pos (by norm_num) (by linarith)
  rw [capRadius, hsplit, hcongr, hval]
  have hexp : Real.exp (-((∫ s in (1 : ℝ)..(7 / 4), capDensity s) + Real.log (ρ / (7 / 4)))) =
      Real.exp (-(∫ s in (1 : ℝ)..(7 / 4), capDensity s)) * (7 / 4) / ρ := by
    have harg : -((∫ s in (1 : ℝ)..(7 / 4), capDensity s) + Real.log (ρ / (7 / 4))) =
        -(∫ s in (1 : ℝ)..(7 / 4), capDensity s) - Real.log (ρ / (7 / 4)) := by ring
    rw [harg, Real.exp_sub, Real.exp_log (by positivity)]
    field_simp
  rw [hexp]
  rfl

lemma tendsto_capRadius_atTop : Tendsto capRadius atTop (𝓝 0) := by
  have hbase : Tendsto (fun ρ : ℝ => capRadius (7 / 4) * (7 / 4) * ρ⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
  refine hbase.congr' (Filter.eventually_atTop.mpr ⟨7 / 4, fun ρ hρ => ?_⟩)
  rw [capRadius_of_ge_seven_fourths hρ]
  ring

lemma capRadius_mapsTo : MapsTo capRadius (Ici 1) (Ioc 0 1) := by
  intro ρ hρ
  exact ⟨capRadius_pos ρ, capRadius_le_one hρ⟩

lemma capRadius_two_div_of_mem {s : ℝ} (h1 : 4 / 3 ≤ s) (h2 : s ≤ 2) :
    capRadius (2 / s) = 2 - 2 / s := by
  have hpos : 0 < s := by linarith
  have hp : 1 ≤ 2 / s := by
    rw [le_div_iff₀ hpos]
    linarith
  have hq : 2 / s ≤ 3 / 2 := by
    rw [div_le_iff₀ hpos]
    linarith
  rw [capRadius_of_le hp hq]

lemma capRadius_two_div_of_le_eight_sevenths {s : ℝ} (hs : 0 < s) (h : s ≤ 8 / 7) :
    capRadius (2 / s) = capRadius 2 * s := by
  have hge : 7 / 4 ≤ 2 / s := by
    rw [le_div_iff₀ hs]
    linarith
  rw [capRadius_of_ge_seven_fourths hge]
  have h2 : capRadius 2 = capRadius (7 / 4) * (7 / 4) / 2 :=
    capRadius_of_ge_seven_fourths (by norm_num)
  rw [h2]
  field_simp

lemma capRadius_surjOn : SurjOn capRadius (Ici 1) (Ioc 0 1) := by
  intro y hy
  by_cases hy1 : y = 1
  · exact ⟨(1 : ℝ), le_refl (1 : ℝ), by rw [hy1, capRadius_one]⟩
  have hypos : 0 < y := hy.1
  let C : ℝ := capRadius (7 / 4) * (7 / 4)
  have hCpos : 0 < C := mul_pos (capRadius_pos (7 / 4)) (by norm_num)
  have hden : 0 < C / y + 1 := by positivity
  have hle : (1 : ℝ) ≤ max (7 / 4) (C / y + 1) :=
    le_trans (by norm_num : (1 : ℝ) ≤ 7 / 4) (le_max_left _ _)
  have hb : 7 / 4 ≤ max (7 / 4) (C / y + 1) := le_max_left _ _
  have hsmall : capRadius (max (7 / 4) (C / y + 1)) < y := by
    rw [capRadius_of_ge_seven_fourths hb]
    have h2 : C / max (7 / 4) (C / y + 1) ≤ C / (C / y + 1) :=
      div_le_div_of_nonneg_left (le_of_lt hCpos) hden (le_max_right _ _)
    have h3 : C / (C / y + 1) < y := by
      rw [div_lt_iff₀ hden]
      rw [mul_add, mul_div_cancel₀ _ (ne_of_gt hypos), mul_one]
      linarith
    linarith
  have hcont : ContinuousOn capRadius (Icc (1 : ℝ) (max (7 / 4) (C / y + 1))) :=
    contDiffOn_capRadius.continuousOn.mono fun x hx => Set.mem_Ioi.mpr (lt_of_lt_of_le (by norm_num) hx.1)
  have hmem : y ∈ Icc (capRadius (max (7 / 4) (C / y + 1))) (capRadius 1) :=
    ⟨le_of_lt hsmall, by rw [capRadius_one]; exact hy.2⟩
  have hsub : y ∈ capRadius '' Icc (1 : ℝ) (max (7 / 4) (C / y + 1)) :=
    (intermediate_value_Icc' hle hcont) hmem
  obtain ⟨ρ, hρ, hρy⟩ := hsub
  exact ⟨ρ, hρ.1, hρy⟩

def capRadialScale (v : E3) : ℝ := capRadius (2 / ‖v‖) / ‖v‖

def capRadialMap (v : E3) : E3 := -(capRadialScale v) • v

lemma capRadialMap_eqOn_closedBall {v : E3} (hv : ‖v‖ ≤ 8 / 7) :
    capRadialMap v = -(capRadius 2) • v := by
  rcases eq_or_lt_of_le (norm_nonneg v) with h0 | h0
  · have hv0 : v = 0 := norm_eq_zero.mp h0.symm
    subst hv0
    simp [capRadialMap, capRadialScale]
  have hval : capRadialScale v = capRadius 2 := by
    rw [capRadialScale, capRadius_two_div_of_le_eight_sevenths h0 hv,
      mul_div_cancel_right₀ _ (ne_of_gt h0)]
  rw [capRadialMap, hval]

lemma contDiffAt_capRadialScale {v : E3} (hv : v ≠ 0) : ContDiffAt ℝ ∞ capRadialScale v := by
  have hne : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hnorm : ContDiffAt ℝ ∞ (fun w : E3 => ‖w‖) v := contDiffAt_norm (𝕜 := ℝ) hv
  have hpos : (0 : ℝ) < 2 / ‖v‖ := div_pos (by norm_num) (norm_pos_iff.mpr hv)
  have hdiv := (contDiff_const (c := (2 : ℝ))).contDiffAt.div hnorm hne
  exact ((contDiffAt_capRadius hpos).comp v hdiv).div hnorm hne

lemma contDiff_capRadialMap : ContDiff ℝ ∞ capRadialMap := by
  rw [contDiff_iff_contDiffAt]
  intro v
  by_cases hv : v = 0
  · subst hv
    have hev : capRadialMap =ᶠ[𝓝 (0 : E3)] (fun _ : E3 => -(capRadius 2)) • (id : E3 → E3) := by
      filter_upwards [Metric.ball_mem_nhds (0 : E3) (by norm_num : (0 : ℝ) < 8 / 7)]
        with w hw
      rw [Metric.mem_ball, dist_zero_right] at hw
      exact capRadialMap_eqOn_closedBall (le_of_lt hw)
    exact (contDiffAt_const.smul contDiffAt_id).congr_of_eventuallyEq hev
  · exact (contDiffAt_capRadialScale hv).neg.smul contDiffAt_id

lemma norm_capRadialMap {v : E3} (hv : 0 < ‖v‖) :
    ‖capRadialMap v‖ = capRadius (2 / ‖v‖) := by
  have hc : 0 ≤ capRadius (2 / ‖v‖) / ‖v‖ :=
    div_nonneg (le_of_lt (capRadius_pos _)) (le_of_lt hv)
  rw [capRadialMap, capRadialScale, norm_smul, norm_neg, Real.norm_eq_abs, abs_of_nonneg hc]
  field_simp

lemma norm_capRadialMap_le_one {v : E3} (hv : 0 < ‖v‖) (h2 : ‖v‖ ≤ 2) :
    ‖capRadialMap v‖ ≤ 1 := by
  rw [norm_capRadialMap hv]
  refine capRadius_le_one ?_
  rw [le_div_iff₀ hv]
  linarith

lemma capRadialMap_two_smul {z : E3} (hz : ‖z‖ = 1) : capRadialMap ((2 : ℝ) • z) = -z := by
  have hnorm : ‖(2 : ℝ) • z‖ = 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2), hz, mul_one]
  have htwo : (2 : ℝ) / 2 = 1 := by norm_num
  rw [capRadialMap, capRadialScale, hnorm, htwo, capRadius_one]
  module

lemma capRadialMap_two_div_smul {z : E3} (hz : ‖z‖ = 1) {ρ : ℝ} (h1 : 1 ≤ ρ) :
    capRadialMap ((2 / ρ) • z) = -(capRadius ρ) • z := by
  have hpos : 0 < ρ := by linarith
  have hnorm : ‖(2 / ρ) • z‖ = 2 / ρ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), hz, mul_one]
  have htwo : 2 / (2 / ρ) = ρ := by
    field_simp
  rw [capRadialMap, capRadialScale, hnorm, htwo]
  rw [smul_smul]
  congr 1
  field_simp

lemma capRadialMap_two_div_smul_of_le {z : E3} (hz : ‖z‖ = 1) {ρ : ℝ} (h1 : 1 ≤ ρ)
    (h2 : ρ ≤ 3 / 2) : capRadialMap ((2 / ρ) • z) = (ρ - 2) • z := by
  rw [capRadialMap_two_div_smul hz h1, capRadius_of_le h1 h2]
  congr 1
  ring

lemma capRadialMap_surjOn :
    SurjOn capRadialMap (Metric.closedBall (0 : E3) 2) (Metric.closedBall (0 : E3) 1) := by
  intro w hw
  rw [Metric.mem_closedBall, dist_zero_right] at hw
  rcases eq_or_lt_of_le (norm_nonneg w) with h0 | h0
  · have hw0 : w = 0 := norm_eq_zero.mp h0.symm
    refine ⟨0, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      norm_num
    · rw [hw0]
      simp [capRadialMap]
  · obtain ⟨ρ, hρ, hρw⟩ := capRadius_surjOn ⟨h0, hw⟩
    have hρ1 : (1 : ℝ) ≤ ρ := hρ
    have hρpos : (0 : ℝ) < ρ := by linarith
    have hz : ‖-(‖w‖⁻¹ • w)‖ = 1 := by
      rw [norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (le_of_lt h0)), inv_mul_cancel₀ (ne_of_gt h0)]
    refine ⟨(2 / ρ) • (-(‖w‖⁻¹ • w)), ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / ρ), hz, mul_one]
      rw [div_le_iff₀ hρpos]
      linarith
    · rw [capRadialMap_two_div_smul hz hρ, hρw]
      rw [← neg_smul, smul_smul, neg_mul_neg, mul_inv_cancel₀ (ne_of_gt h0), one_smul]

lemma capRadialMap_injOn : InjOn capRadialMap (Metric.closedBall (0 : E3) 2) := by
  intro v hv v' hv' heq
  rw [Metric.mem_closedBall, dist_zero_right] at hv hv'
  rcases eq_or_lt_of_le (norm_nonneg v) with h0 | h0
  · have hv0 : v = 0 := norm_eq_zero.mp h0.symm
    subst hv0
    rcases eq_or_lt_of_le (norm_nonneg v') with h0' | h0'
    · exact (norm_eq_zero.mp h0'.symm).symm
    · have hzero : ‖capRadialMap v'‖ = 0 := by rw [← heq]; simp [capRadialMap]
      rw [norm_capRadialMap h0'] at hzero
      exact absurd hzero (ne_of_gt (capRadius_pos _))
  · rcases eq_or_lt_of_le (norm_nonneg v') with h0' | h0'
    · have hv'0 : v' = 0 := norm_eq_zero.mp h0'.symm
      subst hv'0
      have hzero : ‖capRadialMap v‖ = 0 := by rw [heq]; simp [capRadialMap]
      rw [norm_capRadialMap h0] at hzero
      exact absurd hzero (ne_of_gt (capRadius_pos _))
    · have hdec : ∀ u : E3, capRadialMap u = -(capRadius (2 / ‖u‖)) • (‖u‖⁻¹ • u) := by
        intro u
        rw [capRadialMap, capRadialScale, smul_smul]
        congr 1
        ring
      have h1 : (1 : ℝ) ≤ 2 / ‖v‖ := by rw [le_div_iff₀ h0]; linarith
      have h2 : (1 : ℝ) ≤ 2 / ‖v'‖ := by rw [le_div_iff₀ h0']; linarith
      have hnorm : capRadius (2 / ‖v‖) = capRadius (2 / ‖v'‖) := by
        rw [← norm_capRadialMap h0, ← norm_capRadialMap h0', heq]
      have hscalar : 2 / ‖v‖ = 2 / ‖v'‖ := capRadius_injOn h1 h2 hnorm
      have hs : ‖v‖ = ‖v'‖ := by
        have h := hscalar
        rw [div_eq_div_iff (ne_of_gt h0) (ne_of_gt h0')] at h
        linarith
      have hcancel : ‖v‖⁻¹ • v = ‖v'‖⁻¹ • v' := by
        have hkey : -(capRadius (2 / ‖v'‖)) • (‖v‖⁻¹ • v) =
            -(capRadius (2 / ‖v'‖)) • (‖v'‖⁻¹ • v') := by
          have h := heq
          rw [hdec v, hdec v', hnorm] at h
          exact h
        exact smul_right_injective (M := E3)
          (neg_ne_zero.mpr (ne_of_gt (capRadius_pos _))) hkey
      calc v = ‖v‖ • (‖v‖⁻¹ • v) := by rw [smul_smul, mul_inv_cancel₀ (ne_of_gt h0), one_smul]
        _ = ‖v‖ • (‖v'‖⁻¹ • v') := by rw [hcancel]
        _ = (‖v‖ * ‖v'‖⁻¹) • v' := by rw [smul_smul]
        _ = v' := by rw [hs, mul_inv_cancel₀ (ne_of_gt h0'), one_smul]

lemma capRadialMap_image_closedBall :
    capRadialMap '' Metric.closedBall (0 : E3) 2 = Metric.closedBall (0 : E3) 1 := by
  refine Set.eq_of_subset_of_subset ?_ ?_
  · rintro w ⟨v, hv, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hv ⊢
    rcases eq_or_lt_of_le (norm_nonneg v) with h0 | h0
    · have hv0 : v = 0 := norm_eq_zero.mp h0.symm
      rw [hv0]
      simp [capRadialMap]
    · exact norm_capRadialMap_le_one h0 hv
  · intro w hw
    exact capRadialMap_surjOn hw

end DifferentialGeometry.Topology.SphereUnitFilling
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/SphereCapProfileSmooth.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/SphereCapRadialDiffeomorph.lean ======
section


set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff Topology InnerProductSpace
open Function
namespace DifferentialGeometry.Topology.SphereUnitFilling

lemma hasFDerivAt_norm {x : E3} (hx : x ≠ 0) :
    HasFDerivAt (fun v : E3 => ‖v‖) ((‖x‖)⁻¹ • innerSL ℝ x) x := by
  have hpos : (0 : ℝ) < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx) 2
  have hcoe : ((2 : ℕ) • innerSL ℝ x : E3 →L[ℝ] ℝ) = (2 : ℝ) • innerSL ℝ x := by
    rw [two_nsmul, two_smul]
  have hs : HasFDerivAt (fun v : E3 => ‖v‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
    rw [← hcoe]
    exact (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (‖x‖ ^ 2))) (‖x‖ ^ 2) :=
    Real.hasDerivAt_sqrt (ne_of_gt hpos)
  have h := hsqrt.comp_hasFDerivAt x hs
  have hval : Real.sqrt (‖x‖ ^ 2) = ‖x‖ := Real.sqrt_sq (norm_nonneg x)
  rw [hval] at h
  have hder : (1 / (2 * ‖x‖)) • ((2 : ℝ) • (innerSL ℝ x)) = (‖x‖)⁻¹ • innerSL ℝ x := by
    rw [smul_smul]
    congr 1
    field_simp
  rw [hder] at h
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using h

lemma hasFDerivAt_smul_norm {h : ℝ → ℝ} {h' : ℝ} {x : E3} (hx : x ≠ 0)
    (hh : HasDerivAt h h' ‖x‖) :
    HasFDerivAt (fun v : E3 => h ‖v‖ • v)
      (h ‖x‖ • (1 : E3 →L[ℝ] E3)
        + (h' * (‖x‖)⁻¹) • ((innerSL ℝ x).smulRight x)) x := by
  have hcomp : HasFDerivAt (fun v : E3 => h ‖v‖)
      ((h' * (‖x‖)⁻¹) • innerSL ℝ x) x := by
    have h1 := hh.comp_hasFDerivAt x (hasFDerivAt_norm hx)
    rw [smul_smul] at h1
    exact h1
  have hid : HasFDerivAt (fun v : E3 => v) (1 : E3 →L[ℝ] E3) x := hasFDerivAt_id x
  have h := hcomp.smul hid
  have hsr : (((h' * (‖x‖)⁻¹) • innerSL ℝ x).smulRight x : E3 →L[ℝ] E3)
      = (h' * (‖x‖)⁻¹) • ((innerSL ℝ x).smulRight x) := by
    ext v
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply]
    rw [smul_eq_mul, smul_smul]
  rw [hsr] at h
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
  rfl

lemma injective_radialCLM {x : E3} (hx : x ≠ 0) {h h' : ℝ} (h0 : h ≠ 0)
    (h1 : h + ‖x‖ * h' ≠ 0) :
    Injective (h • (1 : E3 →L[ℝ] E3) + (h' * (‖x‖)⁻¹) • ((innerSL ℝ x).smulRight x)) := by
  intro v w hvw
  let D : E3 →L[ℝ] E3 := h • (1 : E3 →L[ℝ] E3) + (h' * (‖x‖)⁻¹) • ((innerSL ℝ x).smulRight x)
  have hDval : ∀ u : E3, D u = h • u + (h' * (‖x‖)⁻¹) • (⟪x, u⟫_ℝ • x) := by
    intro u
    simp only [D, add_apply, smul_apply, one_apply_eq_self,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  have hD : D (v - w) = 0 := by
    change D v = D w at hvw
    rw [map_sub, hvw, sub_self]
  have hinner : ⟪x, D (v - w)⟫_ℝ = 0 := by rw [hD, inner_zero_right]
  have hxx : ⟪x, x⟫_ℝ = (‖x‖ : ℝ) ^ 2 := inner_self_eq_norm_sq_to_K x
  rw [hDval, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right, hxx] at hinner
  have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hkey : ⟪x, v - w⟫_ℝ * (h + ‖x‖ * h') = 0 := by
    have halg : h * ⟪x, v - w⟫_ℝ + h' * (‖x‖)⁻¹ * (⟪x, v - w⟫_ℝ * (‖x‖ : ℝ) ^ 2)
        = ⟪x, v - w⟫_ℝ * (h + ‖x‖ * h') := by
      field_simp
    rw [halg] at hinner
    exact hinner
  have hp : ⟪x, v - w⟫_ℝ = 0 := by
    rcases mul_eq_zero.mp hkey with hh | hh
    · exact hh
    · exact absurd hh h1
  have hzero : h • (v - w) = 0 := by
    have hh := hD
    rw [hDval] at hh
    simp only [hp, smul_zero, zero_smul, add_zero] at hh
    exact hh
  have hsub : v - w = 0 := by
    rcases smul_eq_zero.mp hzero with hh | hh
    · exact absurd hh h0
    · exact hh
  exact sub_eq_zero.mp hsub

def capRadialScaleFun (s : ℝ) : ℝ := -capRadius (2 / s) / s

lemma capRadialMap_eq_smul (v : E3) : capRadialMap v = capRadialScaleFun ‖v‖ • v := by
  rw [capRadialMap, capRadialScale, capRadialScaleFun]
  congr 1
  ring

lemma capRadialScaleFun_ne_zero {s : ℝ} (hs : 0 < s) : capRadialScaleFun s ≠ 0 := by
  have h1 : capRadius (2 / s) ≠ 0 := ne_of_gt (capRadius_pos _)
  have h2 : s ≠ 0 := ne_of_gt hs
  exact div_ne_zero (neg_ne_zero.mpr h1) h2

lemma hasDerivAt_two_div {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (fun t : ℝ => 2 / t) (-2 / s ^ 2) s := by
  have h := (hasDerivAt_const (x := s) (c := (2 : ℝ))).div (hasDerivAt_id s) hs
  simp only [id_eq] at h
  have hder : (0 * s - 2 * 1) / s ^ 2 = -2 / s ^ 2 := by ring
  rw [hder] at h
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  rfl

lemma hasDerivAt_capRadius_two_div {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t : ℝ => capRadius (2 / t))
      (deriv capRadius (2 / s) * (-2 / s ^ 2)) s := by
  have h2s : (0 : ℝ) < 2 / s := by positivity
  have h := (hasDerivAt_capRadius h2s).comp s (hasDerivAt_two_div (ne_of_gt hs))
  have hfix : -(capDensity (2 / s) * capRadius (2 / s)) = deriv capRadius (2 / s) :=
    (deriv_capRadius h2s).symm
  rw [hfix] at h
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  rfl

lemma hasDerivAt_capRadialScaleFun {s : ℝ} (hs : 0 < s) :
    HasDerivAt capRadialScaleFun (deriv capRadialScaleFun s) s := by
  have h2 : HasDerivAt (fun t : ℝ => capRadius (2 / t))
      (deriv capRadius (2 / s) * (-2 / s ^ 2)) s := hasDerivAt_capRadius_two_div hs
  have h3 : HasDerivAt (fun t : ℝ => -capRadius (2 / t) / t)
      (-((deriv capRadius (2 / s) * (-2 / s ^ 2)) * s - capRadius (2 / s) * 1) / s ^ 2) s := by
    have h := h2.neg.div (hasDerivAt_id s) (ne_of_gt hs)
    simp only [id_eq, Pi.neg_apply] at h
    have hder : ((-(deriv capRadius (2 / s) * (-2 / s ^ 2)) * s - -capRadius (2 / s) * 1) / s ^ 2)
        = -((deriv capRadius (2 / s) * (-2 / s ^ 2)) * s - capRadius (2 / s) * 1) / s ^ 2 := by
      ring
    rw [hder] at h
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    rfl
  have hfun : capRadialScaleFun = fun t : ℝ => -capRadius (2 / t) / t := rfl
  rw [hfun]
  exact h3.congr_deriv h3.deriv.symm

lemma mul_deriv_capRadialScaleFun_add {s : ℝ} (hs : 0 < s) :
    capRadialScaleFun s + s * deriv capRadialScaleFun s
      = -deriv (fun t : ℝ => capRadius (2 / t)) s := by
  have h1 : HasDerivAt (fun t : ℝ => capRadius (2 / t))
      (deriv capRadius (2 / s) * (-2 / s ^ 2)) s := hasDerivAt_capRadius_two_div hs
  have hprod : deriv (fun t : ℝ => t * capRadialScaleFun t) s
      = 1 * capRadialScaleFun s + s * deriv capRadialScaleFun s := by
    have h := deriv_mul (differentiableAt_id) (hasDerivAt_capRadialScaleFun hs).differentiableAt
    have hfun : (id * capRadialScaleFun) = fun t : ℝ => t * capRadialScaleFun t := rfl
    rw [hfun, deriv_id, id_eq] at h
    exact h
  have hev : (fun t : ℝ => t * capRadialScaleFun t) =ᶠ[𝓝 s]
      fun t : ℝ => -capRadius (2 / t) := by
    filter_upwards [isOpen_ne.mem_nhds (ne_of_gt hs)] with t ht
    rw [capRadialScaleFun, neg_div, mul_neg, mul_div_cancel₀ _ ht]
  have hnegderiv : deriv (fun t : ℝ => -capRadius (2 / t)) s
      = -(deriv capRadius (2 / s) * (-2 / s ^ 2)) := by
    have h := h1.neg
    have hfun : (fun t : ℝ => -capRadius (2 / t)) = -(fun t : ℝ => capRadius (2 / t)) := rfl
    rw [hfun]
    exact h.deriv
  rw [hev.deriv_eq, hnegderiv] at hprod
  rw [one_mul] at hprod
  rw [← hprod, h1.deriv]

lemma mul_deriv_capRadialScaleFun_add_ne_zero {s : ℝ} (hs : 0 < s) :
    capRadialScaleFun s + s * deriv capRadialScaleFun s ≠ 0 := by
  have h2s : (0 : ℝ) < 2 / s := by positivity
  have hneg : deriv capRadius (2 / s) < 0 := deriv_capRadius_neg h2s
  have h := mul_deriv_capRadialScaleFun_add (s := s) hs
  rw [h]
  rw [(hasDerivAt_capRadius_two_div hs).deriv]
  refine neg_ne_zero.mpr (mul_ne_zero (ne_of_lt hneg) ?_)
  exact div_ne_zero (by norm_num) (ne_of_gt (pow_pos hs 2))

lemma hasFDerivAt_capRadialMap {x : E3} (hx : x ≠ 0) :
    HasFDerivAt capRadialMap
      (capRadialScaleFun ‖x‖ • (1 : E3 →L[ℝ] E3)
        + (deriv capRadialScaleFun ‖x‖ * (‖x‖)⁻¹) • ((innerSL ℝ x).smulRight x)) x := by
  have hxs : (0 : ℝ) < ‖x‖ := norm_pos_iff.mpr hx
  have h := hasFDerivAt_smul_norm hx (hasDerivAt_capRadialScaleFun hxs)
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => ?_)
  exact capRadialMap_eq_smul v

theorem isLocalDiffeomorph_capRadialMap :
    IsLocalDiffeomorph 𝓘(ℝ, E3) 𝓘(ℝ, E3) ∞ capRadialMap := by
  refine Manifold.isLocalDiffeomorph_of_injective_mfderiv capRadialMap
    contDiff_capRadialMap.contMDiff ?_ rfl
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · have hev : capRadialMap =ᶠ[𝓝 (0 : E3)] fun v : E3 => -(capRadius 2) • v := by
      filter_upwards [Metric.ball_mem_nhds (0 : E3) (by norm_num : (0 : ℝ) < 8 / 7)]
        with v hv
      rw [Metric.mem_ball, dist_zero_right] at hv
      exact capRadialMap_eqOn_closedBall (le_of_lt hv)
    have hlin : fderiv ℝ capRadialMap 0 = -(capRadius 2) • (1 : E3 →L[ℝ] E3) := by
      rw [Filter.EventuallyEq.fderiv_eq hev]
      exact ((hasFDerivAt_id (x := (0 : E3))).const_smul (-(capRadius 2))).fderiv
    rw [mfderiv_eq_fderiv, hlin]
    intro u v huv
    have hcne : -(capRadius 2) ≠ 0 := neg_ne_zero.mpr (ne_of_gt (capRadius_pos 2))
    exact smul_right_injective (M := E3) hcne huv
  · have hxs : (0 : ℝ) < ‖x‖ := norm_pos_iff.mpr hx
    rw [mfderiv_eq_fderiv]
    rw [(hasFDerivAt_capRadialMap hx).fderiv]
    exact injective_radialCLM hx (capRadialScaleFun_ne_zero hxs)
      (mul_deriv_capRadialScaleFun_add_ne_zero hxs)

end DifferentialGeometry.Topology.SphereUnitFilling
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/SphereCapRadialDiffeomorph.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/SphereCapFilling.lean ======
section


set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff Topology InnerProductSpace
open Function

namespace DifferentialGeometry.Topology.SphereUnitFilling

lemma capPoint_boundary (P : S3) (w : Metric.sphere (0 : E3) 1) :
    (capPoint P ((sphereBallChart P).boundaryMap w) : E3) = (2 : ℝ) • (w : E3) := by
  have hw1 : ‖(w : E3)‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using w.2
  have hbm : ((sphereBallChart P).boundaryMap w : S3)
      = (stereographic' 3 P).symm (-((2 : ℝ) • (w : E3))) := by
    change (sphereChartPartial P).toPartialEquiv.toFun (w : E3) = _
    rw [sphereChartPartial_toFun]
  have hxne : -((2 : ℝ) • (w : E3)) ≠ 0 := by
    intro h
    have hnorm := congrArg norm h
    rw [norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), hw1, mul_one, norm_zero] at hnorm
    norm_num at hnorm
  have hanti := DifferentialGeometry.Topology.Manifold.stereographicInverse_antipodal
    (n := 3) (north := P) (x := -((2 : ℝ) • (w : E3))) hxne
  rw [capPoint_apply, hbm, ← hanti]
  rw [(stereographic' 3 P).right_inv (mem_target_stereographic P _)]
  have hxnorm : ‖-((2 : ℝ) • (w : E3))‖ = 2 := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), hw1, mul_one]
  rw [hxnorm]
  norm_num

lemma capPoint_radial (P : S3) (w : Metric.sphere (0 : E3) 1) {ρ : ℝ} (hρ : 1 ≤ ρ)
    (hr : ρ ∈ Set.Icc 1 2) :
    (capPoint P ((sphereBallChart P).radialMap w ρ hr) : E3) = (2 / ρ) • (w : E3) := by
  have hw1 : ‖(w : E3)‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using w.2
  have hρpos : (0 : ℝ) < ρ := by linarith
  have hbm : ((sphereBallChart P).radialMap w ρ hr : S3)
      = (stereographic' 3 P).symm (-((2 : ℝ) • (ρ • (w : E3)))) := by
    change (sphereChartPartial P).toPartialEquiv.toFun (ρ • (w : E3)) = _
    rw [sphereChartPartial_toFun]
  have hxne : -((2 : ℝ) • (ρ • (w : E3))) ≠ 0 := by
    intro h
    have hnorm := congrArg norm h
    simp only [norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hρpos, hw1, mul_one,
      norm_zero] at hnorm
    linarith
  have hanti := DifferentialGeometry.Topology.Manifold.stereographicInverse_antipodal
    (n := 3) (north := P) (x := -((2 : ℝ) • (ρ • (w : E3)))) hxne
  rw [capPoint_apply, hbm, ← hanti]
  rw [(stereographic' 3 P).right_inv (mem_target_stereographic P _)]
  have hxnorm : ‖-((2 : ℝ) • (ρ • (w : E3)))‖ = 2 * ρ := by
    simp only [norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hρpos, hw1, mul_one]
  rw [hxnorm]
  have hcoef : (-4 / (2 * ρ) ^ 2) • (-((2 : ℝ) • (ρ • (w : E3)))) = (2 / ρ) • (w : E3) := by
    rw [smul_neg, ← neg_smul, smul_smul, smul_smul]
    congr 1
    field_simp
    ring
  rw [hcoef]

theorem capRadialMap_capPoint_boundary (P : S3) (z : Metric.sphere (0 : E3) 1) :
    capRadialMap (capPoint P ((sphereBallChart P).boundaryMap (sphereAnti z))) = (z : E3) := by
  rw [capPoint_boundary]
  have hneg : (sphereAnti z : E3) = -(z : E3) := by
    rw [sphereAnti_eq_neg]
    rfl
  rw [hneg]
  have hz : ‖(-(z : E3))‖ = 1 := by
    rw [norm_neg]
    simpa only [Metric.mem_sphere, dist_zero_right] using z.2
  rw [capRadialMap_two_smul hz, neg_neg]

theorem capRadialMap_capPoint_radialRightClamp (P : S3) (z : Metric.sphere (0 : E3) 1)
    (p : ConnectedSumQuotient.CollarDomain) (hp : (p.2 : ℝ) < 0) :
    capRadialMap (capPoint P
        (ConnectedSumQuotient.radialRightClamp (sphereBallChart P) (sphereAnti z) p)) =
      (1 + (p.2 : ℝ)) • (z : E3) := by
  have ht1 : (p.2 : ℝ) < 1 / 2 := p.2.2.2
  have ht2 : -(1 / 2 : ℝ) < (p.2 : ℝ) := p.2.2.1
  have h1 : (1 : ℝ) ≤ 1 - (p.2 : ℝ) := by linarith
  have h2 : 1 - (p.2 : ℝ) ≤ 3 / 2 := by linarith
  have hr : 1 - (p.2 : ℝ) ∈ Set.Icc (1 : ℝ) 2 := ⟨h1, by linarith⟩
  rw [ConnectedSumQuotient.radialRightClamp_of_neg (sphereBallChart P) (sphereAnti z) p hp]
  rw [capPoint_radial P (sphereAnti z) h1 hr]
  have hz : ‖((sphereAnti z : Metric.sphere (0 : E3) 1) : E3)‖ = 1 := by
    have hneg : (sphereAnti z : E3) = -(z : E3) := by
      rw [sphereAnti_eq_neg]
      rfl
    rw [hneg, norm_neg]
    simpa only [Metric.mem_sphere, dist_zero_right] using z.2
  rw [capRadialMap_two_div_smul_of_le hz h1 h2]
  have hneg : (sphereAnti z : E3) = -(z : E3) := by
    rw [sphereAnti_eq_neg]
    rfl
  rw [hneg]
  module

lemma capPoint_surjective (P : S3) : Function.Surjective (capPoint P) := by
  rintro ⟨v, hv⟩
  have hv' : ‖v‖ ≤ 2 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hv
  have hmem : (-((stereographic' 3 P).symm v) : S3) ∉
      (sphereBallChart P).chart '' Metric.ball (0 : E3) 1 := by
    refine (not_mem_chart_ball_iff P _).mpr ?_
    have hcoe : ((-((stereographic' 3 P).symm v) : S3) : E4) =
        -(((stereographic' 3 P).symm v : S3) : E4) := by simp
    rw [hcoe, inner_neg_left, inner_stereographic_symm_apply]
    have hden : (0 : ℝ) < ‖v‖ ^ 2 + 4 := by nlinarith [sq_nonneg ‖v‖]
    have hnum : ‖v‖ ^ 2 - 4 ≤ 0 := by nlinarith [norm_nonneg v]
    have hq := div_nonpos_of_nonpos_of_nonneg hnum (le_of_lt hden)
    linarith
  refine ⟨⟨-((stereographic' 3 P).symm v), hmem⟩, Subtype.ext ?_⟩
  rw [capPoint_apply]
  have harg : (-(↑(⟨-((stereographic' 3 P).symm v), hmem⟩ :
      (sphereBallChart P).Punctured) : S3) : S3) = (stereographic' 3 P).symm v := by simp
  rw [harg]
  exact (stereographic' 3 P).right_inv (mem_target_stereographic P v)

lemma neg_mem_compl_of_mem_punctured (P : S3) (x : (sphereBallChart P).Punctured) :
    (-(x : S3) : S3) ∈ ({P}ᶜ : Set S3) := by
  intro hx
  have hcap : 0 ≤ ⟪((x : S3) : E4), (P : E4)⟫_ℝ :=
    (not_mem_chart_ball_iff P (x : S3)).mp x.2
  have hneg : ⟪((-((x : S3)) : S3) : E4), (P : E4)⟫_ℝ ≤ 0 := by
    have hcoe : ((-((x : S3)) : S3) : E4) = -((x : S3) : E4) := by simp
    rw [hcoe, inner_neg_left]
    linarith
  rw [hx, inner_self_eq_norm_sq_to_K, norm_coe_sphere P] at hneg
  norm_num at hneg

section Fill

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M]

def capFillMap (P : S3) (c : BallChart 3 (𝓡 3) M) :
    (sphereBallChart P).Punctured → {x : M // x ∈ c.chart '' Metric.closedBall (0 : E3) 1} :=
  fun x => ⟨c.chart (capRadialMap (capPoint P x)),
    ⟨capRadialMap (capPoint P x), by
      rw [← capRadialMap_image_closedBall]
      exact ⟨_, by simpa only [Metric.mem_closedBall, dist_zero_right] using (capPoint P x).2,
        rfl⟩, rfl⟩⟩

omit [T2Space M] in
@[simp]
lemma capFillMap_val (P : S3) (c : BallChart 3 (𝓡 3) M)
    (x : (sphereBallChart P).Punctured) :
    (capFillMap P c x : M) = c.chart (capRadialMap (capPoint P x)) := rfl

omit [T2Space M] in
lemma capFillMap_mem (P : S3) (c : BallChart 3 (𝓡 3) M)
    (x : (sphereBallChart P).Punctured) :
    capRadialMap (capPoint P x) ∈ c.chart.source :=
  c.closedBall_one_subset_source (by
    rw [← capRadialMap_image_closedBall]
    exact ⟨_, by simpa only [Metric.mem_closedBall, dist_zero_right] using (capPoint P x).2,
      rfl⟩)

omit [T2Space M] in
lemma continuous_capFillMap (P : S3) (c : BallChart 3 (𝓡 3) M) :
    Continuous (capFillMap P c) := by
  refine Continuous.subtype_mk ?_ _
  have hcont : Continuous fun x : (sphereBallChart P).Punctured => capRadialMap (capPoint P x) :=
    contDiff_capRadialMap.continuous.comp
      (continuous_subtype_val.comp (continuous_capPoint P))
  exact c.chart.contMDiffOn_toFun.continuousOn.comp_continuous hcont (capFillMap_mem P c)

omit [T2Space M] in
lemma capFillMap_injective (P : S3) (c : BallChart 3 (𝓡 3) M) :
    Function.Injective (capFillMap P c) := by
  intro x y hxy
  have h1 : capRadialMap (capPoint P x) = capRadialMap (capPoint P y) :=
    c.chart.toPartialEquiv.injOn (capFillMap_mem P c x) (capFillMap_mem P c y)
      (congrArg Subtype.val hxy)
  have h2 := capRadialMap_injOn (capPoint P x).2 (capPoint P y).2 h1
  have h3 : (stereographic' 3 P) (-(x : S3)) = (stereographic' 3 P) (-(y : S3)) := by
    rw [capPoint_apply, capPoint_apply] at h2
    exact h2
  have h4 : (-(x : S3) : S3) = -(y : S3) := by
    rw [← (stereographic' 3 P).left_inv
        (mem_source_stereographic P (neg_mem_compl_of_mem_punctured P x)),
      ← (stereographic' 3 P).left_inv
        (mem_source_stereographic P (neg_mem_compl_of_mem_punctured P y)), h3]
  exact Subtype.ext (neg_injective h4)

omit [T2Space M] in
lemma capFillMap_surjective (P : S3) (c : BallChart 3 (𝓡 3) M) :
    Function.Surjective (capFillMap P c) := by
  rintro ⟨y, w, hw, rfl⟩
  have hw1 : ‖w‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hw
  have hwmem : w ∈ Metric.closedBall (0 : E3) 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hw1
  obtain ⟨v, hv, hvw⟩ := capRadialMap_surjOn hwmem
  obtain ⟨x, hx⟩ := capPoint_surjective P
    ⟨v, by simpa only [Metric.mem_closedBall, dist_zero_right] using hv⟩
  exact ⟨x, Subtype.ext (by rw [capFillMap_val, hx, hvw])⟩

noncomputable def capFill (P : S3) (c : BallChart 3 (𝓡 3) M) :
    (sphereBallChart P).Punctured ≃ₜ {x : M // x ∈ c.chart '' Metric.closedBall (0 : E3) 1} :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (capFillMap P c)
      ⟨capFillMap_injective P c, capFillMap_surjective P c⟩)
    (continuous_capFillMap P c)

@[simp]
lemma capFill_apply (P : S3) (c : BallChart 3 (𝓡 3) M)
    (x : (sphereBallChart P).Punctured) :
    capFill P c x = capFillMap P c x := rfl

theorem capFill_boundary (P : S3) (c : BallChart 3 (𝓡 3) M)
    (z : Metric.sphere (0 : E3) 1) :
    capFill P c ((sphereBallChart P).boundaryMap (sphereAnti z)) =
      ⟨c.chart z, ⟨z, Metric.mem_closedBall.mpr (le_of_eq (Metric.mem_sphere.mp z.2)), rfl⟩⟩ := by
  refine Subtype.ext ?_
  rw [capFill_apply, capFillMap_val, capRadialMap_capPoint_boundary]

theorem capFill_radialRightClamp (P : S3) (c : BallChart 3 (𝓡 3) M)
    (z : Metric.sphere (0 : E3) 1) (p : ConnectedSumQuotient.CollarDomain)
    (hp : (p.2 : ℝ) < 0) :
    capFill P c (ConnectedSumQuotient.radialRightClamp (sphereBallChart P) (sphereAnti z) p) =
      ⟨c.chart ((1 + (p.2 : ℝ)) • (z : E3)),
        ⟨(1 + (p.2 : ℝ)) • (z : E3), by
          rw [Metric.mem_closedBall, dist_zero_right,
            BallChart.norm_radial z (by linarith [p.2.2.1])]
          linarith [p.2.2.2], rfl⟩⟩ := by
  refine Subtype.ext ?_
  rw [capFill_apply, capFillMap_val, capRadialMap_capPoint_radialRightClamp P z p hp]

end Fill
end DifferentialGeometry.Topology.SphereUnitFilling

namespace DifferentialGeometry.Topology

namespace ConnectedSumUnit

universe u

variable {M : ConnectedClosedOrientedManifold.{u} 3}

noncomputable def uliftSphereHomeomorph :
    ULift.{u} SphereUnitFilling.S3 ≃ₜ SphereUnitFilling.S3 where
  toFun x := ULift.down x
  invFun x := ULift.up x
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_uliftDown
  continuous_invFun := continuous_uliftUp

@[simp]
theorem uliftSphereHomeomorph_apply (x : ULift.{u} SphereUnitFilling.S3) :
    uliftSphereHomeomorph x = ULift.down x := rfl

theorem puncturedImage_ulift (P : SphereUnitFilling.S3)
    (d : OrientedBallChart standardThreeSphereLift.{u}.toClosedOrientedManifold)
    (hd : ∀ u : csE3, ULift.down (d.toBallChart.chart u)
      = (SphereUnitFilling.sphereBallChart P).chart u) :
    uliftSphereHomeomorph '' (d.toBallChart.chart '' Metric.ball (0 : csE3) 1)
      = (SphereUnitFilling.sphereBallChart P).chart '' Metric.ball (0 : csE3) 1 := by
  ext y
  constructor
  · rintro ⟨x, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨v, hv, (hd v).symm⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨ULift.up ((SphereUnitFilling.sphereBallChart P).chart v),
      ⟨v, hv, ((congrArg ULift.up (hd v).symm).trans (ULift.up_down _)).symm⟩, rfl⟩

theorem puncturedHomeomorph_apply_val (P : SphereUnitFilling.S3)
    (d : OrientedBallChart standardThreeSphereLift.{u}.toClosedOrientedManifold)
    (hd : ∀ u : csE3, ULift.down (d.toBallChart.chart u)
      = (SphereUnitFilling.sphereBallChart P).chart u)
    (q : d.toBallChart.Punctured) :
    ((BallChart.puncturedHomeomorphOfImage d.toBallChart
        (SphereUnitFilling.sphereBallChart P) uliftSphereHomeomorph
        (puncturedImage_ulift P d hd) q
      : (SphereUnitFilling.sphereBallChart P).Punctured) : SphereUnitFilling.S3)
      = ULift.down q.1 := rfl

noncomputable def unitFillingOfSphereChart (P : SphereUnitFilling.S3)
    (d : OrientedBallChart standardThreeSphereLift.{u}.toClosedOrientedManifold)
    (hd : ∀ u : csE3, ULift.down (d.toBallChart.chart u)
      = (SphereUnitFilling.sphereBallChart P).chart u)
    (c : OrientedBallChart M.toClosedOrientedManifold) :
    UnitFilling c d boundaryAttachment where
  fill := (BallChart.puncturedHomeomorphOfImage d.toBallChart
      (SphereUnitFilling.sphereBallChart P) uliftSphereHomeomorph
      (puncturedImage_ulift P d hd)).trans (SphereUnitFilling.capFill P c.toBallChart)
  map_boundary := by
    intro z
    refine Subtype.ext ?_
    rw [Homeomorph.trans_apply]
    have hbd : (BallChart.puncturedHomeomorphOfImage d.toBallChart
          (SphereUnitFilling.sphereBallChart P) uliftSphereHomeomorph
          (puncturedImage_ulift P d hd))
          (d.toBallChart.boundaryMap (boundaryAttachment.1 z))
        = (SphereUnitFilling.sphereBallChart P).boundaryMap
          (SphereUnitFilling.sphereAnti z) := by
      refine Subtype.ext ?_
      rw [puncturedHomeomorph_apply_val P d hd]
      rw [BallChart.boundaryMap_val]
      exact hd (SphereUnitFilling.sphereAnti z)
    rw [hbd]
    exact congrArg Subtype.val
      (SphereUnitFilling.capFill_boundary P c.toBallChart z)

@[simp]
theorem unitFillingOfSphereChart_fill (P : SphereUnitFilling.S3)
    (d : OrientedBallChart standardThreeSphereLift.{u}.toClosedOrientedManifold)
    (hd : ∀ u : csE3, ULift.down (d.toBallChart.chart u)
      = (SphereUnitFilling.sphereBallChart P).chart u)
    (c : OrientedBallChart M.toClosedOrientedManifold)
    (q : d.toBallChart.Punctured) :
    @DFunLike.coe
      (@BallChart.Punctured (EuclideanSpace ℝ (Fin 3)) _ _
        (EuclideanSpace ℝ (Fin 3)) _ 3 (𝓡 3) (ULift.{u} SphereUnitFilling.S3)
        standardThreeSphereLift.{u}.topology standardThreeSphereLift.{u}.charts
        d.toBallChart ≃ₜ
        {x : M.Carrier // x ∈ BallImage c}) _ _ _
      (unitFillingOfSphereChart P d hd c).fill q
      = (SphereUnitFilling.capFill P c.toBallChart)
        ((BallChart.puncturedHomeomorphOfImage d.toBallChart
          (SphereUnitFilling.sphereBallChart P) uliftSphereHomeomorph
          (puncturedImage_ulift P d hd)) q) := rfl

theorem ballComplementCollar_unitFillingOfSphereChart (P : SphereUnitFilling.S3)
    (d : OrientedBallChart standardThreeSphereLift.{u}.toClosedOrientedManifold)
    (hd : ∀ u : csE3, ULift.down (d.toBallChart.chart u)
      = (SphereUnitFilling.sphereBallChart P).chart u)
    (c : OrientedBallChart M.toClosedOrientedManifold) :
    BallComplementCollar (unitFillingOfSphereChart P d hd c) := by
  intro p hp
  have hbd : (BallChart.puncturedHomeomorphOfImage d.toBallChart
        (SphereUnitFilling.sphereBallChart P) uliftSphereHomeomorph
        (puncturedImage_ulift P d hd))
        (ConnectedSumQuotient.radialRightClamp d.toBallChart
          (boundaryAttachment.1 p.1) p)
      = ConnectedSumQuotient.radialRightClamp
          (SphereUnitFilling.sphereBallChart P) (SphereUnitFilling.sphereAnti p.1) p := by
    refine Subtype.ext ?_
    rw [puncturedHomeomorph_apply_val P d hd]
    rw [ConnectedSumQuotient.radialRightClamp_of_neg d.toBallChart
      (boundaryAttachment.1 p.1) p hp]
    rw [ConnectedSumQuotient.radialRightClamp_of_neg
      (SphereUnitFilling.sphereBallChart P) (SphereUnitFilling.sphereAnti p.1) p hp]
    refine (congrArg ULift.down (BallChart.radialMap_val (c := d.toBallChart)
      (boundaryAttachment.1 p.1) (1 - (p.2 : ℝ)) _)).trans ?_
    exact hd _
  have hfill := congrArg Subtype.val
    (unitFillingOfSphereChart_fill P d hd c
      (ConnectedSumQuotient.radialRightClamp d.toBallChart (boundaryAttachment.1 p.1) p))
  rw [hbd] at hfill
  exact hfill.trans (congrArg Subtype.val
    (SphereUnitFilling.capFill_radialRightClamp P c.toBallChart p.1 p hp))

end ConnectedSumUnit

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/SphereCapFilling.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/SphereCapFillingSmooth.lean ======
section


set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff Topology InnerProductSpace
open Function

namespace DifferentialGeometry.Topology.SphereUnitFilling

lemma chart_image_closedBall (P : S3) :
    (sphereBallChart P).chart '' Metric.closedBall (0 : E3) 1
      = {x : S3 | ⟪(x : E4), (P : E4)⟫_ℝ ≤ 0} := by
  have himg : (sphereBallChart P).chart '' Metric.closedBall (0 : E3) 1
      = (stereographic' 3 P).symm '' Metric.closedBall (0 : E3) 2 := by
    have hfun : (sphereBallChart P).chart '' Metric.closedBall (0 : E3) 1 =
        ((fun v : E3 => (stereographic' 3 P).symm v) ∘
          (fun u : E3 => -((2 : ℝ) • u))) '' Metric.closedBall (0 : E3) 1 := rfl
    rw [hfun, Set.image_comp]
    congr 1
    ext v
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hu ⊢
      rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    · intro hv
      refine ⟨-(((2 : ℝ)⁻¹) • v), ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right] at hv ⊢
        rw [norm_neg, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr (by norm_num : (0 : ℝ) < 2))]
        linarith
      · simp only [smul_neg, smul_smul, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
          neg_neg, one_smul]
  rw [himg]
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hv
    rw [Set.mem_ofPred_eq, inner_stereographic_symm_apply]
    have hnum : ‖v‖ ^ 2 - 4 ≤ 0 := by nlinarith [norm_nonneg v, hv]
    exact div_nonpos_of_nonpos_of_nonneg hnum (by positivity)
  · intro hx
    have hxle : ⟪(x : E4), (P : E4)⟫_ℝ ≤ 0 := hx
    have hxP : x ≠ P := by
      intro h
      rw [h, inner_self_eq_norm_sq_to_K, norm_coe_sphere P] at hxle
      norm_num at hxle
    refine ⟨(stereographic' 3 P) x, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      have hval : ⟪(x : E4), (P : E4)⟫_ℝ =
          (‖(stereographic' 3 P) x‖ ^ 2 - 4) / (‖(stereographic' 3 P) x‖ ^ 2 + 4) := by
        conv_lhs => rw [← (stereographic' 3 P).left_inv (mem_source_stereographic P hxP)]
        exact inner_stereographic_symm_apply P _
      rw [hval] at hxle
      have hpos : (0 : ℝ) < ‖(stereographic' 3 P) x‖ ^ 2 + 4 := by
        nlinarith [sq_nonneg ‖(stereographic' 3 P) x‖]
      have hnum : ‖(stereographic' 3 P) x‖ ^ 2 - 4 ≤ 0 := by
        rcases div_nonpos_iff.mp hxle with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact absurd h2 (not_le_of_gt hpos)
        · exact h1
      nlinarith [hnum, norm_nonneg ((stereographic' 3 P) x)]
    · exact (stereographic' 3 P).left_inv (mem_source_stereographic P hxP)

lemma mem_interior_iff (P : S3) (x : S3) :
    x ∈ (sphereBallChart P).interior ↔ 0 < ⟪(x : E4), (P : E4)⟫_ℝ := by
  rw [BallChart.mem_interior, chart_image_closedBall]
  simp only [Set.mem_ofPred_eq, not_le]

universe u

lemma neg_ne_pole_of_mem_interior {P : S3} {y : S3} (hy : y ∈ (sphereBallChart P).interior) :
    (-(y) : S3) ≠ P := by
  intro h
  have hpos := (mem_interior_iff P y).mp hy
  have hyco : (y : E4) = -(P : E4) := by
    have hc := congrArg (fun z : S3 => (z : E4)) h
    exact neg_eq_iff_eq_neg.mp hc
  rw [hyco, inner_neg_left, inner_self_eq_norm_sq_to_K, norm_coe_sphere P] at hpos
  norm_num at hpos

lemma norm_stereographic_neg_lt_two {P : S3} {y : S3} (hy : y ∈ (sphereBallChart P).interior) :
    ‖stereographic' 3 P (-(y))‖ < 2 := by
  have hpos := (mem_interior_iff P y).mp hy
  have hyP := neg_ne_pole_of_mem_interior hy
  have hleft := (stereographic' 3 P).left_inv (mem_source_stereographic P hyP)
  have hcoord : ⟪((-(y) : S3) : E4), (P : E4)⟫_ℝ =
      (‖stereographic' 3 P (-(y))‖ ^ 2 - 4) / (‖stereographic' 3 P (-(y))‖ ^ 2 + 4) := by
    conv_lhs => rw [← hleft]
    exact inner_stereographic_symm_apply P _
  have hcoe : ((-(y) : S3) : E4) = -(y : E4) := by simp
  have hneg : ⟪((-(y) : S3) : E4), (P : E4)⟫_ℝ < 0 := by
    rw [hcoe, inner_neg_left]
    linarith
  rw [hcoord] at hneg
  have hden : (0 : ℝ) < ‖stereographic' 3 P (-(y))‖ ^ 2 + 4 := by
    nlinarith [sq_nonneg ‖stereographic' 3 P (-(y))‖]
  rcases div_neg_iff.mp hneg with ⟨_, h2⟩ | ⟨h1, _⟩
  · exact absurd h2 (not_lt_of_ge (le_of_lt hden))
  · nlinarith [h1, norm_nonneg (stereographic' 3 P (-(y)))]

lemma norm_capRadialMap_stereographic_neg_lt_one {P : S3} {y : S3}
    (hy : y ∈ (sphereBallChart P).interior) :
    ‖capRadialMap (stereographic' 3 P (-(y)))‖ ≤ 1 := by
  have hlt := norm_stereographic_neg_lt_two hy
  have hle : ‖stereographic' 3 P (-(y))‖ ≤ 2 := le_of_lt hlt
  rcases eq_or_lt_of_le (norm_nonneg (stereographic' 3 P (-(y)))) with h0 | h0
  · have hv0 : stereographic' 3 P (-(y)) = 0 := norm_eq_zero.mp h0.symm
    rw [hv0]
    simp [capRadialMap]
  · exact norm_capRadialMap_le_one h0 hle

lemma isLocalDiffeomorphAt_stereographic (P : S3) {z : S3} (hz : z ∈ ({P}ᶜ : Set S3)) :
    IsLocalDiffeomorphAt (𝓡 3) 𝓘(ℝ, E3) ∞ (fun z : S3 => stereographic' 3 P z) z := by
  refine ⟨{ toFun := fun z : S3 => stereographic' 3 P z
            invFun := fun v : E3 => (stereographic' 3 P).symm v
            source := {P}ᶜ
            target := Set.univ
            map_source' := fun w hw => Set.mem_univ _
            map_target' := fun v _ => by
              have hv : v ∈ (stereographic' 3 P).target := by
                rw [stereographic'_target]
                exact Set.mem_univ v
              simpa only [stereographic'_source] using (stereographic' 3 P).map_target hv
            left_inv' := fun w hw => (stereographic' 3 P).left_inv (by
              simpa only [stereographic'_source] using hw)
            right_inv' := fun v _ => (stereographic' 3 P).right_inv (by
              rw [stereographic'_target]
              exact Set.mem_univ v)
            open_source := isClosed_singleton.isOpen_compl
            open_target := isOpen_univ
            contMDiffOn_toFun := contMDiffOn_stereographic P
            contMDiffOn_invFun := contMDiffOn_stereographic_symm P },
    hz, fun w _ => rfl⟩

variable {M : ConnectedClosedOrientedManifold.{u} 3}

theorem isLocalDiffeomorphAt_sphereFill (P : S3) (c : BallChart 3 (𝓡 3) M.Carrier)
    (y : S3) (hy : y ∈ (sphereBallChart P).interior) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
      (fun y : S3 => c.chart (capRadialMap (stereographic' 3 P (-(y))))) y := by
  have hz : (-(y) : S3) ∈ ({P}ᶜ : Set S3) := neg_ne_pole_of_mem_interior hy
  have h1 : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (fun y : S3 => -(y)) y :=
    (Manifold.sphereAntipodalDiffeomorph (n := 3) (E := E4)).isLocalDiffeomorph y
  have h2 : IsLocalDiffeomorphAt (𝓡 3) 𝓘(ℝ, E3) ∞ (fun z : S3 => stereographic' 3 P z) (-(y)) :=
    isLocalDiffeomorphAt_stereographic P hz
  have h12 : IsLocalDiffeomorphAt (𝓡 3) 𝓘(ℝ, E3) ∞
      (fun y : S3 => stereographic' 3 P (-(y))) y :=
    h1.comp (K := 𝓘(ℝ, E3)) (P := E3) h2
  have h3 : IsLocalDiffeomorphAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) ∞ capRadialMap
      (stereographic' 3 P (-(y))) :=
    isLocalDiffeomorph_capRadialMap _
  have h123 : IsLocalDiffeomorphAt (𝓡 3) 𝓘(ℝ, E3) ∞
      (fun y : S3 => capRadialMap (stereographic' 3 P (-(y)))) y :=
    h12.comp (K := 𝓘(ℝ, E3)) (P := E3) h3
  have h4 : IsLocalDiffeomorphAt 𝓘(ℝ, E3) (𝓡 3) ∞ (fun v : E3 => c.chart v)
      (capRadialMap (stereographic' 3 P (-(y)))) :=
    PartialDiffeomorph.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ c.chart
      (c.closedBall_one_subset_source (Metric.mem_closedBall.mpr (by
        rw [dist_zero_right]
        exact norm_capRadialMap_stereographic_neg_lt_one hy)))
  exact h123.comp (K := 𝓡 3) (P := M.Carrier) h4

end DifferentialGeometry.Topology.SphereUnitFilling

namespace DifferentialGeometry.Topology

namespace ConnectedSumUnit

open SphereUnitFilling

universe u

variable {M : ConnectedClosedOrientedManifold.{u} 3}

lemma mem_interior_lift {P : SphereUnitFilling.S3}
    (d : OrientedBallChart standardThreeSphereLift.{u}.toClosedOrientedManifold)
    (hd : ∀ u : csE3, ULift.down (d.toBallChart.chart u)
      = (SphereUnitFilling.sphereBallChart P).chart u)
    (x : d.toBallChart.interior) :
    ULift.down x.1 ∈ (SphereUnitFilling.sphereBallChart P).interior := by
  have himg : ∀ y : ULift.{u} SphereUnitFilling.S3,
      (y ∈ d.toBallChart.chart '' Metric.closedBall (0 : csE3) 1)
        ↔ (ULift.down y ∈ (SphereUnitFilling.sphereBallChart P).chart ''
            Metric.closedBall (0 : csE3) 1) := by
    intro y
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, hu, (hd u).symm⟩
    · rintro ⟨u, hu, hu'⟩
      exact ⟨u, hu, ULift.down_injective (by rw [hd u]; exact hu')⟩
  have hnot : x.1 ∉ d.toBallChart.chart '' Metric.closedBall (0 : csE3) 1 := by
    have hx := x.2
    rw [BallChart.mem_interior] at hx
    exact hx
  refine (SphereUnitFilling.mem_interior_iff P _).mpr ?_
  have h1 : ULift.down x.1 ∉ (SphereUnitFilling.sphereBallChart P).chart ''
      Metric.closedBall (0 : csE3) 1 :=
    fun h => hnot ((himg _).mpr h)
  rw [SphereUnitFilling.chart_image_closedBall] at h1
  have h2 : ¬ (⟪(ULift.down (α := SphereUnitFilling.S3) x.1 : E4), (P : E4)⟫_ℝ ≤ 0) :=
    fun h => h1 h
  exact not_le.mp h2

theorem unitFillingOfSphereChart_fill_eq (P : SphereUnitFilling.S3)
    (d : OrientedBallChart standardThreeSphereLift.{u}.toClosedOrientedManifold)
    (hd : ∀ u : csE3, ULift.down (d.toBallChart.chart u)
      = (SphereUnitFilling.sphereBallChart P).chart u)
    (c : OrientedBallChart M.toClosedOrientedManifold) (x : d.toBallChart.interior) :
    ((unitFillingOfSphereChart P d hd c).fill (d.toBallChart.interiorToPunctured x) : M.Carrier)
      = c.toBallChart.chart
        (SphereUnitFilling.capRadialMap
          (stereographic' 3 P (-(ULift.down (α := SphereUnitFilling.S3) x.1)))) := by
  have hΦ : ((BallChart.puncturedHomeomorphOfImage d.toBallChart
        (SphereUnitFilling.sphereBallChart P) uliftSphereHomeomorph
        (puncturedImage_ulift P d hd)) (d.toBallChart.interiorToPunctured x)
      : SphereUnitFilling.S3) = (ULift.down (α := SphereUnitFilling.S3) x.1) := by
    rw [puncturedHomeomorph_apply_val P d hd]
    rfl
  have hfill := congrArg Subtype.val
    (unitFillingOfSphereChart_fill P d hd c (d.toBallChart.interiorToPunctured x))
  refine hfill.trans ?_
  rw [SphereUnitFilling.capFill_apply, SphereUnitFilling.capFillMap_val,
    SphereUnitFilling.capPoint_apply, hΦ]

theorem ballComplementSmooth_unitFillingOfSphereChart (P : SphereUnitFilling.S3)
    (d : OrientedBallChart standardThreeSphereLift.{u}.toClosedOrientedManifold)
    (hd : ∀ u : csE3, ULift.down (d.toBallChart.chart u)
      = (SphereUnitFilling.sphereBallChart P).chart u)
    (c : OrientedBallChart M.toClosedOrientedManifold) :
    BallComplementSmooth (unitFillingOfSphereChart P d hd c) := by
  intro x
  refine isLocalDiffeomorphAt_of_eventuallyEq
    (Filter.Eventually.of_forall fun y => unitFillingOfSphereChart_fill_eq P d hd c y) ?_
  have hsub : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
      (fun x : d.toBallChart.interior => x.1) x :=
    isLocalDiffeomorphAt_subtype_val d.toBallChart.interior x
  have hulift : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
      (fun y : standardThreeSphereLift.{u}.Carrier => ULift.down y) x.1 := by
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (ULift.{u} SphereUnitFilling.S3) :=
      DifferentialGeometry.Topology.uliftChartedSpace _ _
    let _ : IsManifold (𝓡 3) ∞ (ULift.{u} SphereUnitFilling.S3) :=
      DifferentialGeometry.Topology.isManifold_ulift (𝓡 3) SphereUnitFilling.S3
    have h := (DifferentialGeometry.Topology.uliftDiffeomorph (𝓡 3) SphereUnitFilling.S3).symm
      |>.isLocalDiffeomorph x.1
    refine isLocalDiffeomorphAt_of_eventuallyEq ?_ h
    filter_upwards with y
    exact (DifferentialGeometry.Topology.uliftDiffeomorph_symm_apply (𝓡 3)
      SphereUnitFilling.S3 y).symm
  have hcomp : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
      (fun x : d.toBallChart.interior => ULift.down (α := SphereUnitFilling.S3) x.1) x :=
    hsub.comp (K := 𝓡 3) (P := SphereUnitFilling.S3) hulift
  have hamb : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
      (fun y : SphereUnitFilling.S3 => c.toBallChart.chart
        (SphereUnitFilling.capRadialMap (stereographic' 3 P (-(y))))) (ULift.down x.1) :=
    isLocalDiffeomorphAt_sphereFill P c.toBallChart _ (mem_interior_lift d hd x)
  have hfinal : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
      (fun x : d.toBallChart.interior => c.toBallChart.chart
        (SphereUnitFilling.capRadialMap
          (stereographic' 3 P (-(ULift.down (α := SphereUnitFilling.S3) x.1))))) x :=
    hcomp.comp (K := 𝓡 3) (P := M.Carrier) hamb
  exact hfinal

theorem nonempty_diffeomorph_connectedSum_sphere_right
    (X : ConnectedClosedOrientedManifold.{u} 3) (P : SphereUnitFilling.S3)
    (h : ∃ d : OrientedBallChart standardThreeSphereLift.{u}.toClosedOrientedManifold,
      ∀ u : csE3, ULift.down (d.toBallChart.chart u)
        = (SphereUnitFilling.sphereBallChart P).chart u) :
    Nonempty ((connectedSum X standardThreeSphereLift.{u}).toClosedOrientedManifold.Carrier
      ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.toClosedOrientedManifold.Carrier) := by
  obtain ⟨d, hd⟩ := h
  let c := orientedBallChart X
  let c' := orientedBallChart X
  let d' := orientedBallChart standardThreeSphereLift.{u}
  obtain ⟨e₁⟩ := nonempty_diffeomorph_of_unitFilling
    (unitFillingOfSphereChart P d hd c)
    (ballComplementCollar_unitFillingOfSphereChart P d hd c)
    (ballComplementSmooth_unitFillingOfSphereChart P d hd c)
  have hΦ : Manifold.BallChartTransport c.toBallChart c'.toBallChart :=
    ballChartTransport_of_orientedBallCharts X c c'
  have hΨ : Manifold.BallChartTransport d.toBallChart d'.toBallChart :=
    ballChartTransport_of_orientedBallCharts standardThreeSphereLift.{u} d d'
  obtain ⟨e₂⟩ := nonempty_connectedSumQuotient_diffeomorph_of_ballChartTransport
    c c' d d' boundaryAttachment hΦ hΨ
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3))
      (ConnectedSumQuotient c.toBallChart d.toBallChart boundaryAttachment.1.toHomeomorph) :=
    ConnectedSumQuotient.csChartedSpace c.toBallChart d.toBallChart
      boundaryAttachment.1.toHomeomorph
  let _ : IsManifold (𝓡 3) ∞
      (ConnectedSumQuotient c.toBallChart d.toBallChart boundaryAttachment.1.toHomeomorph) :=
    ConnectedSumQuotient.csIsManifold c.toBallChart d.toBallChart
      boundaryAttachment.1.toHomeomorph
      (ConnectedSumQuotient.contDiffOn_reflectMap boundaryAttachment.1)
      (ConnectedSumQuotient.contDiffOn_reflectMapInv boundaryAttachment.1)
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3))
      (ConnectedSumQuotient c'.toBallChart d'.toBallChart boundaryAttachment.1.toHomeomorph) :=
    ConnectedSumQuotient.csChartedSpace c'.toBallChart d'.toBallChart
      boundaryAttachment.1.toHomeomorph
  let _ : IsManifold (𝓡 3) ∞
      (ConnectedSumQuotient c'.toBallChart d'.toBallChart boundaryAttachment.1.toHomeomorph) :=
    ConnectedSumQuotient.csIsManifold c'.toBallChart d'.toBallChart
      boundaryAttachment.1.toHomeomorph
      (ConnectedSumQuotient.contDiffOn_reflectMap boundaryAttachment.1)
      (ConnectedSumQuotient.contDiffOn_reflectMapInv boundaryAttachment.1)
  exact ⟨e₂.symm.trans e₁⟩

end ConnectedSumUnit

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/SphereCapFillingSmooth.lean ======
