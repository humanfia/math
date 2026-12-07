-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Sobolev/Interval/Poincare.lean, DifferentialGeometry/Analysis/ODE/IndexForm/Positivity.lean, DifferentialGeometry/Geometry/Comparison/Variation/Jacobi/EndpointPositivity.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.OpenPos
import Submission.DG.Geometry.Comparison.Variation.PerpendicularFrame.IndexForm
import Submission.DG.Geometry.Connection.ParallelTransport.Frame
import Submission.DG.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Interval/Poincare.lean ======
section


open Set intervalIntegral MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

namespace DifferentialGeometry.Analysis

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private def endWeight (a d t : ℝ) : ℝ :=
  a * Real.tan (Real.pi / 2 - a * (t + d))

private theorem hasDerivAt_endWeight
    {a d t : ℝ}
    (hangle :
      Real.pi / 2 - a * (t + d) ∈
        Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    HasDerivAt (endWeight a d) (-a ^ 2 - (endWeight a d t) ^ 2) t := by
  let θ : ℝ := Real.pi / 2 - a * (t + d)
  have hcos : Real.cos θ ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo hangle).ne'
  have hshift : HasDerivAt (fun s : ℝ => s + d) 1 t :=
    (hasDerivAt_id t).add_const d
  have harg :
      HasDerivAt (fun s : ℝ => Real.pi / 2 - a * (s + d)) (-a) t := by
    change HasDerivAt ((fun _ : ℝ => Real.pi / 2) - fun s => a * (s + d)) (-a) t
    simpa only [zero_sub, mul_one] using
      (hasDerivAt_const t (Real.pi / 2)).sub (hshift.const_mul a)
  have htan :
      HasDerivAt
        (fun s : ℝ => Real.tan (Real.pi / 2 - a * (s + d)))
        ((1 / Real.cos θ ^ 2) * (-a)) t := by
    change HasDerivAt (Real.tan ∘ fun s : ℝ => Real.pi / 2 - a * (s + d))
      ((1 / Real.cos θ ^ 2) * (-a)) t
    exact (Real.hasDerivAt_tan hcos).comp t harg
  have hscaled := htan.const_mul a
  change HasDerivAt (fun y => a * Real.tan (Real.pi / 2 - a * (y + d)))
    (-a ^ 2 - (endWeight a d t) ^ 2) t
  apply hscaled.congr_deriv
  rw [endWeight, Real.tan_eq_sin_div_cos]
  change a * (1 / Real.cos θ ^ 2 * -a) =
    -a ^ 2 - (a * (Real.sin θ / Real.cos θ)) ^ 2
  field_simp [hcos]
  nlinarith [Real.sin_sq_add_cos_sq θ]

private theorem poincare_unit_interval_subcritical
    {a : ℝ} (ha : 0 < a) (haπ : a < Real.pi / 2)
    {y v : ℝ → F}
    (hy : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt y (v t) (Set.Icc (0 : ℝ) 1) t)
    (hv : ContinuousOn v (Set.Icc (0 : ℝ) 1))
    (hy0 : y 0 = 0) :
    a ^ 2 * (∫ t in (0 : ℝ)..1, (⟪y t, y t⟫ : ℝ)) ≤
      ∫ t in (0 : ℝ)..1, (⟪v t, v t⟫ : ℝ) := by
  let d : ℝ := (Real.pi / 2 - a) / (2 * a)
  let φ : ℝ → ℝ := endWeight a d
  let Q : ℝ → ℝ := fun t => φ t * (⟪y t, y t⟫ : ℝ)
  let dQ : ℝ → ℝ := fun t =>
    (-a ^ 2 - (φ t) ^ 2) * (⟪y t, y t⟫ : ℝ) +
      φ t * ((⟪v t, y t⟫ : ℝ) + (⟪y t, v t⟫ : ℝ))
  let S : ℝ → ℝ := fun t =>
    (⟪v t - φ t • y t, v t - φ t • y t⟫ : ℝ)
  have hd : 0 < d := by
    exact div_pos (sub_pos.mpr haπ) (mul_pos (by norm_num) ha)
  have had : a * (1 + d) < Real.pi / 2 := by
    have ha0 : a ≠ 0 := ha.ne'
    have had_eq : a * d = (Real.pi / 2 - a) / 2 := by
      dsimp only [d]
      field_simp
    calc
      a * (1 + d) = a + a * d := by ring
      _ = a + (Real.pi / 2 - a) / 2 := by rw [had_eq]
      _ < Real.pi / 2 := by linarith
  have hangle : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Real.pi / 2 - a * (t + d) ∈
        Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    intro t ht
    have htd : 0 < t + d := add_pos_of_nonneg_of_pos ht.1 hd
    have htd_le : t + d ≤ 1 + d := by
      simpa only [add_comm] using add_le_add_right ht.2 d
    have hmul_pos : 0 < a * (t + d) := mul_pos ha htd
    have hmul_lt : a * (t + d) < Real.pi / 2 :=
      (mul_le_mul_of_nonneg_left htd_le ha.le).trans_lt had
    constructor <;> linarith [Real.pi_pos]
  have hφderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt φ (-a ^ 2 - (φ t) ^ 2) t := by
    intro t ht
    exact hasDerivAt_endWeight (hangle t ht)
  have hφcont : ContinuousOn φ (Set.Icc (0 : ℝ) 1) :=
    fun t ht => (hφderiv t ht).continuousAt.continuousWithinAt
  have hycont : ContinuousOn y (Set.Icc (0 : ℝ) 1) :=
    fun t ht => (hy t ht).continuousWithinAt
  have hQderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt Q (dQ t) (Set.Icc (0 : ℝ) 1) t := by
    intro t ht
    have hinner := (hy t ht).inner ℝ (hy t ht)
    have hprod := (hφderiv t ht).hasDerivWithinAt.mul hinner
    change HasDerivWithinAt (φ * fun t => (⟪y t, y t⟫ : ℝ)) (dQ t)
      (Set.Icc (0 : ℝ) 1) t
    simpa only [dQ, real_inner_comm (y t) (v t)] using hprod
  have hQcont : ContinuousOn Q (Set.Icc (0 : ℝ) 1) :=
    hφcont.mul (hycont.inner hycont)
  have hdQcont : ContinuousOn dQ (Set.Icc (0 : ℝ) 1) :=
    ((continuousOn_const.sub (hφcont.pow 2)).mul (hycont.inner hycont)).add
      (hφcont.mul ((hv.inner hycont).add (hycont.inner hv)))
  have hdQint : IntervalIntegrable dQ volume (0 : ℝ) 1 :=
    (by
      have hcont : ContinuousOn dQ (Set.uIcc (0 : ℝ) 1) := by
        simpa only [uIcc_of_le zero_le_one] using hdQcont
      exact hcont.intervalIntegrable)
  have hFTC :
      (∫ t in (0 : ℝ)..1, dQ t) = Q 1 - Q 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
      zero_le_one hQcont
    · intro t ht
      exact
        ((hQderiv t (Set.Ioo_subset_Icc_self ht)).hasDerivAt
          (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt
    · exact hdQint
  have hQ0 : Q 0 = 0 := by
    simp only [Q, hy0, inner_zero_right, mul_zero]
  have hφ1 : 0 < φ 1 := by
    have hθ := hangle 1 ⟨zero_le_one, le_rfl⟩
    exact mul_pos ha
      (Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [hθ.1]) hθ.2)
  have hQ1 : 0 ≤ Q 1 :=
    mul_nonneg hφ1.le real_inner_self_nonneg
  have hSint : IntervalIntegrable S volume (0 : ℝ) 1 := by
    have hcont : ContinuousOn S (Set.Icc (0 : ℝ) 1) :=
      (hv.sub (hφcont.smul hycont)).inner
        (hv.sub (hφcont.smul hycont))
    have hcont' : ContinuousOn S (Set.uIcc (0 : ℝ) 1) := by
      simpa only [uIcc_of_le zero_le_one] using hcont
    exact hcont'.intervalIntegrable
  have hSnonneg : 0 ≤ ∫ t in (0 : ℝ)..1, S t :=
    intervalIntegral.integral_nonneg zero_le_one fun t _ =>
      real_inner_self_nonneg
  have hpoint : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (⟪v t, v t⟫ : ℝ) - a ^ 2 * (⟪y t, y t⟫ : ℝ) =
        S t + dQ t := by
    intro t _
    simp only [S, dQ, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm (y t) (v t)]
    ring
  have henergy :
      (∫ t in (0 : ℝ)..1,
          ((⟪v t, v t⟫ : ℝ) - a ^ 2 * (⟪y t, y t⟫ : ℝ))) =
        (∫ t in (0 : ℝ)..1, S t) + ∫ t in (0 : ℝ)..1, dQ t := by
    rw [intervalIntegral.integral_congr
      (g := fun t => S t + dQ t)
      (fun t ht => hpoint t (by
        simpa only [uIcc_of_le zero_le_one] using ht))]
    exact intervalIntegral.integral_add hSint hdQint
  have henergy_nonneg :
      0 ≤ ∫ t in (0 : ℝ)..1,
        ((⟪v t, v t⟫ : ℝ) - a ^ 2 * (⟪y t, y t⟫ : ℝ)) := by
    rw [henergy, hFTC, hQ0, sub_zero]
    exact add_nonneg hSnonneg hQ1
  have hvint :
      IntervalIntegrable (fun t => (⟪v t, v t⟫ : ℝ)) volume (0 : ℝ) 1 :=
    (by
      have hcont : ContinuousOn (fun t => (⟪v t, v t⟫ : ℝ))
          (Set.uIcc (0 : ℝ) 1) := by
        simpa only [uIcc_of_le zero_le_one] using hv.inner hv
      exact hcont.intervalIntegrable)
  have hyint :
      IntervalIntegrable (fun t => (⟪y t, y t⟫ : ℝ)) volume (0 : ℝ) 1 :=
    (by
      have hcont : ContinuousOn (fun t => (⟪y t, y t⟫ : ℝ))
          (Set.uIcc (0 : ℝ) 1) := by
        simpa only [uIcc_of_le zero_le_one] using hycont.inner hycont
      exact hcont.intervalIntegrable)
  rw [intervalIntegral.integral_sub hvint (hyint.const_mul (a ^ 2)),
    intervalIntegral.integral_const_mul] at henergy_nonneg
  linarith

private theorem poincare_unit_interval
    {y v : ℝ → F}
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt y (v t) (Icc (0 : ℝ) 1) t)
    (hv : ContinuousOn v (Icc (0 : ℝ) 1))
    (hy0 : y 0 = 0) :
    (Real.pi / 2) ^ 2 * (∫ t in (0 : ℝ)..1, (⟪y t, y t⟫ : ℝ)) ≤
      ∫ t in (0 : ℝ)..1, (⟪v t, v t⟫ : ℝ) := by
  let Y : ℝ := ∫ t in (0 : ℝ)..1, (⟪y t, y t⟫ : ℝ)
  let V : ℝ := ∫ t in (0 : ℝ)..1, (⟪v t, v t⟫ : ℝ)
  have hV : 0 ≤ V := intervalIntegral.integral_nonneg zero_le_one
    (fun _ _ => real_inner_self_nonneg)
  have hY : 0 ≤ Y := intervalIntegral.integral_nonneg zero_le_one
    (fun _ _ => real_inner_self_nonneg)
  change (Real.pi / 2) ^ 2 * Y ≤ V
  by_contra hbad
  have hlt : V < (Real.pi / 2) ^ 2 * Y := lt_of_not_ge hbad
  have hYpos : 0 < Y := by
    by_contra hyzero
    have : Y = 0 := le_antisymm (le_of_not_gt hyzero) hY
    rw [this, mul_zero] at hlt
    exact (not_lt_of_ge hV) hlt
  have hquot : V / Y < (Real.pi / 2) ^ 2 := (div_lt_iff₀ hYpos).mpr hlt
  obtain ⟨c, hc, hcp⟩ := exists_between hquot
  have hcpos : 0 < c := (div_nonneg hV hY).trans_lt hc
  have hsqrt : 0 < Real.sqrt c := Real.sqrt_pos.mpr hcpos
  have hsqrt2 : Real.sqrt c ^ 2 = c := Real.sq_sqrt hcpos.le
  have hsqrtpi : Real.sqrt c < Real.pi / 2 := by
    have : 0 < Real.pi / 2 := by positivity
    nlinarith
  have hp := poincare_unit_interval_subcritical
    hsqrt hsqrtpi hy hv hy0
  change Real.sqrt c ^ 2 * Y ≤ V at hp
  rw [hsqrt2] at hp
  have hcV : V < c * Y := (div_lt_iff₀ hYpos).mp hc
  exact (not_lt_of_ge hp) hcV

theorem poincare_interval_of_eq_zero_left
    {a b : ℝ} (hab : a ≤ b) {y v : ℝ → F}
    (hy : ∀ t ∈ Icc a b, HasDerivWithinAt y (v t) (Icc a b) t)
    (hv : ContinuousOn v (Icc a b)) (hya : y a = 0) :
    (Real.pi / 2) ^ 2 * (∫ t in a..b, (⟪y t, y t⟫ : ℝ)) ≤
      (b - a) ^ 2 * ∫ t in a..b, (⟪v t, v t⟫ : ℝ) := by
  obtain hab | rfl := hab.lt_or_eq
  · let c := b - a
    have hc : 0 < c := sub_pos.mpr hab
    have hmap : MapsTo (fun t : ℝ => c * t + a) (Icc 0 1) (Icc a b) := by
      intro t ht
      constructor <;> dsimp only [c] <;> nlinarith [mul_nonneg hc.le ht.1,
        mul_le_mul_of_nonneg_left ht.2 hc.le]
    have hder : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun t => y (c * t + a)) (c • v (c * t + a)) (Icc 0 1) t := by
      intro t ht
      exact (hy _ (hmap ht)).scomp (h := fun t : ℝ => c * t + a) t
        ((hasDerivAt_const_mul c).add_const a).hasDerivWithinAt hmap
    have hcont : ContinuousOn (fun t => c • v (c * t + a)) (Icc (0 : ℝ) 1) :=
      (hv.comp (continuousOn_const.mul continuousOn_id |>.add continuousOn_const) hmap).const_smul c
    have hzero : y (c * 0 + a) = 0 := by simpa using hya
    have hp := poincare_unit_interval hder hcont hzero
    have hY : (∫ t in (0 : ℝ)..1, (⟪y (c * t + a), y (c * t + a)⟫ : ℝ)) =
        c⁻¹ * ∫ t in a..b, (⟪y t, y t⟫ : ℝ) := by
      simpa only [mul_zero, zero_add, mul_one, c, sub_add_cancel, smul_eq_mul] using
        intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
          (fun t => (⟪y t, y t⟫ : ℝ)) hc.ne' a
    have hV : (∫ t in (0 : ℝ)..1, (⟪c • v (c * t + a), c • v (c * t + a)⟫ : ℝ)) =
        c ^ 2 * (c⁻¹ * ∫ t in a..b, (⟪v t, v t⟫ : ℝ)) := by
      have hvscale : (∫ t in (0 : ℝ)..1, (⟪v (c * t + a), v (c * t + a)⟫ : ℝ)) =
          c⁻¹ * ∫ t in a..b, (⟪v t, v t⟫ : ℝ) := by
        simpa only [mul_zero, zero_add, mul_one, c, sub_add_cancel, smul_eq_mul] using
          intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
            (fun t => (⟪v t, v t⟫ : ℝ)) hc.ne' a
      calc
        _ = ∫ t in (0 : ℝ)..1, c ^ 2 * (⟪v (c * t + a), v (c * t + a)⟫ : ℝ) := by
          apply intervalIntegral.integral_congr
          intro t ht
          simp only [inner_smul_left, inner_smul_right, conj_trivial]
          ring
        _ = c ^ 2 * ∫ t in (0 : ℝ)..1, (⟪v (c * t + a), v (c * t + a)⟫ : ℝ) :=
          intervalIntegral.integral_const_mul _ _
        _ = _ := by rw [hvscale]
    rw [hY, hV] at hp
    have hm := mul_le_mul_of_nonneg_left hp hc.le
    have hle : (Real.pi / 2) ^ 2 * (c * c⁻¹) *
          (∫ t in a..b, (⟪y t, y t⟫ : ℝ)) ≤
        c ^ 2 * (c * c⁻¹) * ∫ t in a..b, (⟪v t, v t⟫ : ℝ) := by
      nlinarith only [hm]
    simpa only [mul_inv_cancel₀ hc.ne', mul_one, c] using hle
  · simp

theorem poincare_interval_lt_of_eq_zero_left
    {a b κ : ℝ} (hab : a < b) {y v : ℝ → F}
    (hy : ∀ t ∈ Icc a b, HasDerivWithinAt y (v t) (Icc a b) t)
    (hv : ContinuousOn v (Icc a b)) (hya : y a = 0)
    (hy_ne : ¬ EqOn y (fun _ => 0) (Icc a b))
    (hκ : κ * (b - a) ^ 2 < (Real.pi / 2) ^ 2) :
    κ * (∫ t in a..b, (⟪y t, y t⟫ : ℝ)) <
      ∫ t in a..b, (⟪v t, v t⟫ : ℝ) := by
  have hycont : ContinuousOn y (Icc a b) := fun t ht => (hy t ht).continuousWithinAt
  have hyint : IntervalIntegrable (fun t => (⟪y t, y t⟫ : ℝ)) volume a b :=
    (hycont.inner hycont).intervalIntegrable_of_Icc hab.le
  have hY : 0 < ∫ t in a..b, (⟪y t, y t⟫ : ℝ) := by
    have hnonneg : 0 ≤ ∫ t in a..b, (⟪y t, y t⟫ : ℝ) :=
      intervalIntegral.integral_nonneg hab.le (fun _ _ => real_inner_self_nonneg)
    apply lt_of_le_of_ne hnonneg
    intro heq
    have hae := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hab.le
      (Filter.Eventually.of_forall (fun t => (real_inner_self_nonneg : 0 ≤ ⟪y t, y t⟫)))
      hyint).mp heq.symm
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc] at hae
    have hyae : y =ᵐ[volume.restrict (Icc a b)] (fun _ => 0) := by
      filter_upwards [hae] with t ht
      exact inner_self_eq_zero.mp ht
    have hyzero := Measure.eqOn_Icc_of_ae_eq volume hab.ne hyae hycont continuousOn_const
    exact hy_ne hyzero
  have hp := poincare_interval_of_eq_zero_left hab.le hy hv hya
  have hgap := mul_lt_mul_of_pos_right hκ hY
  apply lt_of_mul_lt_mul_left (a := (b - a) ^ 2) ?_ (sq_nonneg _)
  nlinarith only [hp, hgap]

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Interval/Poincare.lean ======

-- ====== begin DifferentialGeometry/Analysis/ODE/IndexForm/Positivity.lean ======
section


open Set intervalIntegral MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

namespace DifferentialGeometry.Analysis.ODE

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem IsJacobiFieldOn.inner_velocity_position_at_right_pos
    {R : ℝ → F →L[ℝ] F} {y v : ℝ → F} {a b κ : ℝ}
    (hsol : IsJacobiFieldOn R a b y v)
    (hab : a ≤ b) (hya : y a = 0)
    (hy_ne : ¬ EqOn y (fun _ => 0) (Icc a b))
    (hκ : κ * (b - a) ^ 2 < (Real.pi / 2) ^ 2)
    (hupper : ∀ t ∈ Ioo a b, ⟪R t (y t), y t⟫ ≤ κ * ‖y t‖ ^ 2) :
    0 < ⟪v b, y b⟫ := by
  have hablt : a < b := by
    rcases hab.lt_or_eq with hab | rfl
    · exact hab
    · exact False.elim (hy_ne fun t ht => by
        simpa only [le_antisymm ht.2 ht.1] using hya)
  have hyint : IntervalIntegrable (fun t => (⟪y t, y t⟫ : ℝ)) volume a b :=
    (hsol.contOn_fst.inner hsol.contOn_fst).intervalIntegrable_of_Icc hab
  have hvint : IntervalIntegrable (fun t => (⟪v t, v t⟫ : ℝ)) volume a b :=
    (hsol.contOn_snd.inner hsol.contOn_snd).intervalIntegrable_of_Icc hab
  have hlower : ContinuousOn (fun t => (⟪v t, v t⟫ : ℝ) - κ * ⟪y t, y t⟫)
      (Icc a b) :=
    (hsol.contOn_snd.inner hsol.contOn_snd).sub
      ((hsol.contOn_fst.inner hsol.contOn_fst).const_mul κ)
  have hmono : (∫ t in a..b, (⟪v t, v t⟫ : ℝ) - κ * ⟪y t, y t⟫) ≤
      ⟪v b, y b⟫ - ⟪v a, y a⟫ := by
    apply intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hab
      (hsol.contOn_snd.inner hsol.contOn_fst)
      (fun t ht => (hsol.hasDerivAt_inner hsol.deriv_fst ht).hasDerivWithinAt)
      hlower.integrableOn_Icc
    intro t ht
    unfold indexIntegrand
    simp only [real_inner_self_eq_norm_sq]
    exact sub_le_sub_left (hupper t ht) _
  rw [hya, inner_zero_right, sub_zero,
    intervalIntegral.integral_sub hvint (hyint.const_mul κ),
    intervalIntegral.integral_const_mul] at hmono
  have hp := DifferentialGeometry.Analysis.poincare_interval_lt_of_eq_zero_left hablt hsol.deriv_fst
    hsol.contOn_snd hya hy_ne hκ
  linarith

end DifferentialGeometry.Analysis.ODE
end
end
-- ====== end DifferentialGeometry/Analysis/ODE/IndexForm/Positivity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Variation/Jacobi/EndpointPositivity.lean ======
section


open Set Manifold
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace DifferentialGeometry.Geometry.Riemannian.Variation

open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem coeff_jacobi_ode
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (F : ι → ∀ t : ℝ, TangentSpace I (γ t))
    (Y : ∀ t : ℝ, TangentSpace I (γ t)) (t : ℝ)
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 1 γ t)
    (hFdiff : ∀ i, DifferentiableAt ℝ (chartRepAt (I := I) γ (F i) t) t)
    (hYdiff : DifferentiableAt ℝ (chartRepAt (I := I) γ Y t) t)
    (hDYdiff : DifferentiableAt ℝ
      (chartRepAt (I := I) γ (fun s => covDerivAlong (I := I) g γ Y s) t) t)
    (hFpar : ∀ i, covDerivAlong (I := I) g γ (F i) t = 0)
    (hY : IsJacobiAt (I := I) g γ Y t)
    (hcard : Fintype.card ι = Module.finrank ℝ (TangentSpace I (γ t)))
    (hON : ∀ i j, g.inner (γ t) (F i t) (F j t) = if i = j then 1 else 0) :
    HasDerivAt (perpCoeff (I := I) g F Y)
      (perpCoeff (I := I) g F (fun s => covDerivAlong (I := I) g γ Y s) t) t ∧
    HasDerivAt (perpCoeff (I := I) g F (fun s => covDerivAlong (I := I) g γ Y s))
      (-(perpCurvOp (I := I) g γ F t) (perpCoeff (I := I) g F Y t)) t := by
  let L : (ι → ℝ) ≃L[ℝ] EuclideanSpace ℝ ι := (EuclideanSpace.equiv ι ℝ).symm
  constructor
  · have hpi := hasDerivAt_pi.mpr fun i =>
      parInner_deriv (I := I) le_rfl g γ (F i) Y t hγ
        (hFdiff i) hYdiff (hFpar i)
    exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hpi
  · have hpi : HasDerivAt
        (fun s => (fun i => g.inner (γ s) (F i s)
          (covDerivAlong (I := I) g γ Y s) : ι → ℝ))
        ((EuclideanSpace.equiv ι ℝ)
          (-(perpCurvOp (I := I) g γ F t) (perpCoeff (I := I) g F Y t))) t := by
      rw [hasDerivAt_pi]
      intro i
      let : Nonempty ι := ⟨i⟩
      have hi := parInner_d2 (I := I) le_rfl g γ (F i) Y t hγ
        (hFdiff i) hDYdiff (hFpar i) hY
      have hcoeff : g.inner (γ t) (F i t)
          ((DifferentialGeometry.Geometry.Curvature.riemannOp
            (DifferentialGeometry.Geometry.Connection.LeviCivita (I := I) g) (γ t))
            (Y t) (curveVelocity (I := I) γ t) (curveVelocity (I := I) γ t)) =
          perpCurvOp (I := I) g γ F t (perpCoeff (I := I) g F Y t) i := by
        rw [parInner_curv_expand (I := I) g γ t F Y hON hcard i, perpCurvOp_apply]
        simp only [perpCoeff_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [g.symm (γ t) (F i t)]
        exact mul_comm _ _
      rw [hcoeff] at hi
      simpa using! hi
    have h := L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hpi
    simpa only [L, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply] using! h

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [Fintype ι] [DecidableEq ι] in
theorem jacobi_pair_pos
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (J : ∀ t : ℝ, TangentSpace I (γ t)) {U : Set ℝ} {a b : ℝ} (hab : a ≤ b)
    (hU : IsOpen U) (hseg : Icc a b ⊆ U)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I (2 : ℕ∞) γ U)
    (hJdiff : ∀ t ∈ Icc a b,
      DifferentiableAt ℝ (chartRepAt (I := I) γ J t) t)
    (hDJdiff : ∀ t ∈ Icc a b, DifferentiableAt ℝ
      (chartRepAt (I := I) γ (fun s => covDerivAlong (I := I) g γ J s) t) t)
    (hJac : ∀ t ∈ Icc a b, IsJacobiAt (I := I) g γ J t)
    (hJa : J a = 0) (hJ_ne : ¬ ∀ t ∈ Icc a b, J t = 0)
    {κ : ℝ} (hκ : κ * (b - a) ^ 2 < (Real.pi / 2) ^ 2)
    (hcurv : ∀ t ∈ Ioo a b,
      g.inner (γ t)
        ((DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.LeviCivita (I := I) g) (γ t))
          (J t) (curveVelocity (I := I) γ t) (curveVelocity (I := I) γ t)) (J t) ≤
        κ * g.inner (γ t) (J t) (J t)) :
    0 < g.inner (γ b) (covDerivAlong (I := I) g γ J b) (J b) := by
  classical
  cases subsingleton_or_nontrivial E with
  | inl hsub =>
      exact False.elim (hJ_ne fun t _ => @Subsingleton.elim E hsub (J t) 0)
  | inr hntr =>
      let : Nontrivial E := hntr
      let : NeZero (Module.finrank ℝ E) := ⟨ne_of_gt (Module.finrank_pos (R := ℝ) (M := E))⟩
      have hrank (z : M) : Module.finrank ℝ (TangentSpace I z) = Module.finrank ℝ E :=
        (tangentSpaceModelContinuousLinearEquiv (I := I) z).toLinearEquiv.finrank_eq
      let : NeZero (Module.finrank ℝ (TangentSpace I (γ a))) :=
        ⟨by rw [hrank]; exact NeZero.ne _⟩
      obtain ⟨basis, hbasis⟩ := Tensor0SBundle.exists_orthonormal_basis (I := I) g (γ a)
      obtain ⟨F, _, hFdiff, hFpar, hON⟩ :=
        exists_parallel_frame_on_Icc (I := I)
          g γ hγ hU hab hseg basis hbasis
      let R := perpCurvOp (I := I) g γ F
      let y := perpCoeff (I := I) g F J
      let v := perpCoeff (I := I) g F (fun s => covDerivAlong (I := I) g γ J s)
      have hγat t (ht : t ∈ Icc a b) : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t :=
        (hγ t (hseg ht)).contMDiffAt (hU.mem_nhds (hseg ht))
      have hode t (ht : t ∈ Icc a b) :
          HasDerivAt y (v t) t ∧ HasDerivAt v (-(R t) (y t)) t :=
        coeff_jacobi_ode g γ F J t ((hγat t ht).of_le (by norm_num))
          (fun i => hFdiff i t ht) (hJdiff t ht) (hDJdiff t ht)
          (fun i => hFpar i t ht) (hJac t ht) (by simp only [Fintype.card_fin, hrank]) (hON t ht)
      have hsol : DifferentialGeometry.Analysis.ODE.IsJacobiFieldOn R a b y v :=
        ⟨fun t ht => (hode t ht).1.hasDerivWithinAt,
          fun t ht => (hode t ht).2.hasDerivWithinAt⟩
      have hexp t (ht : t ∈ Icc a b) : (∑ i, y t i • F i t) = J t := by
        simpa only [y, perpCoeff_apply] using
          (gON_expand (I := I) g (γ t) (fun i => F i t) (hON t ht)
            (by simp only [Fintype.card_fin, hrank]) (J t)).symm
      have hinner t (ht : t ∈ Icc a b) :
          g.inner (γ t) (J t) (J t) = (inner ℝ (y t) (y t)) := by
        rw [← hexp t ht]
        exact perpLift_inner (I := I) g F (y t) (y t) t (hON t ht)
      have hupper t (ht : t ∈ Ioo a b) :
          ⟪R t (y t), y t⟫ ≤ κ * ‖y t‖ ^ 2 := by
        have h := perpCurv_inner (I := I) g γ F (y t) (y t) t
        rw [hexp t (Ioo_subset_Icc_self ht)] at h
        change ⟪R t (y t), y t⟫ = _ at h
        rw [h]
        exact (hcurv t ht).trans_eq (by rw [hinner t (Ioo_subset_Icc_self ht), real_inner_self_eq_norm_sq])
      have hy_ne : ¬ EqOn y (fun _ => 0) (Icc a b) := by
        intro hyzero
        apply hJ_ne
        intro t ht
        rw [← hexp t ht, hyzero ht]
        simp
      have hp := DifferentialGeometry.Analysis.ODE.IsJacobiFieldOn.inner_velocity_position_at_right_pos
        hsol hab
        (perpCoeff_zero (I := I) g F J a hJa) hy_ne hκ hupper
      have hread : g.inner (γ b) (covDerivAlong (I := I) g γ J b) (J b) =
          inner ℝ (v b) (y b) := by
        rw [← hexp b (right_mem_Icc.mpr hab), map_sum, PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show v b i = g.inner (γ b) (F i b)
            (covDerivAlong (I := I) g γ J b) by simp only [v, perpCoeff_apply],
          g.symm (γ b) (F i b) (covDerivAlong (I := I) g γ J b)]
        rw [map_smul]
        simp [RCLike.inner_apply]
      exact hread.symm ▸ hp

end DifferentialGeometry.Geometry.Riemannian.Variation
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Variation/Jacobi/EndpointPositivity.lean ======
