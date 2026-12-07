import Submission.CaratheodoryNormalizedRadii
import Submission.CaratheodoryDiskArcDeriv

noncomputable section

open Set Metric Function Filter MeasureTheory
open scoped ENNReal NNReal Topology Real

namespace Submission

namespace JordanInsideRiemannData

theorem lintegral_deriv_sq_comp_diskCircleArc_le_normalizedAngularCircleEnergy
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    {left right : ℝ} (left_mem : -diskCircleHalfAngle radius < left)
    (right_mem : right < diskCircleHalfAngle radius) :
    (∫⁻ angle in Set.Icc left right,
      ‖deriv (data.complexInverseMap ∘ diskCircleArc center radius) angle‖ₑ ^ (2 : ℝ)) ≤
      ENNReal.ofReal (radius ^ 2) *
        normalizedAngularCircleEnergy
          (diskDerivEnergyDensity data.complexInverseMap) center radius := by
  have half_lt_pi : diskCircleHalfAngle radius < Real.pi := by
    rw [diskCircleHalfAngle, Real.arccos_lt_pi]
    linarith
  have interval_subset : Set.Icc left right ⊆ Set.Ioo (-Real.pi) Real.pi := by
    intro angle angle_mem
    exact ⟨lt_of_lt_of_le (neg_lt_neg half_lt_pi) (left_mem.le.trans angle_mem.1),
      angle_mem.2.trans_lt (right_mem.trans half_lt_pi)⟩
  calc
    (∫⁻ angle in Set.Icc left right,
      ‖deriv (data.complexInverseMap ∘ diskCircleArc center radius) angle‖ₑ ^ (2 : ℝ)) =
        ∫⁻ angle in Set.Icc left right,
          ENNReal.ofReal (radius ^ 2) *
            diskDerivEnergyDensity data.complexInverseMap
              (diskCircleArc center radius angle) := by
          apply setLIntegral_congr_fun measurableSet_Icc
          intro angle angle_mem
          have angle_mem_open : angle ∈
              Set.Ioo (-diskCircleHalfAngle radius) (diskCircleHalfAngle radius) :=
            ⟨left_mem.trans_le angle_mem.1, angle_mem.2.trans_lt right_mem⟩
          have arc_mem : diskCircleArc center radius angle ∈ Metric.ball (0 : ℂ) 1 :=
            diskCircleArc_mem_ball_of_mem_Ioo center_norm radius_pos radius_lt_two angle_mem_open
          dsimp only
          rw [diskDerivEnergyDensity, Set.indicator_of_mem arc_mem]
          rw [ENNReal.rpow_two, ← ofReal_norm]
          rw [← ENNReal.ofReal_pow (norm_nonneg _) 2]
          rw [← ENNReal.ofReal_mul (sq_nonneg radius)]
          congr 1
          exact data.norm_sq_deriv_complexInverseMap_comp_diskCircleArc center_norm radius_pos
            radius_lt_two angle_mem_open
    _ = ENNReal.ofReal (radius ^ 2) *
        (∫⁻ angle in Set.Icc left right,
          diskDerivEnergyDensity data.complexInverseMap
            (diskCircleArc center radius angle)) := by
          rw [lintegral_const_mul'']
          exact ((diskDerivEnergyDensity_measurable data.complexInverseMap).comp
            (continuous_diskCircleArc center radius).measurable).aemeasurable.restrict
    _ ≤ ENNReal.ofReal (radius ^ 2) *
        normalizedAngularCircleEnergy
          (diskDerivEnergyDensity data.complexInverseMap) center radius := by
          exact mul_le_mul_right (lintegral_mono_set interval_subset) _

theorem enorm_sub_comp_diskCircleArc_le_normalizedAngularCircleEnergy
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    {left right : ℝ} (left_mem : -diskCircleHalfAngle radius < left)
    (right_mem : right < diskCircleHalfAngle radius) (left_le_right : left ≤ right) :
    ‖(data.complexInverseMap ∘ diskCircleArc center radius) right -
        (data.complexInverseMap ∘ diskCircleArc center radius) left‖ₑ ≤
      (ENNReal.ofReal (radius ^ 2) *
        normalizedAngularCircleEnergy
          (diskDerivEnergyDensity data.complexInverseMap) center radius) ^ (1 / 2 : ℝ) *
        ENNReal.ofReal (right - left) ^ (1 / 2 : ℝ) := by
  apply (enorm_sub_le_rpow_mul_rpow_lintegral_deriv_sq_of_contDiffOn_Icc _
    (data.complexInverseMap_comp_diskCircleArc_contDiffOn_Icc center_norm radius_pos
      radius_lt_two left_mem right_mem) left_le_right).trans
  exact mul_le_mul_left (ENNReal.rpow_le_rpow
    (data.lintegral_deriv_sq_comp_diskCircleArc_le_normalizedAngularCircleEnergy
      center_norm radius_pos radius_lt_two left_mem right_mem) (show 0 ≤ (1 / 2 : ℝ) by norm_num)) _

theorem norm_sub_comp_diskCircleArc_le_normalizedAngularCircleEnergy
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    {left right : ℝ} (left_mem : -diskCircleHalfAngle radius < left)
    (right_mem : right < diskCircleHalfAngle radius) (left_le_right : left ≤ right)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞) :
    ‖(data.complexInverseMap ∘ diskCircleArc center radius) right -
        (data.complexInverseMap ∘ diskCircleArc center radius) left‖ ≤
      Real.sqrt (radius ^ 2 *
        (normalizedAngularCircleEnergy
          (diskDerivEnergyDensity data.complexInverseMap) center radius).toReal) *
        Real.sqrt (right - left) := by
  have enorm_bound := data.enorm_sub_comp_diskCircleArc_le_normalizedAngularCircleEnergy
    center_norm radius_pos radius_lt_two left_mem right_mem left_le_right
  have energy_ne_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius ≠ ∞ :=
    ne_of_lt energy_lt_top
  have rhs_ne_top :
      (ENNReal.ofReal (radius ^ 2) *
        normalizedAngularCircleEnergy
          (diskDerivEnergyDensity data.complexInverseMap) center radius) ^ (1 / 2 : ℝ) *
        ENNReal.ofReal (right - left) ^ (1 / 2 : ℝ) ≠ ∞ :=
    ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top energy_ne_top))
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
  have real_bound :=
    (ENNReal.toReal_le_toReal enorm_ne_top rhs_ne_top).mpr enorm_bound
  simpa only [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _),
    ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (sq_nonneg radius),
    ENNReal.toReal_ofReal (sub_nonneg.mpr left_le_right), Real.sqrt_eq_rpow] using real_bound

theorem norm_sub_comp_diskCircleArc_tendsto_zero_of_scaled_energy
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radii : ℕ → ℝ} (radii_mem : ∀ n, radii n ∈ shrinkingAnnulus n)
    (radii_tendsto : Tendsto radii atTop (𝓝 0))
    (energy_lt_top : ∀ᶠ n in atTop,
      normalizedAngularCircleEnergy
        (diskDerivEnergyDensity data.complexInverseMap) center (radii n) < ∞)
    (scaled_energy_tendsto : Tendsto
      (fun n ↦ (radii n) ^ 2 *
        (normalizedAngularCircleEnergy
          (diskDerivEnergyDensity data.complexInverseMap) center (radii n)).toReal)
      atTop (𝓝 0))
    {left right : ℝ} (left_mem : -(Real.pi / 2) < left)
    (right_mem : right < Real.pi / 2) (left_le_right : left ≤ right) :
    Tendsto
      (fun n ↦ ‖(data.complexInverseMap ∘ diskCircleArc center (radii n)) right -
        (data.complexInverseMap ∘ diskCircleArc center (radii n)) left‖)
      atTop (𝓝 0) := by
  have half_tendsto : Tendsto (fun n ↦ diskCircleHalfAngle (radii n))
      atTop (𝓝 (Real.pi / 2)) := by
    have arccos_tendsto := Real.continuous_arccos.continuousAt.tendsto.comp
      (radii_tendsto.div_const 2)
    simpa [diskCircleHalfAngle, Real.arccos_zero, Function.comp_def] using arccos_tendsto
  have eventually_left : ∀ᶠ n in atTop, -diskCircleHalfAngle (radii n) < left := by
    have := (tendsto_order.mp half_tendsto).1 (-left) (by linarith)
    filter_upwards [this] with n hn
    linarith
  have eventually_right : ∀ᶠ n in atTop, right < diskCircleHalfAngle (radii n) :=
    (tendsto_order.mp half_tendsto).1 right right_mem
  have eventually_radius_lt_two : ∀ᶠ n in atTop, radii n < 2 :=
    radii_tendsto.eventually_lt_const (by norm_num)
  have sqrt_energy_tendsto : Tendsto
      (fun n ↦ Real.sqrt ((radii n) ^ 2 *
        (normalizedAngularCircleEnergy
          (diskDerivEnergyDensity data.complexInverseMap) center (radii n)).toReal))
      atTop (𝓝 0) := by
    simpa using scaled_energy_tendsto.sqrt
  have bound_tendsto : Tendsto
      (fun n ↦ Real.sqrt ((radii n) ^ 2 *
        (normalizedAngularCircleEnergy
          (diskDerivEnergyDensity data.complexInverseMap) center (radii n)).toReal) *
        Real.sqrt (right - left)) atTop (𝓝 0) := by
    simpa using sqrt_energy_tendsto.mul_const (Real.sqrt (right - left))
  apply squeeze_zero' (Eventually.of_forall fun n ↦ norm_nonneg _)
    _ bound_tendsto
  filter_upwards [energy_lt_top, eventually_left, eventually_right,
    eventually_radius_lt_two] with n hn_energy hn_left hn_right hn_radius_lt
  exact data.norm_sub_comp_diskCircleArc_le_normalizedAngularCircleEnergy center_norm
    (shrinkingAnnulus_subset_Ioi n (radii_mem n)) hn_radius_lt hn_left hn_right
    left_le_right hn_energy

theorem exists_normalized_shrinking_radii_norm_sub_tendsto_zero
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {left right : ℝ} (left_mem : -(Real.pi / 2) < left)
    (right_mem : right < Real.pi / 2) (left_le_right : left ≤ right) :
    ∃ radii : ℕ → ℝ,
      (∀ n, radii n ∈ shrinkingAnnulus n) ∧
      Tendsto radii atTop (𝓝 0) ∧
      (∀ᶠ n in atTop,
        normalizedAngularCircleEnergy
          (diskDerivEnergyDensity data.complexInverseMap) center (radii n) < ∞) ∧
      Tendsto
        (fun n ↦ (radii n) ^ 2 *
          (normalizedAngularCircleEnergy
            (diskDerivEnergyDensity data.complexInverseMap) center (radii n)).toReal)
        atTop (𝓝 0) ∧
      Tendsto
        (fun n ↦ ‖(data.complexInverseMap ∘ diskCircleArc center (radii n)) right -
          (data.complexInverseMap ∘ diskCircleArc center (radii n)) left‖)
        atTop (𝓝 0) := by
  obtain ⟨radii, radii_mem, radii_tendsto, energy_lt_top, scaled_energy_tendsto⟩ :=
    data.exists_normalized_shrinking_radii_real_angular_energy_tendsto_zero center_norm
  refine ⟨radii, radii_mem, radii_tendsto, energy_lt_top, scaled_energy_tendsto, ?_⟩
  exact data.norm_sub_comp_diskCircleArc_tendsto_zero_of_scaled_energy center_norm
    radii_mem radii_tendsto energy_lt_top scaled_energy_tendsto left_mem right_mem left_le_right

end JordanInsideRiemannData

end Submission
