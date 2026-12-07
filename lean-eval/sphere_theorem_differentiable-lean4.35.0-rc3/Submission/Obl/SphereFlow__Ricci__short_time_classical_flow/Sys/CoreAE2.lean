import Mathlib
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.CoreADefs
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.CoreAE1a
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.CoreAE1b

/-!
# Group E2 — convolution with the mollifier

Group E2 of the §4 toolkit (assembled in `Sys/CoreA.lean`); `d`-dimensional version of o071's
`An/CoreAE2.lean`.
The mollifier `moll` is used only through its black-box lemmas `moll_nonneg`, `moll_even`,
`moll_smooth`, `moll_support`, `moll_integral`.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys

variable {d : ℕ}
namespace CA

/-! ### Helpers (group tag `e2_`) -/

theorem e2_moll_continuous {ε : ℝ} (hε : 0 < ε) : Continuous (moll (d := d) ε) :=
  (moll_smooth hε).continuous

theorem e2_moll_eq_zero {ε : ℝ} (hε : 0 < ε) {x : Rn d} (hx : ε < ‖x‖) : moll ε x = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  intro h
  have h1 := moll_support hε h
  rw [Metric.mem_closedBall, dist_zero_right] at h1
  linarith

theorem e2_moll_sub_eq_zero {ε : ℝ} (hε : 0 < ε) {z y : Rn d} (h : ε < dist z y) :
    moll ε (z - y) = 0 :=
  e2_moll_eq_zero hε (by rwa [← dist_eq_norm])

theorem e2_hasCompactSupport_mul {ε : ℝ} (hε : 0 < ε) (z : Rn d) (h : Rn d → ℝ) :
    HasCompactSupport (fun y => moll ε (z - y) * h y) := by
  apply HasCompactSupport.intro (isCompact_closedBall z ε)
  intro y hy
  rw [Metric.mem_closedBall, not_le, dist_comm] at hy
  rw [e2_moll_sub_eq_zero hε hy, zero_mul]

theorem e2_continuous_mul {ε : ℝ} (hε : 0 < ε) (z : Rn d) {h : Rn d → ℝ} (hh : Continuous h) :
    Continuous (fun y => moll ε (z - y) * h y) :=
  ((e2_moll_continuous hε).comp (continuous_const.sub continuous_id)).mul hh

theorem e2_integrable_mul {ε : ℝ} (hε : 0 < ε) (z : Rn d) {h : Rn d → ℝ} (hh : Continuous h) :
    Integrable (fun y => moll ε (z - y) * h y) :=
  (e2_continuous_mul hε z hh).integrable_of_hasCompactSupport (e2_hasCompactSupport_mul hε z h)

theorem e2_integrable_moll {ε : ℝ} (hε : 0 < ε) (z : Rn d) :
    Integrable (fun y => moll ε (z - y)) := by
  have h1 := e2_integrable_mul hε z (h := fun _ => (1 : ℝ)) continuous_const
  simpa only [mul_one] using h1

theorem e2_integral_moll {ε : ℝ} (hε : 0 < ε) (z : Rn d) : ∫ y, moll ε (z - y) = 1 := by
  rw [integral_sub_left_eq_self (fun x => moll ε x) volume z]
  exact moll_integral hε

/-- If `|h y| ≤ B` on the closed ball of radius `ε` around `z`, then
`|∫ moll ε (z - y) * h y| ≤ B`. -/
theorem e2_abs_integral_le {ε : ℝ} (hε : 0 < ε) (z : Rn d) {h : Rn d → ℝ} (hh : Continuous h)
    {B : ℝ} (hB : ∀ y, dist z y ≤ ε → |h y| ≤ B) :
    |∫ y, moll ε (z - y) * h y| ≤ B := by
  calc |∫ y, moll ε (z - y) * h y| ≤ ∫ y, |moll ε (z - y) * h y| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ y, moll ε (z - y) * B := by
        apply MeasureTheory.integral_mono (e2_integrable_mul hε z hh).abs
          ((e2_integrable_moll hε z).mul_const B)
        intro y
        simp only
        rw [abs_mul, abs_of_nonneg (moll_nonneg ε _)]
        by_cases hy : dist z y ≤ ε
        · exact mul_le_mul_of_nonneg_left (hB y hy) (moll_nonneg ε _)
        · rw [e2_moll_sub_eq_zero hε (not_le.mp hy), zero_mul, zero_mul]
    _ = B := by rw [integral_mul_const, e2_integral_moll hε z, one_mul]

theorem e2_conv_eq_zero_of_far {ε : ℝ} (hε : 0 < ε) {g : Rn d → ℝ} {z : Rn d}
    (hz : ∀ y, dist z y ≤ ε → g y = 0) : conv ε g z = 0 := by
  unfold conv
  have h1 : (fun y => moll ε (z - y) * g y) = fun _ => 0 := by
    funext y
    by_cases hy : dist z y ≤ ε
    · rw [hz y hy, mul_zero]
    · rw [e2_moll_sub_eq_zero hε (not_le.mp hy), zero_mul]
  rw [h1, integral_zero]

/-! ### The statements of the spec -/

theorem conv_SC {ε : ℝ} (hε : 0 < ε) {g : Rn d → ℝ} (hg : Continuous g)
    (hc : HasCompactSupport g) : SC (conv ε g) := by
  refine ⟨conv_contDiff hε g hg hc, ?_⟩
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Rn d) (R + ε))
  intro z hz
  apply e2_conv_eq_zero_of_far hε
  intro y hy
  apply image_eq_zero_of_notMem_tsupport
  intro hyg
  have h1 := hR hyg
  rw [Metric.mem_closedBall, dist_zero_right] at h1
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
  rw [dist_eq_norm] at hy
  have h2 := norm_sub_norm_le z y
  linarith

theorem conv_add {ε : ℝ} (hε : 0 < ε) {f g : Rn d → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) (hg : Continuous g) (hgc : HasCompactSupport g) :
    conv ε (fun y => f y + g y) = fun z => conv ε f z + conv ε g z := by
  funext z
  unfold conv
  simp_rw [mul_add]
  exact MeasureTheory.integral_add (e2_integrable_mul hε z hf) (e2_integrable_mul hε z hg)

theorem conv_sub {ε : ℝ} (hε : 0 < ε) {f g : Rn d → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) (hg : Continuous g) (hgc : HasCompactSupport g) :
    conv ε (fun y => f y - g y) = fun z => conv ε f z - conv ε g z := by
  funext z
  unfold conv
  simp_rw [mul_sub]
  exact MeasureTheory.integral_sub (e2_integrable_mul hε z hf) (e2_integrable_mul hε z hg)

theorem conv_const_mul (ε c : ℝ) (g : Rn d → ℝ) :
    conv ε (fun y => c * g y) = fun z => c * conv ε g z := by
  funext z
  unfold conv
  rw [← integral_const_mul]
  congr 1
  funext y
  ring

theorem conv_sum {ι : Type*} (s : Finset ι) {ε : ℝ} (hε : 0 < ε) {f : ι → Rn d → ℝ}
    (hf : ∀ l ∈ s, Continuous (f l)) (hfc : ∀ l ∈ s, HasCompactSupport (f l)) :
    conv ε (fun y => ∑ l ∈ s, f l y) = fun z => ∑ l ∈ s, conv ε (f l) z := by
  funext z
  unfold conv
  simp_rw [Finset.mul_sum]
  exact integral_finsetSum s (fun l hl => e2_integrable_mul hε z (hf l hl))

theorem conv_congr (ε : ℝ) {f g : Rn d → ℝ} (h : ∀ y, f y = g y) : conv ε f = conv ε g := by
  have h1 : f = g := funext h
  rw [h1]

theorem dk_conv {ε : ℝ} (hε : 0 < ε) {g : Rn d → ℝ} (hg : SC g) (k : Fin d) :
    dk k (conv ε g) = conv ε (dk k g) := by
  funext z
  exact fderiv_conv hε g (hg.1.of_le (by simp)) hg.2 z (eb k)

theorem pd_conv {ε : ℝ} (hε : 0 < ε) {g : Rn d → ℝ} (hg : SC g) {n : ℕ} (β : Fin n → Fin d) :
    pd β (conv ε g) = conv ε (pd β g) := by
  have hconv : SC (conv ε g) := conv_SC hε hg.continuous hg.hasCompactSupport
  revert β
  induction n with
  | zero =>
    intro β
    funext z
    rw [pd_zero]
    exact congrFun (conv_congr ε (fun y => (pd_zero β g y).symm)) z
  | succ n ih =>
    intro β
    refine Fin.consCases (fun k β' => ?_) β
    funext z
    rw [pd_cons_on k β' isOpen_univ hconv.1.contDiffOn (mem_univ z), ih β',
      dk_conv hε (SC.pd β' hg)]
    exact congrFun (conv_congr ε (fun y =>
      (pd_cons_on k β' isOpen_univ hg.1.contDiffOn (mem_univ y)).symm)) z

theorem Nm_conv_le {ε : ℝ} (hε : 0 < ε) {g : Rn d → ℝ} (hg : SC g) (m : ℕ) :
    Nm m (conv ε g) ≤ Nm m g := by
  unfold Nm
  apply Finset.sum_le_sum
  intro r _
  have e1 : ∀ z, hs2 r (conv ε g) z = ∑ wd : Fin r → Fin d, (conv ε (pd wd g) z) ^ 2 := by
    intro z
    show ∑ wd : Fin r → Fin d, (pd wd (conv ε g) z) ^ 2 = _
    exact Finset.sum_congr rfl (fun wd _ => by rw [pd_conv hε hg wd])
  have e2 : ∀ z, hs2 r g z = ∑ wd : Fin r → Fin d, (pd wd g z) ^ 2 := fun z => rfl
  simp_rw [e1, e2]
  rw [integral_finsetSum _ (fun wd _ =>
      (conv_SC hε (SC.pd wd hg).continuous (SC.pd wd hg).hasCompactSupport).sq_integrable),
    integral_finsetSum _ (fun wd _ => (SC.pd wd hg).sq_integrable)]
  apply Finset.sum_le_sum
  intro wd _
  exact conv_sq_integral_le hε _ (SC.pd wd hg).continuous (SC.pd wd hg).hasCompactSupport

theorem abs_conv_le {ε : ℝ} (hε : 0 < ε) {g : Rn d → ℝ} (hg : Continuous g)
    (hc : HasCompactSupport g) {B : ℝ} (hB : ∀ y, |g y| ≤ B) (z : Rn d) : |conv ε g z| ≤ B :=
  e2_abs_integral_le hε z hg (fun y _ => hB y)

/-- Uniform convergence of mollifications. -/
theorem conv_tendsto_uniform {g : Rn d → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) :
    ∀ η > 0, ∃ δ > 0, ∀ ε, 0 < ε → ε < δ → ∀ z, |conv ε g z - g z| ≤ η := by
  intro η hη
  have hu : UniformContinuous g := hc.uniformContinuous_of_continuous hg
  obtain ⟨δ, hδ, hδg⟩ := Metric.uniformContinuous_iff.mp hu η hη
  refine ⟨δ, hδ, fun ε hε hεδ z => ?_⟩
  have key : conv ε g z - g z = ∫ y, moll ε (z - y) * (g y - g z) := by
    unfold conv
    simp_rw [mul_sub]
    rw [integral_sub (e2_integrable_mul hε z hg) ((e2_integrable_moll hε z).mul_const (g z)),
      integral_mul_const, e2_integral_moll hε z, one_mul]
  rw [key]
  apply e2_abs_integral_le hε z (hg.sub continuous_const)
  intro y hy
  have h1 : dist y z < δ := by rw [dist_comm]; linarith
  have h2 := hδg h1
  rw [Real.dist_eq] at h2
  exact h2.le

/-- Symmetry of the convolution (the mollifier is even). -/
theorem integral_conv_mul {ε : ℝ} (hε : 0 < ε) {u v : Rn d → ℝ} (hu : Continuous u)
    (huc : HasCompactSupport u) (hv : Continuous v) (hvc : HasCompactSupport v) :
    ∫ z, conv ε u z * v z = ∫ z, u z * conv ε v z := by
  have hint : Integrable (Function.uncurry fun z y => moll ε (z - y) * u y * v z)
      ((volume : Measure (Rn d)).prod volume) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (((e2_moll_continuous hε).comp (continuous_fst.sub continuous_snd)).mul
        (hu.comp continuous_snd)).mul (hv.comp continuous_fst)
    · apply HasCompactSupport.intro (hvc.isCompact.prod huc.isCompact)
      rintro ⟨a, b⟩ hp
      simp only [Function.uncurry_apply_pair]
      simp only [Set.mem_prod, not_and_or] at hp
      rcases hp with hp | hp
      · rw [image_eq_zero_of_notMem_tsupport hp, mul_zero]
      · rw [image_eq_zero_of_notMem_tsupport hp, mul_zero, zero_mul]
  have hswap : ∫ z, ∫ y, moll ε (z - y) * u y * v z = ∫ y, ∫ z, moll ε (z - y) * u y * v z :=
    integral_integral_swap hint
  have hL : ∫ z, conv ε u z * v z = ∫ z, ∫ y, moll ε (z - y) * u y * v z := by
    unfold conv
    congr 1
    funext z
    rw [integral_mul_const]
  have hR : ∫ z, u z * conv ε v z = ∫ y, ∫ z, moll ε (z - y) * u y * v z := by
    unfold conv
    congr 1
    funext y
    rw [← integral_const_mul]
    congr 1
    funext z
    rw [← moll_even, neg_sub]
    ring
  rw [hL, hR, hswap]

/-- The support of a mollification lies in the `ε`-thickening of the support. -/
theorem conv_eq_zero_of_far {ε : ℝ} (hε : 0 < ε) {g : Rn d → ℝ} {z : Rn d}
    (hz : ∀ y, dist z y ≤ ε → g y = 0) : conv ε g z = 0 :=
  e2_conv_eq_zero_of_far hε hz

end CA
end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys
