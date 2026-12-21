-- Adapted from: here:o289 (LOT obligation o289 `k4_profile_adapted_potential_completion`,
-- session x1051, origin/x1051 f2ca3f94b, file
-- Submission/Obl/k4_profile_adapted_potential_completion/CoherentNativeCellKernel.lean;
-- written by x1051, extracted from its CoherentNativeKakeya). Exported to lib by x1047 at
-- x1051's request; only the namespace and the import of BroadKakeya changed.
import Submission.Lib.K4ChartLifting.NormDensity
import Submission.Lib.K4NativeBaseKakeya.BroadKakeya

/-! Generic affine native-line geometry for the original-prior MK engine.
Extracted from this session's CoherentNativeKakeya (c95e49fcb and earlier),
without its obligation-specific atlas, normal, or group-pruning closure.
The only other own modules are x1047's BreadthTriples and BroadKakeya. -/

noncomputable section

namespace Submission.Lib.K4NativeBaseKakeya.CoherentNativeCellKernel

open Set MeasureTheory
open Submission.Lib.K4ChartLifting (Frame Trajectory Incidence)
open Submission.Lib.K4ContinuousKakeya
open BreadthTriples
open scoped ENNReal NNReal

abbrev point := Submission.Lib.K4ChartLifting.graphPoint

abbrev Base := EuclideanSpace ℝ (Fin 3)

def nativePoint (F : Frame) (l : Trajectory) (τ : ℝ) : Base :=
  WithLp.toLp 2 (fun i => point (F.normTraj l) τ i.castSucc)

def nativePosition (F : Frame) (z : Incidence) : Base :=
  nativePoint F z.1 ((z.2 - F.t₀) / F.q)

def nativeVelocity (F : Frame) (l : Trajectory) : ℝ × ℝ :=
  (((F.normTraj l).2 3), ((F.normTraj l).2 4))

def nativeOrigin (F : Frame) (A : Set Trajectory) (l : Trajectory) : Base :=
  A.indicator (fun l => nativePoint F l 0) l

theorem continuous_nativePoint (F : Frame) :
    Continuous (fun z : Trajectory × ℝ => nativePoint F z.1 z.2) := by
  unfold nativePoint
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i <;>
    dsimp [point, Submission.Lib.K4ChartLifting.graphPoint, Frame.normTraj, Frame.normCoeff]
    <;> fun_prop

theorem measurable_nativePosition (F : Frame) : Measurable (nativePosition F) := by
  exact (continuous_nativePoint F).measurable.comp
    (measurable_fst.prodMk ((measurable_snd.sub_const F.t₀).div_const F.q))

theorem measurable_nativeVelocity (F : Frame) : Measurable (nativeVelocity F) := by
  unfold nativeVelocity
  dsimp [Frame.normTraj, Frame.normCoeff]
  fun_prop

theorem measurable_nativeOrigin (F : Frame) (A : Set Trajectory) (hA : MeasurableSet A) :
    Measurable (nativeOrigin F A) := by
  apply Measurable.indicator _ hA
  exact (continuous_nativePoint F).measurable.comp (measurable_id.prodMk measurable_const)

/-- Restricting the event source to original A-lines is dominated by
the product with the ORIGINAL restricted trajectory law. -/
theorem source_prior_domination (ν : Measure Trajectory) [IsFiniteMeasure ν]
    (source : Set Incidence) (A : Set Trajectory)
    (hsource : ∀ z ∈ source, z.1 ∈ A) :
    ((ν.prod volume).restrict source) ≤ (ν.restrict A).prod volume := by
  rw [Measure.restrict_prod_eq_prod_univ]
  exact Measure.restrict_mono_set _ (fun z hz => ⟨hsource z hz, mem_univ _⟩)

theorem source_finite_of_time_bound (ν : Measure Trajectory) [IsFiniteMeasure ν]
    (source : Set Incidence) (t0 t1 : ℝ)
    (hsource : ∀ z ∈ source, z.2 ∈ Icc t0 t1) :
    IsFiniteMeasure ((ν.prod volume).restrict source) := by
  constructor
  rw [Measure.restrict_apply_univ]
  apply (measure_mono (show source ⊆ univ ×ˢ Icc t0 t1 from
    fun z hz => ⟨mem_univ _, hsource z hz⟩)).trans_lt
  rw [Measure.prod_prod]
  exact ENNReal.mul_lt_top (measure_lt_top ν univ) measure_Icc_lt_top

theorem native_position_time (F : Frame) (z : Incidence) :
    nativePosition F z 0 = (z.2 - F.t₀) / F.q := by
  simp [nativePosition, nativePoint, point, Submission.Lib.K4ChartLifting.graphPoint]

theorem native_point_line (F : Frame) (l : Trajectory) (τ : ℝ) :
    nativePoint F l τ = nativePoint F l 0 +
      (τ * Real.sqrt (1 + (nativeVelocity F l).1 ^ 2 + (nativeVelocity F l).2 ^ 2)) •
        dirOf (nativeVelocity F l) := by
  have hs : Real.sqrt (1 + (nativeVelocity F l).1 ^ 2 + (nativeVelocity F l).2 ^ 2) ≠ 0 := by
    exact ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  dsimp only [nativeVelocity] at hs
  apply PiLp.ext
  intro i
  fin_cases i <;>
    simp [nativePoint, nativeVelocity, point, Submission.Lib.K4ChartLifting.graphPoint,
      dirOf, mul_assoc, hs]

/-- An actual native endpoint position bound supplies the globally
masked origin bound required by the continuous MK theorem. -/
theorem native_origin_bound_of_planar (F : Frame) (A : Set Trajectory) {κ : ℝ}
    (hκ : 0 ≤ κ) (hbound : ∀ l ∈ A,
      ‖Submission.Lib.K4ChartLifting.planarPoint (F.normTraj l) 0‖ ≤ κ) (l : Trajectory) :
    ‖nativeOrigin F A l‖ ≤ κ := by
  classical
  by_cases hl : l ∈ A
  · rw [nativeOrigin, Set.indicator_of_mem hl]
    have hn : ‖nativePoint F l 0‖ ^ 2 =
        ‖Submission.Lib.K4ChartLifting.planarPoint (F.normTraj l) 0‖ ^ 2 := by
      simp [EuclideanSpace.real_norm_sq_eq, nativePoint, point,
        Submission.Lib.K4ChartLifting.graphPoint, Submission.Lib.K4ChartLifting.planarPoint,
        Fin.sum_univ_three, Fin.sum_univ_two]
    nlinarith [norm_nonneg (nativePoint F l 0),
      norm_nonneg (Submission.Lib.K4ChartLifting.planarPoint (F.normTraj l) 0), hbound l hl]
  · simpa [nativeOrigin, hl] using hκ

/-- The two actual unit-block endpoints bound native velocity by 2*kappa.
No original hidden-velocity or format bound is used. -/
theorem native_velocity_sq_bound_of_endpoints (F : Frame) (A : Set Trajectory) {κ : ℝ}
    (hκ : 0 ≤ κ) (h0 : ∀ l ∈ A,
      ‖Submission.Lib.K4ChartLifting.planarPoint (F.normTraj l) 0‖ ≤ κ)
    (h1 : ∀ l ∈ A,
      ‖Submission.Lib.K4ChartLifting.planarPoint (F.normTraj l) 1‖ ≤ κ)
    (l : Trajectory) (hl : l ∈ A) :
    (nativeVelocity F l).1 ^ 2 + (nativeVelocity F l).2 ^ 2 ≤ (2 * κ) ^ 2 := by
  have hv : ‖Submission.Lib.K4ChartLifting.velocity (F.normTraj l)‖ ≤ 2 * κ := by
    rw [Submission.Lib.K4ChartLifting.velocity_eq_sub]
    exact (norm_sub_le _ _).trans (by linarith [h0 l hl, h1 l hl])
  have hn : ‖Submission.Lib.K4ChartLifting.velocity (F.normTraj l)‖ ^ 2 =
      (nativeVelocity F l).1 ^ 2 + (nativeVelocity F l).2 ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq, Submission.Lib.K4ChartLifting.velocity,
      nativeVelocity, Fin.sum_univ_two]
  nlinarith [norm_nonneg (Submission.Lib.K4ChartLifting.velocity (F.normTraj l))]

/-- An actual line reaching a cell puts the whole cell into its native
tube whenever the cell's diameter is smaller than the tube radius. -/
theorem cell_in_native_tube (F : Frame) (A : Set Trajectory) {l : Trajectory} (hl : l ∈ A)
    (t : ℝ) (cell : Set Base) {r : ℝ}
    (hcell : ∀ x ∈ cell, ∀ y ∈ cell, dist x y < r)
    (hland : nativePosition F (l, t) ∈ cell) :
    ∀ x ∈ cell, x ∈ tube r (nativeOrigin F A l) (dirOf (nativeVelocity F l)) := by
  intro x hx
  apply Metric.mem_thickening_iff.mpr
  refine ⟨nativePosition F (l, t), ?_, hcell x hx _ hland⟩
  refine ⟨((t - F.t₀) / F.q) *
    Real.sqrt (1 + (nativeVelocity F l).1 ^ 2 + (nativeVelocity F l).2 ^ 2), ?_⟩
  rw [nativeOrigin, Set.indicator_of_mem hl]
  exact (native_point_line F l _).symm

/-- A cell of native time radius r has physical time length at most
2*r*q. This is uniform over trajectories and independent of their prior. -/
theorem native_cell_time_cap (F : Frame) (hq : 0 < F.q) (cell : Set Base)
    (c r : ℝ) (hr : 0 ≤ r) (hcell : ∀ x ∈ cell, |x 0 - c| ≤ r)
    (l : Trajectory) :
    volume {t : ℝ | nativePosition F (l, t) ∈ cell} ≤ ENNReal.ofReal (2 * r * F.q) := by
  calc
    _ ≤ volume (Icc (F.t₀ + F.q * (c - r)) (F.t₀ + F.q * (c + r))) := by
      apply measure_mono
      intro t ht
      have hh := hcell _ ht
      rw [native_position_time, abs_le] at hh
      have hlo := (le_div_iff₀ hq).mp (show c - r ≤ (t - F.t₀) / F.q by linarith)
      have hhi := (div_le_iff₀ hq).mp (show (t - F.t₀) / F.q ≤ c + r by linarith)
      constructor <;> nlinarith
    _ = _ := by rw [Real.volume_Icc]; congr 1; ring

theorem cell_time_center (cell : Set Base) {r : ℝ}
    (hcell : ∀ x ∈ cell, ∀ y ∈ cell, dist x y < r) :
    ∃ c : ℝ, ∀ x ∈ cell, |x 0 - c| ≤ r := by
  classical
  by_cases hn : cell.Nonempty
  · obtain ⟨y, hy⟩ := hn
    refine ⟨y 0, fun x hx => ?_⟩
    exact (show |(x - y) 0| ≤ ‖x - y‖ from abs_apply_le_norm _ _).trans
      (by simpa only [dist_eq_norm] using (hcell x hx y hy).le)
  · exact ⟨0, fun x hx => (hn ⟨x, hx⟩).elim⟩

/-- The accepted incidence theorem's time marginal premise, with the
literal physical clock factor and the unchanged original group prior. -/
theorem original_cell_prior_cap (F : Frame) (hq : 0 < F.q)
    (θ : Measure Trajectory) [SFinite θ] (inc : Measure Incidence)
    (hinc : inc ≤ θ.prod volume) (A : Set Trajectory) (hA : MeasurableSet A)
    (cell : Set Base) (hcellm : MeasurableSet cell) (c r : ℝ) (hr : 0 ≤ r)
    (hcell : ∀ x ∈ cell, |x 0 - c| ≤ r) :
    (inc.restrict {z | z.1 ∈ A ∧ nativePosition F z ∈ cell}).map Prod.fst ≤
      ENNReal.ofReal (2 * r * F.q) • θ.restrict A := by
  have hS : MeasurableSet {z : Incidence | z.1 ∈ A ∧ nativePosition F z ∈ cell} :=
    (hA.preimage measurable_fst).inter (hcellm.preimage (measurable_nativePosition F))
  have hh := map_fst_restrict_le θ inc 1 (Real.toNNReal (2 * r * F.q))
    (by simpa only [one_smul] using hinc) _ hS A hA (fun z hz => hz.1) (fun l _ => by
      rw [ENNReal.ofNNReal_toNNReal]
      apply le_trans _ (native_cell_time_cap F hq cell c r hr hcell l)
      apply measure_mono
      intro t ht
      exact ht.2)
  rw [one_mul] at hh
  rw [← Measure.coe_nnreal_smul, ENNReal.ofNNReal_toNNReal] at hh
  exact hh

/-- Power mean turns the broad-cell energy into a mass estimate, keeping
the line prior, clock, cell size and breadth fraction explicit. -/
theorem cell_mass_power_estimate {ι : Type*} (s₀ : Finset ι)
    (mass cb cellVolume : ι → ENNReal) (β χ c v₀ : ENNReal)
    (hvol : ∀ j ∈ s₀, v₀ ≤ cellVolume j)
    (hcb : ∀ j ∈ s₀, χ * mass j ≤ cb j) :
    (v₀ * (β * χ ^ 2 / c ^ 3) ^ ((1 : ℝ) / 2)) *
        (∑ j ∈ s₀, mass j) ^ ((3 : ℝ) / 2) ≤
      (s₀.card : ENNReal) ^ ((1 : ℝ) / 2) *
        ∑ j ∈ s₀, cellVolume j *
          (β * (cb j ^ 2 * mass j) / c ^ 3) ^ ((1 : ℝ) / 2) := by
  have hfactor (x : ENNReal) :
      (β * χ ^ 2 / c ^ 3) ^ ((1 : ℝ) / 2) * x ^ ((3 : ℝ) / 2) =
        (β * ((χ * x) ^ 2 * x) / c ^ 3) ^ ((1 : ℝ) / 2) := by
    have he : β * ((χ * x) ^ 2 * x) / c ^ 3 = (β * χ ^ 2 / c ^ 3) * x ^ 3 := by
      simp only [div_eq_mul_inv, mul_pow]
      ring
    rw [he, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ← ENNReal.rpow_natCast_mul x 3 (1 / 2)]
    norm_num
  have hpoint (j : ι) (hj : j ∈ s₀) :
      (v₀ * (β * χ ^ 2 / c ^ 3) ^ ((1 : ℝ) / 2)) * mass j ^ ((3 : ℝ) / 2) ≤
        cellVolume j * (β * (cb j ^ 2 * mass j) / c ^ 3) ^ ((1 : ℝ) / 2) := by
    rw [mul_assoc, hfactor]
    apply mul_le_mul' (hvol j hj)
    apply ENNReal.rpow_le_rpow _ (by norm_num)
    gcongr
    exact hcb j hj
  have hmean : (∑ j ∈ s₀, mass j) ^ ((3 : ℝ) / 2) ≤
      (s₀.card : ENNReal) ^ ((1 : ℝ) / 2) * ∑ j ∈ s₀, mass j ^ ((3 : ℝ) / 2) := by
    convert ENNReal.rpow_sum_le_const_mul_sum_rpow s₀ mass (p := (3 : ℝ) / 2) (by norm_num) using 1
    norm_num
  calc
    _ ≤ (v₀ * (β * χ ^ 2 / c ^ 3) ^ ((1 : ℝ) / 2)) *
        ((s₀.card : ENNReal) ^ ((1 : ℝ) / 2) * ∑ j ∈ s₀, mass j ^ ((3 : ℝ) / 2)) :=
      mul_le_mul' le_rfl hmean
    _ = (s₀.card : ENNReal) ^ ((1 : ℝ) / 2) * ∑ j ∈ s₀,
        (v₀ * (β * χ ^ 2 / c ^ 3) ^ ((1 : ℝ) / 2)) * mass j ^ ((3 : ℝ) / 2) := by
      simp only [← Finset.mul_sum]
      ac_rfl
    _ ≤ _ := mul_le_mul' le_rfl (Finset.sum_le_sum hpoint)


/-- The affine geometry supplies the time marginal, unit directions,
tubes and determinant-success conversion. The caller supplies only its
unchanged original prior domination, native chart bounds and cell breadth. -/
theorem native_broad_cells {C : ℝ} (hC0 : 0 ≤ C) (hC : FiniteMK 3 C)
    (F : Frame) (hq : 0 < F.q)
    (θ : Measure Trajectory) [IsFiniteMeasure θ]
    (inc : Measure Incidence) [IsFiniteMeasure inc] (hinc : inc ≤ θ.prod volume)
    (A : Set Trajectory) (hA : MeasurableSet A)
    {B : ℝ} (horigin : ∀ l, ‖nativeOrigin F A l‖ ≤ B)
    {Vmax : ℝ} (hvelocity : ∀ l ∈ A,
      (nativeVelocity F l).1 ^ 2 + (nativeVelocity F l).2 ^ 2 ≤ Vmax ^ 2)
    {ι : Type*} (cells : ι → Set Base) (s₀ : Finset ι)
    (hcm : ∀ j ∈ s₀, MeasurableSet (cells j))
    (hcd : (s₀ : Set ι).PairwiseDisjoint cells)
    {r R : ℝ} (hr : 0 < r) (hR : ∀ j ∈ s₀, cells j ⊆ Metric.closedBall 0 R)
    (hdiam : ∀ j ∈ s₀, ∀ x ∈ cells j, ∀ y ∈ cells j, dist x y < r)
    {η : ℝ} (hη : 0 < η) (cb : ι → ENNReal)
    (hbroad : ∀ j ∈ s₀, ∀ z u : ℝ × ℝ, u.1 ^ 2 + u.2 ^ 2 = 1 →
      cb j ≤ ((inc.restrict
        {z | z.1 ∈ A ∧ nativePosition F z ∈ cells j}).map
          (fun z => nativeVelocity F z.1)) (strip z u η)ᶜ) :
    ∑ j ∈ s₀, volume (cells j) *
      (ENNReal.ofReal (η ^ 2 / (Real.sqrt (1 + Vmax ^ 2)) ^ 3) *
        (cb j ^ 2 * inc {z | z.1 ∈ A ∧ nativePosition F z ∈ cells j}) /
        ENNReal.ofReal (2 * r * F.q) ^ 3) ^ ((1 : ℝ) / 2) ≤
      ENNReal.ofReal (8 * C * r ^ 3) * (θ A) ^ ((3 : ℝ) / 2) := by
  classical
  have hmk := BroadKakeya.broad_cells_kakeya hC0 hC θ inc
    (nativePosition F) (measurable_nativePosition F)
    (nativeOrigin F A) (measurable_nativeOrigin F A hA)
    (nativeVelocity F) (measurable_nativeVelocity F) horigin hr R A hA
    s₀ cells hcm hcd hR (Real.toNNReal (2 * r * F.q))
    (Real.toNNReal_pos.mpr (by positivity))
    (fun j hj => by
      obtain ⟨c, hc⟩ := cell_time_center (cells j) (hdiam j hj)
      rw [← Measure.coe_nnreal_smul, ENNReal.ofNNReal_toNNReal]
      exact original_cell_prior_cap F hq θ inc hinc A hA
        (cells j) (hcm j hj) c r hr.le hc)
    (fun j hj z hz hland => cell_in_native_tube F A hz z.2 _ (hdiam j hj) hland)
    hvelocity hη cb hbroad
  have hpowers (z : ENNReal) : z ^ ((1 : ℝ) / 2) * z ^ ((1 : ℝ) / 2) *
      z ^ ((1 : ℝ) / 2) = z ^ ((3 : ℝ) / 2) := by
    rw [← ENNReal.rpow_add_of_nonneg (1 / 2) (1 / 2) (by norm_num) (by norm_num),
      ← ENNReal.rpow_add_of_nonneg (1 / 2 + 1 / 2) (1 / 2) (by norm_num) (by norm_num)]
    norm_num
  simpa only [ENNReal.ofNNReal_toNNReal, Nat.cast_ofNat,
    show ((3 : ℝ) - 1) = 2 by norm_num, Fin.prod_univ_three, hpowers,
    show (2 : ℝ) ^ 3 = 8 by norm_num] using hmk

end Submission.Lib.K4NativeBaseKakeya.CoherentNativeCellKernel
