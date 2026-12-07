import Mathlib
import Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap

/-!
# Regularity facts and bounds for `energy_dissipation`

From the joint smoothness of `w` on `t > 0` and the chart bounds (LB):
* time slices `w t` and `y ↦ ∂ₜ w(t, y)` are smooth, `s ↦ w s y` has derivative `∂ₜ w`, which is
  continuous in time;
* `|∂ₜ w| ≤ B` for `t ≥ 1` (order 0 of (LB) and compactness);
* `∫ (∂ₜ w(t))² dμ ≥ c(ε) > 0` whenever `sup |∂ₜ w(t)| > ε` (order 1 of (LB), the mean value
  inequality in charts, compactness and positivity of `μ` on open sets).
-/

open Set Filter Topology MeasureTheory
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__StationaryLimit__energy_dissipation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
  [T2Space M] [CompactSpace M]

variable (I) in
/-- Joint smoothness of `w` on positive times (as in the frozen statement). -/
def JointSmooth (w : ℝ → M → ℝ) : Prop :=
  ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I) (modelWithCornersSelf ℝ ℝ)
    ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × M => w p.1 p.2) {p : ℝ × M | 0 < p.1}

variable (I) in
/-- The locally uniform chart bounds (LB) of the frozen statement. -/
def LBHyp (w : ℝ → M → ℝ) : Prop :=
  ∀ x₀ : M, ∃ U ∈ nhds x₀, ∀ m : ℕ, ∃ B : ℝ, ∀ t : ℝ, 1 ≤ t → ∀ y ∈ U,
    ‖iteratedFDeriv ℝ m (fun z : E => w t ((extChartAt I x₀).symm z)) (extChartAt I x₀ y)‖ ≤ B ∧
    ‖iteratedFDeriv ℝ m (fun z : E => deriv (fun s : ℝ => w s ((extChartAt I x₀).symm z)) t)
      (extChartAt I x₀ y)‖ ≤ B

variable {w : ℝ → M → ℝ}

/-! ### Helpers: `w` in time and in charts -/

set_option linter.unusedSectionVars false in
/-- `JointSmooth` in the form used by `contMDiff_slice`. -/
private theorem JointSmooth.contMDiffOn' (hw : JointSmooth I w) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => w p.1 p.2)
      {p : ℝ × M | p.1 ∈ Ioi (0 : ℝ)} :=
  hw

/-- For fixed `y`, `s ↦ w s y` is smooth on `t > 0`. -/
private theorem contDiffOn_time (hw : JointSmooth I w) (y : M) :
    ContDiffOn ℝ ∞ (fun s => w s y) (Ioi 0) := by
  have h1 : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I) ∞ (fun s : ℝ => ((s, y) : ℝ × M)) :=
    contMDiff_id.prodMk contMDiff_const
  exact (hw.contMDiffOn'.comp h1.contMDiffOn (fun s hs => hs)).contDiffOn

/-- `w` read in the chart at `x₀`, `(s, z) ↦ w s (φ⁻¹ z)`, is smooth on `t > 0` times the chart
target. -/
private theorem contDiffOn_chart (hw : JointSmooth I w) (x₀ : M) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E => w p.1 ((extChartAt I x₀).symm p.2))
      (Ioi 0 ×ˢ (extChartAt I x₀).target) := by
  have hfst : ContMDiffOn 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × E => p.1)
      (Ioi 0 ×ˢ (extChartAt I x₀).target) :=
    contDiff_fst.contMDiff.contMDiffOn
  have hsnd : ContMDiffOn 𝓘(ℝ, ℝ × E) I ∞ (fun p : ℝ × E => (extChartAt I x₀).symm p.2)
      (Ioi 0 ×ˢ (extChartAt I x₀).target) :=
    (contMDiffOn_extChartAt_symm x₀).comp contDiff_snd.contMDiff.contMDiffOn (fun p hp => hp.2)
  exact (hw.contMDiffOn'.comp (hfst.prodMk hsnd) (fun p hp => hp.1)).contDiffOn

/-- The time derivative `z ↦ ∂ₜ w(t, φ⁻¹ z)`, read in the chart at `x₀`, is smooth on the chart
target. -/
private theorem contDiffOn_chart_deriv (hw : JointSmooth I w) (x₀ : M) {t : ℝ} (ht : 0 < t) :
    ContDiffOn ℝ ∞ (fun z : E => deriv (fun s => w s ((extChartAt I x₀).symm z)) t)
      (extChartAt I x₀).target := by
  set W : ℝ × E → ℝ := fun p => w p.1 ((extChartAt I x₀).symm p.2)
  have hS : IsOpen (Ioi (0 : ℝ) ×ˢ (extChartAt I x₀).target) :=
    isOpen_Ioi.prod (isOpen_extChartAt_target x₀)
  have hW : ContDiffOn ℝ ∞ W (Ioi 0 ×ˢ (extChartAt I x₀).target) := contDiffOn_chart hw x₀
  have hW' : ContDiffOn ℝ ∞ (fderiv ℝ W) (Ioi 0 ×ˢ (extChartAt I x₀).target) :=
    hW.fderiv_of_isOpen hS (by simp)
  have hpair : ContDiffOn ℝ ∞ (fun z : E => ((t, z) : ℝ × E)) (extChartAt I x₀).target :=
    (contDiff_const.prodMk contDiff_id).contDiffOn
  have hmaps : MapsTo (fun z : E => ((t, z) : ℝ × E)) (extChartAt I x₀).target
      (Ioi 0 ×ˢ (extChartAt I x₀).target) := fun z hz => ⟨ht, hz⟩
  have hG : ContDiffOn ℝ ∞ (fun z : E => fderiv ℝ W (t, z) ((1 : ℝ), (0 : E)))
      (extChartAt I x₀).target :=
    (hW'.comp hpair hmaps).clm_apply contDiffOn_const
  refine hG.congr fun z hz => ?_
  have hd : DifferentiableAt ℝ W (t, z) :=
    (hW.contDiffAt (hS.mem_nhds (hmaps hz))).differentiableAt (by simp)
  have hl : HasDerivAt (fun s : ℝ => ((s, z) : ℝ × E)) ((1 : ℝ), (0 : E)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t z)
  exact (hd.hasFDerivAt.comp_hasDerivAt t hl).deriv

/-- Equicontinuity of the time derivatives `∂ₜ w(t, ·)`, `t ≥ 1`, near every point, from the
first order bound of (LB) and the mean value inequality in the chart. -/
private theorem local_osc (hw : JointSmooth I w) (hLB : LBHyp I w) (x₀ : M) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ N : Set M, IsOpen N ∧ x₀ ∈ N ∧ ∀ t, 1 ≤ t → ∀ y ∈ N, ∀ y' ∈ N,
      |deriv (fun s => w s y) t - deriv (fun s => w s y') t| ≤ ε := by
  obtain ⟨U, hU, hB⟩ := hLB x₀
  obtain ⟨B, hB⟩ := hB 1
  set φ := extChartAt I x₀
  have hnhds : φ.symm ⁻¹' U ∩ φ.target ∈ 𝓝 (φ x₀) :=
    inter_mem (extChartAt_preimage_mem_nhds hU) (extChartAt_target_mem_nhds x₀)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  have hB1 : 0 < |B| + 1 := by positivity
  set δ := min r (ε / (2 * (|B| + 1)))
  have hδpos : 0 < δ := lt_min hr (by positivity)
  refine ⟨φ.source ∩ φ ⁻¹' Metric.ball (φ x₀) δ,
    (continuousOn_extChartAt x₀).isOpen_inter_preimage (isOpen_extChartAt_source x₀)
      Metric.isOpen_ball,
    ⟨mem_extChartAt_source x₀, Metric.mem_ball_self hδpos⟩, ?_⟩
  intro t ht y hy y' hy'
  have ht0 : 0 < t := by linarith
  set V : E → ℝ := fun z => deriv (fun s => w s (φ.symm z)) t with hV_def
  have hV : ContDiffOn ℝ ∞ V φ.target := contDiffOn_chart_deriv hw x₀ ht0
  have hdiff : ∀ z ∈ Metric.ball (φ x₀) r, DifferentiableAt ℝ V z := fun z hz =>
    (hV.contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds (hball hz).2)).differentiableAt
      (by simp)
  have hbound : ∀ z ∈ Metric.ball (φ x₀) r, ‖fderiv ℝ V z‖ ≤ B := by
    intro z hz
    have h := (hB t ht (φ.symm z) (hball hz).1).2
    rw [φ.right_inv (hball hz).2, norm_iteratedFDeriv_one] at h
    exact h
  have hyb : φ y ∈ Metric.ball (φ x₀) r := Metric.ball_subset_ball (min_le_left _ _) hy.2
  have hy'b : φ y' ∈ Metric.ball (φ x₀) r := Metric.ball_subset_ball (min_le_left _ _) hy'.2
  have hmvt := (convex_ball (φ x₀) r).norm_image_sub_le_of_norm_fderiv_le hdiff hbound hy'b hyb
  have hVy : V (φ y) = deriv (fun s => w s y) t := by
    simp only [hV_def, φ.left_inv hy.1]
  have hVy' : V (φ y') = deriv (fun s => w s y') t := by
    simp only [hV_def, φ.left_inv hy'.1]
  rw [hVy, hVy', Real.norm_eq_abs] at hmvt
  have hdist : ‖φ y - φ y'‖ ≤ 2 * δ := by
    have h1 : dist (φ y) (φ x₀) < δ := hy.2
    have h2 : dist (φ y') (φ x₀) < δ := hy'.2
    have h3 : dist (φ y) (φ y') ≤ dist (φ y) (φ x₀) + dist (φ y') (φ x₀) :=
      dist_triangle_right _ _ _
    rw [← dist_eq_norm]
    linarith
  have hδle : δ ≤ ε / (2 * (|B| + 1)) := min_le_right _ _
  have hn : 0 ≤ ‖φ y - φ y'‖ := norm_nonneg _
  have hkey : (|B| + 1) * (2 * (ε / (2 * (|B| + 1)))) = ε := by
    field_simp
  calc |deriv (fun s => w s y) t - deriv (fun s => w s y') t|
      ≤ B * ‖φ y - φ y'‖ := hmvt
    _ ≤ |B| * ‖φ y - φ y'‖ := mul_le_mul_of_nonneg_right (le_abs_self B) hn
    _ ≤ (|B| + 1) * (2 * (ε / (2 * (|B| + 1)))) := by
        apply mul_le_mul (by linarith) (by linarith) hn hB1.le
    _ = ε := hkey

/-! ### The statements -/

theorem slice_smooth (hw : JointSmooth I w) {t : ℝ} (ht : 0 < t) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (w t) :=
  Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap.contMDiff_slice isOpen_Ioi
    hw.contMDiffOn' ht

theorem deriv_slice_smooth (hw : JointSmooth I w) {t : ℝ} (ht : 0 < t) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => deriv (fun s => w s y) t) := by
  intro y₀
  have hV := contDiffOn_chart_deriv hw y₀ ht
  have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
      (fun z : E => deriv (fun s => w s ((extChartAt I y₀).symm z)) t) (extChartAt I y₀ y₀) :=
    (hV.contDiffAt (extChartAt_target_mem_nhds y₀)).contMDiffAt
  have h2 := h1.comp y₀ (contMDiffAt_extChartAt (I := I) (x := y₀))
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [extChartAt_source_mem_nhds (I := I) y₀] with y hy
  simp only [Function.comp_apply, (extChartAt I y₀).left_inv hy]

theorem hasDerivAt_time (hw : JointSmooth I w) (y : M) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => w s y) (deriv (fun s => w s y) t) t :=
  (((contDiffOn_time hw y).contDiffAt (Ioi_mem_nhds ht)).differentiableAt (by simp)).hasDerivAt

theorem continuousAt_deriv_time (hw : JointSmooth I w) (y : M) {t : ℝ} (ht : 0 < t) :
    ContinuousAt (fun s => deriv (fun s' => w s' y) s) t :=
  ((contDiffOn_time hw y).continuousOn_deriv_of_isOpen isOpen_Ioi (by simp)).continuousAt
    (Ioi_mem_nhds ht)

theorem exists_bound_deriv (hLB : LBHyp I w) :
    ∃ B, ∀ t, 1 ≤ t → ∀ y, |deriv (fun s => w s y) t| ≤ B := by
  unfold LBHyp at hLB
  choose U hU hB using hLB
  choose B hB using fun x₀ => hB x₀ 0
  obtain ⟨T, hT⟩ := CompactSpace.elim_nhds_subcover (fun x₀ => U x₀ ∩ (extChartAt I x₀).source)
    (fun x₀ => inter_mem (hU x₀) (extChartAt_source_mem_nhds x₀))
  refine ⟨∑ x₀ ∈ T, |B x₀|, fun t ht y => ?_⟩
  have hy : y ∈ (⊤ : Set M) := mem_univ y
  rw [← hT] at hy
  obtain ⟨x₀, hx₀T, hyx⟩ := Set.mem_iUnion₂.mp hy
  obtain ⟨hyU, hys⟩ := hyx
  have h := (hB x₀ t ht y hyU).2
  simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
  rw [(extChartAt I x₀).left_inv hys] at h
  calc |deriv (fun s => w s y) t| ≤ B x₀ := h
    _ ≤ |B x₀| := le_abs_self _
    _ ≤ ∑ x₀ ∈ T, |B x₀| := Finset.single_le_sum (fun i _ => abs_nonneg (B i)) hx₀T

theorem lower_bound_of_LB [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsFiniteMeasure μ]
    (hpos : ∀ U : Set M, IsOpen U → U.Nonempty → 0 < μ U) (hw : JointSmooth I w)
    (hLB : LBHyp I w) :
    ∀ ε > 0, ∃ c > 0, ∀ t, 1 ≤ t → (∃ x, ε < |deriv (fun s => w s x) t|) →
      c ≤ ∫ x, (deriv (fun s => w s x) t) ^ 2 ∂μ := by
  intro ε hε
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨1, one_pos, fun t _ ⟨x, _⟩ => isEmptyElim x⟩
  have hε2 : 0 < ε / 2 := by positivity
  choose N hNo hxN hN using fun x₀ => local_osc hw hLB x₀ hε2
  obtain ⟨T, hT⟩ := CompactSpace.elim_nhds_subcover N (fun x => (hNo x).mem_nhds (hxN x))
  have hTne : T.Nonempty := by
    obtain ⟨y⟩ := hM
    have hy : y ∈ (⊤ : Set M) := mem_univ y
    rw [← hT] at hy
    obtain ⟨x, hxT, -⟩ := Set.mem_iUnion₂.mp hy
    exact ⟨x, hxT⟩
  have hμpos : ∀ x, 0 < μ.real (N x) := fun x =>
    ENNReal.toReal_pos (hpos _ (hNo x) ⟨x, hxN x⟩).ne' (measure_ne_top μ _)
  refine ⟨T.inf' hTne (fun x => (ε / 2) ^ 2 * μ.real (N x)), ?_, ?_⟩
  · show 0 < _
    rw [Finset.lt_inf'_iff]
    intro x _
    exact mul_pos (pow_pos hε2 2) (hμpos x)
  · rintro t ht ⟨x, hx⟩
    have hx' : x ∈ (⊤ : Set M) := mem_univ x
    rw [← hT] at hx'
    obtain ⟨j, hjT, hxj⟩ := Set.mem_iUnion₂.mp hx'
    have hcont : Continuous (fun y => deriv (fun s => w s y) t) :=
      (deriv_slice_smooth hw (by linarith : (0 : ℝ) < t)).continuous
    have hint : Integrable (fun y => (deriv (fun s => w s y) t) ^ 2) μ :=
      (hcont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hlow : ∀ y ∈ N j, (ε / 2) ^ 2 ≤ (deriv (fun s => w s y) t) ^ 2 := by
      intro y hy
      have h1 := hN j t ht y hy x hxj
      have h2 : ε / 2 ≤ |deriv (fun s => w s y) t| := by
        have h3 := abs_sub_abs_le_abs_sub (deriv (fun s => w s x) t) (deriv (fun s => w s y) t)
        rw [abs_sub_comm (deriv (fun s => w s x) t)] at h3
        linarith
      calc (ε / 2) ^ 2 ≤ |deriv (fun s => w s y) t| ^ 2 := pow_le_pow_left₀ hε2.le h2 2
        _ = (deriv (fun s => w s y) t) ^ 2 := sq_abs _
    calc T.inf' hTne (fun x => (ε / 2) ^ 2 * μ.real (N x))
        ≤ (ε / 2) ^ 2 * μ.real (N j) := Finset.inf'_le _ hjT
      _ ≤ ∫ y in N j, (deriv (fun s => w s y) t) ^ 2 ∂μ :=
          setIntegral_ge_of_const_le_real (hNo j).measurableSet (measure_ne_top μ _) hlow
            hint.integrableOn
      _ ≤ ∫ y, (deriv (fun s => w s y) t) ^ 2 ∂μ :=
          setIntegral_le_integral hint (Eventually.of_forall fun y => sq_nonneg _)

end Submission.Obl.SphereFlow__StationaryLimit__energy_dissipation
