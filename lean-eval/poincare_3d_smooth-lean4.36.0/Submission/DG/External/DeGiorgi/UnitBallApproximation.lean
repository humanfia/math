-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/External/DeGiorgi/UnitBallApproximationCore/Profiles.lean, DifferentialGeometry/External/DeGiorgi/UnitBallApproximationCore/Rescaling.lean, DifferentialGeometry/External/DeGiorgi/UnitBallApproximationCore/Dilation.lean, DifferentialGeometry/External/DeGiorgi/UnitBallApproximationCore/Approximation.lean, DifferentialGeometry/External/DeGiorgi/UnitBallApproximationCore.lean, DifferentialGeometry/External/DeGiorgi/UnitBallApproximation.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Submission.DG.External.DeGiorgi.SobolevSpace

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/External/DeGiorgi/UnitBallApproximationCore/Profiles.lean ======
section


/-!
# Chapter 02: Unit-Ball Approximation Profiles

This module contains the smooth cutoff profiles and the basic compact-support
approximation tool used in the unit-ball argument.
-/

noncomputable section

open MeasureTheory Topology Set Function
open scoped ENNReal NNReal

namespace DeGiorgi

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

open Real in
private lemma smoothTransition_differentiable' :
    Differentiable ℝ smoothTransition :=
  smoothTransition.contDiff.differentiable_one

open Real in
private lemma smoothTransition_deriv_continuous' :
    Continuous (deriv smoothTransition) := by
  exact smoothTransition.contDiff.continuous_deriv_one

open Real in
private lemma st_deriv_zero_neg {x : ℝ} (hx : x < 0) :
    deriv smoothTransition x = 0 := by
  have h : smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact smoothTransition.zero_of_nonpos hy.le
  exact h.deriv_eq.trans (deriv_const x (0 : ℝ))

open Real in
private lemma st_deriv_zero_gt {x : ℝ} (hx : 1 < x) :
    deriv smoothTransition x = 0 := by
  have h : smoothTransition =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact smoothTransition.one_of_one_le hy.le
  exact h.deriv_eq.trans (deriv_const x (1 : ℝ))

open Real in
private lemma smoothTransition_nnnorm_deriv_bounded :
    ∃ C : ℝ≥0, ∀ x : ℝ, ‖deriv smoothTransition x‖₊ ≤ C := by
  have h1 : ContDiff ℝ 1 smoothTransition := smoothTransition.contDiff
  have h_cont : Continuous (deriv smoothTransition) := h1.continuous_deriv_one
  obtain ⟨M, -, hM_max⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn
    (nonempty_Icc.2 zero_le_one) h_cont.norm.continuousOn
  have hbound : ∀ x : ℝ, ‖deriv smoothTransition x‖ ≤ ‖deriv smoothTransition M‖ := by
    intro x
    by_cases hx0 : x < 0
    · rw [st_deriv_zero_neg hx0, norm_zero]
      exact norm_nonneg _
    · by_cases hx1 : 1 < x
      · rw [st_deriv_zero_gt hx1, norm_zero]
        exact norm_nonneg _
      · push Not at hx0 hx1
        exact Filter.eventually_principal.mp hM_max x (Set.mem_Icc.2 ⟨hx0, hx1⟩)
  refine ⟨‖deriv smoothTransition M‖₊, fun x => ?_⟩
  exact NNReal.coe_le_coe.mp (by simpa using hbound x)

/-- Universal derivative bound for smooth cutoff profiles. -/
noncomputable def Mst : ℝ≥0 := smoothTransition_nnnorm_deriv_bounded.choose

open Real in
lemma smoothTransition_nnnorm_deriv_le :
    ∀ x : ℝ, ‖deriv smoothTransition x‖₊ ≤ Mst :=
  smoothTransition_nnnorm_deriv_bounded.choose_spec

open Real in
lemma smoothTransition_lipschitz : LipschitzWith Mst Real.smoothTransition :=
  lipschitzWith_of_nnnorm_deriv_le smoothTransition_differentiable'
    smoothTransition_nnnorm_deriv_le

def myCutoff (x₀ : E) (r R : ℝ) (x : E) : ℝ :=
  Real.smoothTransition ((R - ‖x - x₀‖) / (R - r))

omit [NeZero d] in
lemma myCutoff_nonneg (x₀ : E) (r R : ℝ) (x : E) : 0 ≤ myCutoff x₀ r R x :=
  Real.smoothTransition.nonneg _

omit [NeZero d] in
lemma myCutoff_le_one (x₀ : E) (r R : ℝ) (x : E) : myCutoff x₀ r R x ≤ 1 :=
  Real.smoothTransition.le_one _

omit [NeZero d] in
lemma myCutoff_eq_one {x₀ : E} {r R : ℝ} (hrR : r < R) {x : E}
    (hx : x ∈ Metric.ball x₀ r) : myCutoff x₀ r R x = 1 := by
  unfold myCutoff
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ (sub_pos.2 hrR)]
  have : ‖x - x₀‖ < r := by rwa [← dist_eq_norm, ← Metric.mem_ball]
  linarith

omit [NeZero d] in
lemma myCutoff_eq_zero {x₀ : E} {r R : ℝ} (hrR : r < R) {x : E}
    (hx : x ∉ Metric.closedBall x₀ R) : myCutoff x₀ r R x = 0 := by
  unfold myCutoff
  apply Real.smoothTransition.zero_of_nonpos
  have hx' : R < dist x x₀ := by
    rw [Metric.mem_closedBall, not_le] at hx
    exact hx
  have hx'' : R < ‖x - x₀‖ := by
    simpa [dist_eq_norm] using hx'
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

omit [NeZero d] in
lemma myCutoff_support_subset (x₀ : E) {r R : ℝ} (hrR : r < R) :
    tsupport (myCutoff x₀ r R) ⊆ Metric.closedBall x₀ R := by
  apply closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
  contrapose! hx
  simp only [mem_support, ne_eq, not_not]
  exact myCutoff_eq_zero hrR hx

omit [NeZero d] in
lemma myCutoff_contDiff {x₀ : E} {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ContDiff ℝ (⊤ : ℕ∞) (myCutoff x₀ r R) := by
  have hRr : (0 : ℝ) < R - r := sub_pos.2 hrR
  rw [contDiff_iff_contDiffAt]
  intro x
  unfold myCutoff
  rcases eq_or_ne (x - x₀) 0 with hx | hx
  · have hxx : x = x₀ := sub_eq_zero.mp hx
    subst x
    have harg : ContinuousAt (fun y : E => (R - ‖y - x₀‖) / (R - r)) x₀ := by
      apply ContinuousAt.div
      · exact continuousAt_const.sub (continuous_norm.continuousAt.comp
          (continuousAt_id.sub continuousAt_const))
      · exact continuousAt_const
      · exact hRr.ne'
    have hgt : 1 < (fun y : E => (R - ‖y - x₀‖) / (R - r)) x₀ := by
      simp only [sub_self, norm_zero, sub_zero]
      rw [one_lt_div hRr]
      linarith
    have hge1 : ∀ᶠ y in 𝓝 x₀, 1 ≤ (R - ‖y - x₀‖) / (R - r) :=
      harg.eventually (Ioi_mem_nhds hgt) |>.mono fun y hy => le_of_lt hy
    have hconst : ContDiffAt ℝ (⊤ : ℕ∞) (fun _ : E => (1 : ℝ)) x₀ := contDiffAt_const
    exact hconst.congr_of_eventuallyEq
      (hge1.mono fun y hy => Real.smoothTransition.one_of_one_le hy)
  · have hnorm : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : E => ‖y - x₀‖) x :=
      (contDiffAt_norm ℝ hx).comp x (contDiffAt_id.sub contDiffAt_const)
    have harg : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : E => (R - ‖y - x₀‖) / (R - r)) x := by
      exact ((contDiffAt_const.sub hnorm).div contDiffAt_const hRr.ne').congr_of_eventuallyEq <|
        Filter.Eventually.of_forall fun _ => rfl
    have hsmooth : ContDiffAt ℝ (⊤ : ℕ∞) Real.smoothTransition
        ((R - ‖x - x₀‖) / (R - r)) := Real.smoothTransition.contDiffAt
    exact ContDiffAt.comp
      (f := fun y : E => (R - ‖y - x₀‖) / (R - r))
      (g := Real.smoothTransition) x hsmooth harg

omit [NeZero d] in
private lemma radial_lipschitz (x₀ : E) {r R : ℝ} (hrR : r < R) :
    LipschitzWith ⟨(R - r)⁻¹, inv_nonneg.mpr (sub_pos.2 hrR).le⟩
      (fun x : E => (R - ‖x - x₀‖) / (R - r)) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    simp only [dist_eq_norm, Real.norm_eq_abs]
    have hpos : (0 : ℝ) < R - r := sub_pos.2 hrR
    have key : abs (‖y - x₀‖ - ‖x - x₀‖) ≤ ‖x - y‖ := calc
      abs (‖y - x₀‖ - ‖x - x₀‖) ≤ ‖(y - x₀) - (x - x₀)‖ := by
        exact abs_norm_sub_norm_le (y - x₀) (x - x₀)
      _ = ‖y - x‖ := by congr 1; abel
      _ = ‖x - y‖ := by exact norm_sub_rev y x
    have hsub : (R - ‖x - x₀‖) / (R - r) - (R - ‖y - x₀‖) / (R - r) =
        (‖y - x₀‖ - ‖x - x₀‖) / (R - r) := by ring
    rw [hsub, abs_div, abs_of_pos hpos]
    change |‖y - x₀‖ - ‖x - x₀‖| / (R - r) ≤ (R - r)⁻¹ * ‖x - y‖
    rw [inv_mul_eq_div]
    exact div_le_div_of_nonneg_right key hpos.le

omit [NeZero d] in
lemma myCutoff_lipschitz (x₀ : E) {r R : ℝ} (hrR : r < R) :
    LipschitzWith (Mst * ⟨(R - r)⁻¹, inv_nonneg.mpr (sub_pos.2 hrR).le⟩)
      (myCutoff x₀ r R) :=
  smoothTransition_lipschitz.comp (radial_lipschitz x₀ hrR)

omit [NeZero d] in
lemma myCutoff_fderiv_bound (x₀ : E) {r R : ℝ} (hrR : r < R) (x : E) :
    ‖fderiv ℝ (myCutoff x₀ r R) x‖ ≤ ↑Mst * (R - r)⁻¹ := by
  have h : ‖fderiv ℝ (myCutoff x₀ r R) x‖ ≤
      ↑(Mst * ⟨(R - r)⁻¹, inv_nonneg.mpr (sub_nonneg.mpr hrR.le)⟩) :=
    norm_fderiv_le_of_lipschitz (𝕜 := ℝ) (x₀ := x) (myCutoff_lipschitz x₀ hrR)
  change ‖fderiv ℝ (myCutoff x₀ r R) x‖ ≤ (Mst : ℝ) * (R - r)⁻¹ at h
  exact h

structure Cutoff (x₀ : E) (r R : ℝ) where
  toFun : E → ℝ
  smooth : ContDiff ℝ (⊤ : ℕ∞) toFun
  nonneg : ∀ x, 0 ≤ toFun x
  le_one : ∀ x, toFun x ≤ 1
  eq_one : ∀ x ∈ Metric.ball x₀ r, toFun x = 1
  support_subset : tsupport toFun ⊆ Metric.closedBall x₀ R
  grad_bound : ∀ x, ‖fderiv ℝ toFun x‖ ≤ ↑Mst * (R - r)⁻¹

omit [NeZero d] in
theorem Cutoff.exists (x₀ : E) {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    ∃ _η : Cutoff x₀ r R, True :=
  ⟨⟨myCutoff x₀ r R,
    by simpa using (myCutoff_contDiff (x₀ := x₀) hr hR),
    myCutoff_nonneg x₀ r R,
    myCutoff_le_one x₀ r R,
    fun x hx => myCutoff_eq_one (x₀ := x₀) hR hx,
    myCutoff_support_subset x₀ hR,
    fun x => myCutoff_fderiv_bound x₀ hR x⟩, trivial⟩

omit [NeZero d] in
theorem Lp_approx_by_continuous_compactly_supported
    {f : E → ℝ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp' : p ≠ ⊤)
    (hf : MemLp f p volume)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ g : E → ℝ, Continuous g ∧ HasCompactSupport g ∧
      eLpNorm (f - g) p volume < δ := by
  obtain ⟨ε, hε_pos, hε_lt⟩ : ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal ε < δ := by
    by_cases hδ_top : δ = ⊤
    · exact ⟨1, one_pos, hδ_top ▸ ENNReal.ofReal_lt_top⟩
    · have hδ_lt_top : δ < ⊤ := lt_top_iff_ne_top.mpr hδ_top
      refine ⟨(δ / 2).toReal,
        ENNReal.toReal_pos (ENNReal.div_pos hδ.ne' (by norm_num)).ne'
          (ENNReal.div_lt_top hδ_lt_top.ne (by norm_num)).ne, ?_⟩
      calc
        ENNReal.ofReal (δ / 2).toReal = δ / 2 :=
          ENNReal.ofReal_toReal (ENNReal.div_lt_top hδ_lt_top.ne (by norm_num)).ne
        _ < δ := ENNReal.half_lt_self hδ.ne' hδ_top
  obtain ⟨g, hg_supp, hg_smooth, hg_norm⟩ := hf.exist_eLpNorm_sub_le hp' hp hε_pos
  exact ⟨g, hg_smooth.continuous, hg_supp, lt_of_le_of_lt hg_norm hε_lt⟩


end DeGiorgi
end
end
-- ====== end DifferentialGeometry/External/DeGiorgi/UnitBallApproximationCore/Profiles.lean ======

-- ====== begin DifferentialGeometry/External/DeGiorgi/UnitBallApproximationCore/Rescaling.lean ======
section


/-!
# Chapter 02: Unit-Ball Rescaling Layer

This module packages the rescaling of Sobolev witnesses to the unit ball.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace DeGiorgi

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The dilation used in the star-shaped approximation argument. -/
def unitBallDilate (lam : ℝ) (u : E → ℝ) : E → ℝ :=
  fun x => u (lam⁻¹ • x)


omit [NeZero d] in
lemma unitBallDilate_apply (lam : ℝ) (u : E → ℝ) (x : E) :
    unitBallDilate (d := d) lam u x = u (lam⁻¹ • x) := rfl

omit [NeZero d] in
lemma smul_inv_mem_unitBall {lam : ℝ} (hlam : 1 < lam) {x : E}
    (hx : x ∈ Metric.ball (0 : E) 1) :
    lam⁻¹ • x ∈ Metric.ball (0 : E) 1 := by
  rw [Metric.mem_ball, dist_zero_right] at hx ⊢
  have hlam_pos : 0 < lam := lt_trans zero_lt_one hlam
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam_pos.le)]
  have hinv_lt_one : lam⁻¹ < 1 := by
    exact inv_lt_one_of_one_lt₀ hlam
  have hmul : lam⁻¹ * ‖x‖ ≤ ‖x‖ := by
    exact mul_le_of_le_one_left (norm_nonneg x) hinv_lt_one.le
  exact lt_of_le_of_lt hmul hx

omit [NeZero d] in
private lemma rescale_memLp_helper {p : ℝ≥0∞} {x₀ : E} {R : ℝ} {f : E → ℝ}
    (hR : 0 < R) (hf : MemLp f p (volume.restrict (Metric.ball x₀ R))) :
    MemLp (fun z => f (x₀ + R • z)) p (volume.restrict (Metric.ball (0 : E) 1)) := by
  set T := fun z : E => x₀ + R • z
  have hT_emb : MeasurableEmbedding T :=
    ((MeasurableEquiv.addLeft x₀).measurableEmbedding).comp
      ((Homeomorph.smul (isUnit_iff_ne_zero.2 hR.ne').unit).toMeasurableEquiv.measurableEmbedding)
  have hpre : T ⁻¹' (Metric.ball x₀ R) = Metric.ball (0 : E) 1 := by
    ext z
    simp only [T, mem_preimage, Metric.mem_ball, dist_comm, dist_eq_norm]
    constructor
    · intro h
      have : x₀ - (x₀ + R • z) = -(R • z) := by abel
      rw [this, norm_neg, norm_smul, Real.norm_of_nonneg hR.le] at h
      simp only [sub_zero]
      rwa [show R * ‖z‖ < R ↔ ‖z‖ < 1 from by constructor <;> intro hh <;> nlinarith] at h
    · intro h
      simp only [sub_zero] at h
      have : x₀ - (x₀ + R • z) = -(R • z) := by abel
      rw [this, norm_neg, norm_smul, Real.norm_of_nonneg hR.le]
      nlinarith
  rw [show (fun z => f (x₀ + R • z)) = f ∘ T from rfl, ← hpre,
    ← hT_emb.memLp_map_measure_iff, ← hT_emb.restrict_map,
    show Measure.map T volume =
        ENNReal.ofReal (|R ^ Module.finrank ℝ E|⁻¹) • (volume : Measure E) from by
          rw [show T = (fun z => x₀ + z) ∘ (fun z => R • z) from rfl,
            ← Measure.map_map (measurable_const_add x₀) (measurable_const_smul R),
            Measure.map_addHaar_smul volume hR.ne',
            Measure.map_smul _ (measurable_const_add x₀).aemeasurable,
            (measurePreserving_add_left volume x₀).map_eq, abs_inv],
    Measure.restrict_smul]
  exact hf.smul_measure ENNReal.ofReal_ne_top

omit [NeZero d] in
private lemma rescale_cov_helper {x₀ : E} {R : ℝ} (hR : 0 < R) (f : E → ℝ) :
    ∫ z in Metric.ball (0 : E) 1, f (x₀ + R • z) =
      (R ^ Module.finrank ℝ E)⁻¹ * ∫ x in Metric.ball x₀ R, f x := by
  open scoped Pointwise in
  have hscale := Measure.setIntegral_comp_smul_of_pos volume (fun x => f (x₀ + x))
    (Metric.ball (0 : E) 1) hR
  open scoped Pointwise in
  rw [show R • Metric.ball (0 : E) 1 = Metric.ball (0 : E) R from by
    rw [smul_unitBall hR.ne']
    simp [Real.norm_of_nonneg hR.le]] at hscale
  rw [hscale]
  congr 1
  rw [show Metric.ball x₀ R = (x₀ + ·) '' Metric.ball (0 : E) R from by simp]
  exact ((measurePreserving_add_left volume x₀).setIntegral_image_emb
    (MeasurableEquiv.addLeft x₀).measurableEmbedding f (Metric.ball (0 : E) R)).symm

omit [NeZero d] in
private lemma weakPartialDeriv_rescale_to_unitBall
    {i : Fin d} {x₀ : E} {R : ℝ} {u g : E → ℝ}
    (hR : 0 < R)
    (hg_weak : HasWeakPartialDeriv i g u (Metric.ball x₀ R)) :
    HasWeakPartialDeriv i (fun z => R * g (x₀ + R • z)) (fun z => u (x₀ + R • z))
      (Metric.ball (0 : E) 1) := by
  intro φ hφ_smooth hφ_supp hφ_sub
  set ψ : E → ℝ := fun x => φ (R⁻¹ • (x - x₀))
  have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    hφ_smooth.comp ((contDiff_const_smul R⁻¹).comp (contDiff_id.sub contDiff_const))
  have hψ_supp : HasCompactSupport ψ := by
    set h : E ≃ₜ E := (Homeomorph.addRight (-x₀)).trans
      (Homeomorph.smulOfNeZero R⁻¹ (inv_ne_zero hR.ne'))
    exact (show ψ = φ ∘ h from by
      ext x
      simp [ψ, h, Homeomorph.addRight, Homeomorph.smulOfNeZero, sub_eq_add_neg]) ▸
      hφ_supp.comp_homeomorph h
  have hψ_tsub : tsupport ψ ⊆ Metric.ball x₀ R := by
    intro x hx
    have hcont : Continuous (fun x : E => R⁻¹ • (x - x₀)) :=
      (continuous_const_smul R⁻¹).comp (continuous_id.sub continuous_const)
    have h2 := hφ_sub ((tsupport_comp_subset_preimage _ hcont) hx)
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
      at h2
    rw [Metric.mem_ball, dist_eq_norm]
    rwa [inv_mul_lt_iff₀ hR, mul_one] at h2
  have key := hg_weak ψ hψ_smooth hψ_supp hψ_tsub
  have hψ_at_T : ∀ z : E, ψ (x₀ + R • z) = φ z := fun z => by
    change φ (R⁻¹ • ((x₀ + R • z) - x₀)) = φ z
    simp [smul_smul, inv_mul_cancel₀ hR.ne']
  have hfderiv_rel : ∀ z : E, (fderiv ℝ φ z) (EuclideanSpace.single i 1) =
      R * (fderiv ℝ ψ (x₀ + R • z)) (EuclideanSpace.single i 1) := by
    intro z
    set S := fun x : E => R⁻¹ • (x - x₀)
    have harg : S (x₀ + R • z) = z := by
      simp [S, smul_smul, inv_mul_cancel₀ hR.ne']
    have hS_fd : HasFDerivAt S (R⁻¹ • ContinuousLinearMap.id ℝ E) (x₀ + R • z) := by
      have h3 := (hasFDerivAt_id (𝕜 := ℝ) (x₀ + R • z)).sub
        (hasFDerivAt_const (𝕜 := ℝ) x₀ (x₀ + R • z))
      simp only [sub_zero] at h3
      exact h3.const_smul R⁻¹
    have hφ_at : HasFDerivAt φ (fderiv ℝ φ z) z :=
      ((hφ_smooth.differentiable (by simp)).differentiableAt (x := z)).hasFDerivAt
    rw [← harg] at hφ_at
    have h_comp := hφ_at.comp (x₀ + R • z) hS_fd
    rw [harg] at h_comp
    rw [show ψ = φ ∘ S from rfl, h_comp.fderiv]
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]
  set c := (R ^ Module.finrank ℝ E)⁻¹
  have lhs_eq :
      ∫ z in Metric.ball (0 : E) 1, u (x₀ + R • z) * (fderiv ℝ φ z) (EuclideanSpace.single i 1) =
        R * (c * ∫ x in Metric.ball x₀ R, u x * (fderiv ℝ ψ x) (EuclideanSpace.single i 1)) := by
    simp_rw [hfderiv_rel, show ∀ z : E,
      u (x₀ + R • z) * (R * (fderiv ℝ ψ (x₀ + R • z)) (EuclideanSpace.single i 1)) =
        R * (u (x₀ + R • z) * (fderiv ℝ ψ (x₀ + R • z)) (EuclideanSpace.single i 1))
      from fun z => by ring]
    rw [integral_const_mul]
    congr 1
    exact rescale_cov_helper hR
      (fun x => u x * (fderiv ℝ ψ x) (EuclideanSpace.single i 1))
  have rhs_eq :
      -∫ z in Metric.ball (0 : E) 1, R * g (x₀ + R • z) * φ z =
        -(R * (c * ∫ x in Metric.ball x₀ R, g x * ψ x)) := by
    simp_rw [show ∀ z, R * g (x₀ + R • z) * φ z =
      R * (g (x₀ + R • z) * ψ (x₀ + R • z)) from
      fun z => by rw [hψ_at_T]; ring]
    rw [integral_const_mul]
    congr 1
    congr 1
    exact rescale_cov_helper hR (fun x => g x * ψ x)
  rw [lhs_eq, rhs_eq, key]
  ring

/-- Rescaling a witness on `B_R(x₀)` to a witness on the unit ball. -/
noncomputable def MemW1pWitness.rescaleToUnitBall
    {p : ℝ≥0∞} {x₀ : E} {R : ℝ} {u : E → ℝ}
    (hR : 0 < R)
    (hw : MemW1pWitness p u (Metric.ball x₀ R)) :
    MemW1pWitness p (fun z => u (x₀ + R • z)) (Metric.ball (0 : E) 1) where
  memLp := by
    exact rescale_memLp_helper hR hw.memLp
  weakGrad := fun z => R • hw.weakGrad (x₀ + R • z)
  weakGrad_component_memLp := by
    intro i
    simpa [Pi.smul_apply, smul_eq_mul] using
      (rescale_memLp_helper (x₀ := x₀) (R := R) hR (hw.weakGrad_component_memLp i)).const_mul R
  isWeakGrad := by
    intro i
    simpa [Pi.smul_apply, smul_eq_mul] using
      weakPartialDeriv_rescale_to_unitBall (x₀ := x₀) (R := R) (u := u)
        (g := fun x => hw.weakGrad x i) hR (hw.isWeakGrad i)

omit [NeZero d] in
theorem eLpNorm_rescale_to_unitBall
    {p : ℝ≥0∞} {x₀ : E} {R : ℝ} {f : E → ℝ}
    (hR : 0 < R) (_hp : p ≠ 0) (hp' : p ≠ ⊤) :
    eLpNorm (fun z => f (x₀ + R • z)) p (volume.restrict (Metric.ball (0 : E) 1)) =
      ENNReal.ofReal (R⁻¹ ^ (d / p.toReal)) *
        eLpNorm f p (volume.restrict (Metric.ball x₀ R)) := by
  let _ := _hp
  set T := fun z : E => x₀ + R • z with hT_def
  have hR' : R ≠ 0 := hR.ne'
  have hT_emb : MeasurableEmbedding T :=
    ((MeasurableEquiv.addLeft x₀).measurableEmbedding).comp
      ((Homeomorph.smul (isUnit_iff_ne_zero.2 hR').unit).toMeasurableEquiv.measurableEmbedding)
  rw [show (fun z => f (x₀ + R • z)) = f ∘ T from rfl, ← hT_emb.eLpNorm_map_measure]
  have hpreimage : T ⁻¹' (Metric.ball x₀ R) = Metric.ball (0 : E) 1 := by
    ext z
    simp only [T, mem_preimage, Metric.mem_ball, dist_comm, dist_eq_norm]
    constructor
    · intro h
      have : x₀ - (x₀ + R • z) = -(R • z) := by abel
      rw [this, norm_neg, norm_smul, Real.norm_of_nonneg hR.le] at h
      simp only [sub_zero]
      rwa [show R * ‖z‖ < R ↔ ‖z‖ < 1 from by constructor <;> intro hh <;> nlinarith] at h
    · intro h
      simp only [sub_zero] at h
      have : x₀ - (x₀ + R • z) = -(R • z) := by abel
      rw [this, norm_neg, norm_smul, Real.norm_of_nonneg hR.le]
      nlinarith
  conv_lhs => rw [show Metric.ball (0 : E) 1 = T ⁻¹' Metric.ball x₀ R from hpreimage.symm]
  rw [← Measure.restrict_map hT_emb.measurable measurableSet_ball]
  have hmap : Measure.map T (volume : Measure E) =
      ENNReal.ofReal (|R ^ Module.finrank ℝ E|⁻¹) • volume := by
    rw [show T = (fun z => x₀ + z) ∘ (fun z => R • z) from rfl]
    rw [← Measure.map_map (measurable_const_add x₀) (measurable_const_smul R)]
    rw [Measure.map_addHaar_smul volume hR']
    rw [Measure.map_smul _ (measurable_const_add x₀).aemeasurable,
      (measurePreserving_add_left volume x₀).map_eq, abs_inv]
  rw [hmap, Measure.restrict_smul, eLpNorm_smul_measure_of_ne_zero_of_ne_top _hp hp']
  simp only [smul_eq_mul]
  congr 1
  have hfin : Module.finrank ℝ E = d := by simp
  rw [hfin]
  have hRd_pos : (0 : ℝ) < R ^ d := pow_pos hR d
  rw [abs_of_pos hRd_pos]
  rw [show (R ^ d)⁻¹ = R⁻¹ ^ d from (inv_pow R d).symm]
  have hRinv_nonneg : (0 : ℝ) ≤ R⁻¹ := inv_nonneg.mpr hR.le
  rw [ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hRinv_nonneg d) ENNReal.toReal_nonneg]
  congr 1
  rw [← Real.rpow_natCast (R⁻¹) d, ← Real.rpow_mul hRinv_nonneg]
  congr 1
  rw [ENNReal.toReal_div, ENNReal.toReal_one]
  ring


end DeGiorgi
end
end
-- ====== end DifferentialGeometry/External/DeGiorgi/UnitBallApproximationCore/Rescaling.lean ======

-- ====== begin DifferentialGeometry/External/DeGiorgi/UnitBallApproximationCore/Dilation.lean ======
section


/-!
# Chapter 02: Unit-Ball Dilation Layer

This module contains the inward and outward dilation machinery around the unit
ball.
-/

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace DeGiorgi

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Dilation inward on the unit ball preserves `W^{1,p}` membership.

This is the witness-level version of the standard star-shaped-domain pullback
`x ↦ λ⁻¹ x` for `λ > 1`. -/
noncomputable def MemW1pWitness.unitBallDilate
    {p : ℝ≥0∞} {u : E → ℝ} {lam : ℝ}
    (hlam : 1 < lam)
    (hw : MemW1pWitness p u (Metric.ball (0 : E) 1)) :
    MemW1pWitness p (unitBallDilate (d := d) lam u) (Metric.ball (0 : E) 1) := by
  let hwSmall : MemW1pWitness p u (Metric.ball (0 : E) lam⁻¹) :=
    hw.restrict isOpen_ball (by
      intro x hx
      rw [Metric.mem_ball, dist_zero_right] at hx ⊢
      have hlt : lam⁻¹ < 1 := by
        exact inv_lt_one_of_one_lt₀ hlam
      exact lt_trans hx hlt)
  rw [show DeGiorgi.unitBallDilate (d := d) lam u =
      (fun z ↦ u ((0 : E) + lam⁻¹ • z)) by
    funext z
    rw [unitBallDilate_apply, zero_add]]
  exact MemW1pWitness.rescaleToUnitBall (d := d) (x₀ := (0 : E))
    (R := lam⁻¹) (u := u) (by positivity) hwSmall

lemma one_lt_midpoint_of_one_lt {lam : ℝ} (hlam : 1 < lam) :
    1 < (1 + lam) / 2 := by
  linarith

lemma midpoint_lt_of_one_lt {lam : ℝ} (hlam : 1 < lam) :
    (1 + lam) / 2 < lam := by
  linarith

omit [NeZero d] in
/-- A cutoff equal to `1` on the unit ball and supported strictly inside `B(0, lam)`. -/
theorem exists_unitBallCutoff_inside {lam : ℝ} (hlam : 1 < lam) :
    ∃ η : Cutoff (0 : E) 1 ((1 + lam) / 2),
      tsupport η.toFun ⊆ Metric.ball (0 : E) lam := by
  obtain ⟨η, _⟩ := Cutoff.exists (d := d) (0 : E)
    (r := 1) (R := (1 + lam) / 2) zero_lt_one (one_lt_midpoint_of_one_lt hlam)
  refine ⟨η, ?_⟩
  exact η.support_subset.trans <| Metric.closedBall_subset_ball (midpoint_lt_of_one_lt hlam)

omit [NeZero d] in
private lemma unitBall_rescale_cov_helper {lam : ℝ} (hlam : 0 < lam) (f : E → ℝ) :
    ∫ z in Metric.ball (0 : E) 1, f (lam • z) =
    (lam ^ Module.finrank ℝ E)⁻¹ * ∫ x in Metric.ball (0 : E) lam, f x := by
  open scoped Pointwise in
  have hscale := Measure.setIntegral_comp_smul_of_pos volume f (Metric.ball (0 : E) 1) hlam
  rw [show lam • Metric.ball (0 : E) 1 = Metric.ball (0 : E) lam from by
      rw [smul_unitBall hlam.ne']
      simp [Real.norm_of_nonneg hlam.le]] at hscale
  simpa [smul_eq_mul] using hscale

omit [NeZero d] in
private lemma unitBallDilate_preimage_ball {lam : ℝ} (hlam : 0 < lam) :
    (fun x : E => lam⁻¹ • x) ⁻¹' Metric.ball (0 : E) 1 = Metric.ball (0 : E) lam := by
  ext x
  rw [Metric.mem_ball, dist_zero_right, mem_preimage, Metric.mem_ball, dist_zero_right,
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam.le)]
  constructor
  · intro hx
    simpa using (inv_mul_lt_iff₀ hlam).1 hx
  · intro hx
    have hx' : ‖x‖ < lam * 1 := by simpa using hx
    exact (inv_mul_lt_iff₀ hlam).2 hx'

omit [NeZero d] in
private lemma unitBallDilate_map_measure {lam : ℝ} (hlam : 0 < lam) :
    Measure.map (fun x : E => lam⁻¹ • x) (volume.restrict (Metric.ball (0 : E) lam)) =
      ENNReal.ofReal (|lam⁻¹ ^ Module.finrank ℝ E|⁻¹) •
        (volume.restrict (Metric.ball (0 : E) 1)) := by
  have hmeas : Measurable (fun x : E => lam⁻¹ • x) := measurable_const_smul (lam⁻¹)
  have hrestrict :
      Measure.map (fun x : E => lam⁻¹ • x) (volume.restrict (Metric.ball (0 : E) lam)) =
        (Measure.map (fun x : E => lam⁻¹ • x) volume).restrict (Metric.ball (0 : E) 1) := by
    simpa [unitBallDilate_preimage_ball (d := d) hlam] using
      (Measure.restrict_map (μ := volume) (f := fun x : E => lam⁻¹ • x) hmeas
        (s := Metric.ball (0 : E) 1) measurableSet_ball).symm
  calc
    Measure.map (fun x : E => lam⁻¹ • x) (volume.restrict (Metric.ball (0 : E) lam))
        = (Measure.map (fun x : E => lam⁻¹ • x) volume).restrict (Metric.ball (0 : E) 1) :=
          hrestrict
    _ = (ENNReal.ofReal (|lam⁻¹ ^ Module.finrank ℝ E|⁻¹) • (volume : Measure E)).restrict
          (Metric.ball (0 : E) 1) := by
            have hpow_pos : 0 < lam⁻¹ ^ Module.finrank ℝ E := by
              exact pow_pos (inv_pos.mpr hlam) _
            rw [Measure.map_addHaar_smul volume (inv_ne_zero hlam.ne'),
              abs_of_pos (inv_pos.mpr hpow_pos), abs_of_pos hpow_pos]
    _ = ENNReal.ofReal (|lam⁻¹ ^ Module.finrank ℝ E|⁻¹) •
          (volume.restrict (Metric.ball (0 : E) 1)) := by
            rw [Measure.restrict_smul]

omit [NeZero d] in
private lemma weakPartialDeriv_unitBallDilate_to_ball
    {i : Fin d} {lam : ℝ} {u g : E → ℝ}
    (hlam : 0 < lam)
    (hg_weak : HasWeakPartialDeriv i g u (Metric.ball (0 : E) 1)) :
    HasWeakPartialDeriv i
      (fun x => lam⁻¹ * g (lam⁻¹ • x))
      (fun x => u (lam⁻¹ • x))
      (Metric.ball (0 : E) lam) := by
  intro φ hφ_smooth hφ_supp hφ_sub
  set ψ : E → ℝ := fun z => φ (lam • z)
  have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ := by
    have hψ : ψ = φ ∘ fun z ↦ lam • z := by
      funext z
      rfl
    rw [hψ]
    exact hφ_smooth.comp (contDiff_const_smul lam)
  have hψ_supp : HasCompactSupport ψ := by
    set h : E ≃ₜ E := Homeomorph.smulOfNeZero lam hlam.ne'
    exact (show ψ = φ ∘ h from by
      ext z
      simp [ψ, h, Homeomorph.smulOfNeZero]) ▸ hφ_supp.comp_homeomorph h
  have hψ_tsub : tsupport ψ ⊆ Metric.ball (0 : E) 1 := by
    intro z hz
    have hcont : Continuous (fun z : E => lam • z) := continuous_const_smul lam
    have hz' := hφ_sub ((tsupport_comp_subset_preimage _ hcont) hz)
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hlam.le] at hz'
    rw [Metric.mem_ball, dist_zero_right]
    nlinarith
  have key := hg_weak ψ hψ_smooth hψ_supp hψ_tsub
  set ei := EuclideanSpace.single i (1 : ℝ)
  have hfderiv_rel :
      ∀ z : E, (fderiv ℝ ψ z) ei = lam * (fderiv ℝ φ (lam • z)) ei := by
    intro z
    set S : E → E := fun y => lam • y
    have hS_fd : HasFDerivAt S (lam • ContinuousLinearMap.id ℝ E) z := by
      exact ((hasFDerivAt_id (𝕜 := ℝ) z).const_smul lam).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hφ_at : HasFDerivAt φ (fderiv ℝ φ (lam • z)) (lam • z) :=
      ((hφ_smooth.differentiable (by simp)).differentiableAt (x := lam • z)).hasFDerivAt
    have hcomp := hφ_at.comp z hS_fd
    rw [show ψ = φ ∘ S from rfl, hcomp.fderiv]
    simp [ei, smul_apply, smul_eq_mul]
  set A : ℝ := ∫ x in Metric.ball (0 : E) lam,
      u (lam⁻¹ • x) * (fderiv ℝ φ x) ei
  set B : ℝ := ∫ x in Metric.ball (0 : E) lam,
      g (lam⁻¹ • x) * φ x
  have lhs_eq :
      ∫ z in Metric.ball (0 : E) 1, u z * (fderiv ℝ ψ z) ei =
        lam * ((lam ^ Module.finrank ℝ E)⁻¹ * A) := by
    simp_rw [hfderiv_rel]
    have hmul :
        (fun z : E => u z * (lam * (fderiv ℝ φ (lam • z)) ei)) =
        (fun z : E => lam * (u z * (fderiv ℝ φ (lam • z)) ei)) := by
      funext z
      ring
    rw [hmul, integral_const_mul]
    congr 1
    simpa [A, mul_assoc, smul_smul, inv_mul_cancel₀ hlam.ne'] using
      unitBall_rescale_cov_helper (d := d) hlam
        (fun x => u (lam⁻¹ • x) * (fderiv ℝ φ x) ei)
  have rhs_eq :
      -∫ z in Metric.ball (0 : E) 1, g z * ψ z =
        -((lam ^ Module.finrank ℝ E)⁻¹ * B) := by
    congr 1
    simpa [ψ, B, smul_smul, inv_mul_cancel₀ hlam.ne'] using
      unitBall_rescale_cov_helper (d := d) hlam (fun x => g (lam⁻¹ • x) * φ x)
  rw [lhs_eq, rhs_eq] at key
  have hpow_ne : (lam ^ Module.finrank ℝ E) ≠ 0 := by
    exact pow_ne_zero _ hlam.ne'
  have hpowinv_ne : ((lam ^ Module.finrank ℝ E)⁻¹ : ℝ) ≠ 0 := inv_ne_zero hpow_ne
  have key' : (lam ^ Module.finrank ℝ E)⁻¹ * (lam * A) =
      (lam ^ Module.finrank ℝ E)⁻¹ * (-B) := by
    calc
      (lam ^ Module.finrank ℝ E)⁻¹ * (lam * A)
          = lam * ((lam ^ Module.finrank ℝ E)⁻¹ * A) := by ring
      _ = -((lam ^ Module.finrank ℝ E)⁻¹ * B) := key
      _ = (lam ^ Module.finrank ℝ E)⁻¹ * (-B) := by ring
  have key'' : lam * A = -B := by
    exact mul_left_cancel₀ hpowinv_ne key'
  have hmain : A = -(lam⁻¹ * B) := by
    calc
      A = lam⁻¹ * (lam * A) := by
            field_simp [hlam.ne']
      _ = lam⁻¹ * (-B) := by rw [key'']
      _ = -(lam⁻¹ * B) := by ring
  have hconst : ∫ x in Metric.ball (0 : E) lam, lam⁻¹ * g (lam⁻¹ • x) * φ x =
      lam⁻¹ * B := by
    simp [B, integral_const_mul, mul_assoc]
  calc
    ∫ x in Metric.ball (0 : E) lam, u (lam⁻¹ • x) * (fderiv ℝ φ x) ei = A := by rfl
    _ = -(lam⁻¹ * B) := hmain
    _ = -∫ x in Metric.ball (0 : E) lam, lam⁻¹ * g (lam⁻¹ • x) * φ x := by rw [hconst]

/-- Outward dilation from the unit ball to the larger ball `B(0, lam)`. -/
noncomputable def MemW1pWitness.unitBallDilateLargeBall
    {p : ℝ} (_hp : 1 ≤ p)
    {u : E → ℝ} {lam : ℝ}
    (hlam : 1 < lam)
    (hw : MemW1pWitness (ENNReal.ofReal p) u (Metric.ball (0 : E) 1)) :
    MemW1pWitness (ENNReal.ofReal p) (DeGiorgi.unitBallDilate (d := d) lam u)
      (Metric.ball (0 : E) lam) where
  memLp := by
    let _ := _hp
    let S : E → E := fun x => lam⁻¹ • x
    have hS_emb : MeasurableEmbedding S :=
      (Homeomorph.smulOfNeZero lam⁻¹
        (inv_ne_zero (show lam ≠ 0 from ne_of_gt
        (lt_trans zero_lt_one hlam)))).toMeasurableEquiv.measurableEmbedding
    have hmap := unitBallDilate_map_measure (d := d) (show 0 < lam from lt_trans zero_lt_one hlam)
    have hu_map :
        MemLp u (ENNReal.ofReal p)
          (Measure.map S (volume.restrict (Metric.ball (0 : E) lam))) := by
      rw [hmap]
      exact hw.memLp.smul_measure ENNReal.ofReal_ne_top
    unfold DeGiorgi.unitBallDilate
    exact MemLp.ae_eq (Filter.Eventually.of_forall fun _ ↦ rfl)
      ((hS_emb.memLp_map_measure_iff).1 hu_map)
  weakGrad := fun x => lam⁻¹ • hw.weakGrad (lam⁻¹ • x)
  weakGrad_component_memLp := by
    intro i
    let S : E → E := fun x => lam⁻¹ • x
    have hS_emb : MeasurableEmbedding S :=
      (Homeomorph.smulOfNeZero lam⁻¹
        (inv_ne_zero (show lam ≠ 0 from ne_of_gt
        (lt_trans zero_lt_one hlam)))).toMeasurableEquiv.measurableEmbedding
    have hmap := unitBallDilate_map_measure (d := d) (show 0 < lam from lt_trans zero_lt_one hlam)
    have hgi_map :
        MemLp (fun x => lam⁻¹ * hw.weakGrad x i) (ENNReal.ofReal p)
          (Measure.map S (volume.restrict (Metric.ball (0 : E) lam))) := by
      rw [hmap]
      exact ((hw.weakGrad_component_memLp i).const_mul lam⁻¹).smul_measure ENNReal.ofReal_ne_top
    exact MemLp.ae_eq (Filter.Eventually.of_forall fun _ ↦ rfl)
      ((hS_emb.memLp_map_measure_iff).1 hgi_map)
  isWeakGrad := by
    intro i
    unfold DeGiorgi.unitBallDilate
    change HasWeakPartialDeriv i
      (fun x ↦ lam⁻¹ * hw.weakGrad (lam⁻¹ • x) i)
      (fun x ↦ u (lam⁻¹ • x)) (Metric.ball (0 : E) lam)
    exact weakPartialDeriv_unitBallDilate_to_ball (d := d)
      (i := i) (lam := lam) (u := u) (g := fun x ↦ hw.weakGrad x i)
      (show 0 < lam from lt_trans zero_lt_one hlam) (hw.isWeakGrad i)

end DeGiorgi
end
end
-- ====== end DifferentialGeometry/External/DeGiorgi/UnitBallApproximationCore/Dilation.lean ======

-- ====== begin DifferentialGeometry/External/DeGiorgi/UnitBallApproximationCore/Approximation.lean ======
section


/-!
# Chapter 02: Unit-Ball Approximation Package

This module proves the quantitative approximation results on the unit ball.
-/

noncomputable section

open MeasureTheory Metric Filter Topology
open scoped ENNReal

namespace DeGiorgi

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
private theorem eLpNorm_unitBallDilate_le_global
    {p : ℝ} (hp : 1 ≤ p) {f : E → ℝ} {lam : ℝ}
    (hlam : 1 < lam)
    (hf : MemLp f (ENNReal.ofReal p) volume) :
    eLpNorm (fun x => DeGiorgi.unitBallDilate (d := d) lam f x)
      (ENNReal.ofReal p) (volume.restrict (Metric.ball (0 : E) 1)) ≤
      ENNReal.ofReal (lam ^ ((d : ℝ) / p)) * eLpNorm f (ENNReal.ofReal p) volume := by
  let Bsmall : Set E := Metric.ball (0 : E) lam⁻¹
  have hlam_pos : 0 < lam := lt_trans zero_lt_one hlam
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp_ne_zero : ENNReal.ofReal p ≠ 0 := by
    exact ne_of_gt (ENNReal.ofReal_pos.mpr hp_pos)
  have hp_ne_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hsmall_sub : Bsmall ⊆ Metric.ball (0 : E) 1 := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx ⊢
    exact lt_trans hx (inv_lt_one_of_one_lt₀ hlam)
  have hf_small : MemLp f (ENNReal.ofReal p) (volume.restrict Bsmall) := by
    exact hf.restrict Bsmall
  have hrescale :=
    eLpNorm_rescale_to_unitBall
      (d := d) (p := ENNReal.ofReal p) (x₀ := (0 : E))
      (R := lam⁻¹) (f := f) (inv_pos.mpr hlam_pos) hp_ne_zero hp_ne_top
  have hmono :
      eLpNorm f (ENNReal.ofReal p) (volume.restrict Bsmall) ≤
        eLpNorm f (ENNReal.ofReal p) volume := by
    exact eLpNorm_mono_measure f Measure.restrict_le_self
  calc
    eLpNorm (fun x => DeGiorgi.unitBallDilate (d := d) lam f x)
      (ENNReal.ofReal p) (volume.restrict (Metric.ball (0 : E) 1))
        = ENNReal.ofReal ((lam⁻¹)⁻¹ ^ ((d : ℝ) / (ENNReal.ofReal p).toReal)) *
            eLpNorm f (ENNReal.ofReal p) (volume.restrict Bsmall) := by
              simpa [DeGiorgi.unitBallDilate, Bsmall] using hrescale
    _ = ENNReal.ofReal (lam ^ ((d : ℝ) / p)) *
          eLpNorm f (ENNReal.ofReal p) (volume.restrict Bsmall) := by
            congr 1
            rw [ENNReal.toReal_ofReal (le_of_lt hp_pos), inv_inv]
    _ ≤ ENNReal.ofReal (lam ^ ((d : ℝ) / p)) * eLpNorm f (ENNReal.ofReal p) volume := by
          gcongr

omit [NeZero d] in
private theorem exists_unitBallDilate_close_of_continuous
    {p : ℝ} (hp : 1 ≤ p) {g : E → ℝ} (hg_cont : Continuous g)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ lam : ℝ,
      1 < lam ∧ lam < 2 ∧
      eLpNorm (fun x => DeGiorgi.unitBallDilate (d := d) lam g x - g x)
        (ENNReal.ofReal p) (volume.restrict (Metric.ball (0 : E) 1)) < ENNReal.ofReal ε := by
  let B : Set E := Metric.ball (0 : E) 1
  let μB : Measure E := volume.restrict B
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp_ne_zero : ENNReal.ofReal p ≠ 0 := by
    exact ne_of_gt (ENNReal.ofReal_pos.mpr hp_pos)
  have hp_ne_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  let K : ℝ := (eLpNorm (fun _ : E => (1 : ℝ)) (ENNReal.ofReal p) μB).toReal
  let η : ℝ := ε / (2 * (K + 1))
  have hη_pos : 0 < η := by
    dsimp [η, K]
    positivity
  have hK_ne_top : eLpNorm (fun _ : E => (1 : ℝ)) (ENNReal.ofReal p) μB ≠ ⊤ := by
    have hμB_lt_top : μB Set.univ < ⊤ := by
      simpa [μB, B] using measure_ball_lt_top
    exact ((eLpNorm_const_lt_top_iff (μ := μB) (p := ENNReal.ofReal p) (c := (1 : ℝ))
      hp_ne_zero hp_ne_top).2 (Or.inr hμB_lt_top)).ne
  have hconst_eq :
      eLpNorm (fun _ : E => η) (ENNReal.ofReal p) μB =
        ENNReal.ofReal (η * K) := by
    rw [show (fun _ : E => η) = η • (fun _ : E => (1 : ℝ)) by
          ext x; simp, eLpNorm_const_smul]
    rw [show eLpNorm (fun _ : E => (1 : ℝ)) (ENNReal.ofReal p) μB = ENNReal.ofReal K by
          exact (ENNReal.ofReal_toReal hK_ne_top).symm]
    rw [ENNReal.ofReal_mul (le_of_lt hη_pos)]
    simp [Real.enorm_eq_ofReal, hη_pos.le]
  have hconst_lt :
      eLpNorm (fun _ : E => η) (ENNReal.ofReal p) μB < ENNReal.ofReal ε := by
    rw [hconst_eq]
    refine (ENNReal.ofReal_lt_ofReal_iff hε).2 ?_
    have hKnonneg : 0 ≤ K := by
      dsimp [K]
      positivity
    have hden_pos : 0 < 2 * (K + 1) := by positivity
    have hfrac : K / (2 * (K + 1)) < (1 : ℝ) := by
      have hden_ne : 2 * (K + 1) ≠ 0 := by linarith
      have hlt : K < 2 * (K + 1) := by nlinarith
      have : K / (2 * (K + 1)) - 1 < 0 := by
        field_simp [hden_ne]
        nlinarith
      linarith
    calc
      η * K = ε * (K / (2 * (K + 1))) := by
        dsimp [η]
        field_simp [hden_pos.ne']
      _ < ε * 1 := by
        gcongr
      _ = ε := by ring
  have huc :
      UniformContinuousOn g (Metric.closedBall (0 : E) 1) :=
    (isCompact_closedBall (0 : E) 1).uniformContinuousOn_of_continuous hg_cont.continuousOn
  rcases Metric.uniformContinuousOn_iff.mp huc η hη_pos with ⟨δ, hδ_pos, hδ⟩
  let lam : ℝ := 1 + min (δ / 2) (1 / 2 : ℝ)
  have hlam_gt_one : 1 < lam := by
    dsimp [lam]
    have hmin_pos : 0 < min (δ / 2) (1 / 2 : ℝ) := by
      positivity
    linarith
  have hlam_lt_two : lam < 2 := by
    dsimp [lam]
    have hmin_le : min (δ / 2) (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) := min_le_right _ _
    linarith
  have hlam_sub_lt : lam - 1 < δ := by
    dsimp [lam]
    have hmin_le : min (δ / 2) (1 / 2 : ℝ) ≤ δ / 2 := min_le_left _ _
    have hhalf_lt : δ / 2 < δ := by linarith
    linarith
  have hlam_inv_sub_lt : |lam⁻¹ - 1| < δ := by
    have hlam_pos : 0 < lam := lt_trans zero_lt_one hlam_gt_one
    have habs :
        |lam⁻¹ - 1| = 1 - lam⁻¹ := by
      have hinv_lt : lam⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlam_gt_one
      have hnonpos : lam⁻¹ - 1 ≤ 0 := by linarith
      rw [abs_of_nonpos hnonpos]
      ring
    rw [habs]
    calc
      1 - lam⁻¹ = (lam - 1) / lam := by
        field_simp [ne_of_gt hlam_pos]
      _ ≤ lam - 1 := by
        have hsub_nonneg : 0 ≤ lam - 1 := sub_nonneg.mpr hlam_gt_one.le
        exact div_le_self hsub_nonneg hlam_gt_one.le
      _ < δ := hlam_sub_lt
  have hpoint :
      ∀ x ∈ B,
        ‖DeGiorgi.unitBallDilate (d := d) lam g x - g x‖ ≤ η := by
    intro x hx
    have hx_norm : ‖x‖ < 1 := by
      simpa [B, Metric.mem_ball, dist_zero_right] using hx
    have hx_closed : x ∈ Metric.closedBall (0 : E) 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using le_of_lt hx_norm
    have hx_dil : lam⁻¹ • x ∈ Metric.ball (0 : E) 1 :=
      smul_inv_mem_unitBall (d := d) hlam_gt_one hx
    have hx_dil_closed : lam⁻¹ • x ∈ Metric.closedBall (0 : E) 1 := by
      have hx_dil_norm : ‖lam⁻¹ • x‖ < 1 := by
        simpa [Metric.mem_ball, dist_zero_right] using hx_dil
      simpa [Metric.mem_closedBall, dist_zero_right] using le_of_lt hx_dil_norm
    have hdist : dist (lam⁻¹ • x) x < δ := by
      rw [dist_eq_norm]
      have hvec : lam⁻¹ • x - x = (lam⁻¹ - 1) • x := by
        simpa [one_smul] using (sub_smul (lam⁻¹) (1 : ℝ) x).symm
      rw [hvec, norm_smul]
      calc
        |lam⁻¹ - 1| * ‖x‖ < |lam⁻¹ - 1| * 1 := by
          have habs_pos : 0 < |lam⁻¹ - 1| := by
            refine abs_pos.mpr ?_
            exact sub_ne_zero.mpr (ne_of_lt (inv_lt_one_of_one_lt₀ hlam_gt_one))
          gcongr
        _ = |lam⁻¹ - 1| := by ring
        _ < δ := hlam_inv_sub_lt
    have hdist_g : dist (g (lam⁻¹ • x)) (g x) < η := hδ _ hx_dil_closed _ hx_closed hdist
    simpa [DeGiorgi.unitBallDilate, Real.dist_eq, Real.norm_eq_abs, abs_sub_comm] using hdist_g.le
  have hbound_ae :
      ∀ᵐ x ∂μB,
        ‖DeGiorgi.unitBallDilate (d := d) lam g x - g x‖ ≤ η := by
    refine ae_restrict_of_forall_mem measurableSet_ball ?_
    intro x hx
    simpa [B] using hpoint x hx
  have hnorm_le :
      eLpNorm (fun x => DeGiorgi.unitBallDilate (d := d) lam g x - g x)
        (ENNReal.ofReal p) μB ≤
        eLpNorm (fun _ : E => η) (ENNReal.ofReal p) μB := by
    exact eLpNorm_mono_ae_real
      ((hg_cont.comp (continuous_const_smul lam⁻¹)).sub hg_cont).aestronglyMeasurable hbound_ae
  refine ⟨lam, hlam_gt_one, hlam_lt_two, ?_⟩
  exact lt_of_le_of_lt hnorm_le hconst_lt

omit [NeZero d] in
private theorem exists_unitBallDilate_close_of_memLp
    {p : ℝ} (hp : 1 ≤ p) {f : E → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (Metric.ball (0 : E) 1)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ lam : ℝ,
      1 < lam ∧ lam < 2 ∧
      eLpNorm (fun x => DeGiorgi.unitBallDilate (d := d) lam f x - f x)
        (ENNReal.ofReal p) (volume.restrict (Metric.ball (0 : E) 1)) < ENNReal.ofReal ε := by
  let B : Set E := Metric.ball (0 : E) 1
  let μB : Measure E := volume.restrict B
  let q : ℝ≥0∞ := ENNReal.ofReal p
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hq_ge_one : 1 ≤ q := by
    simpa [q] using (ENNReal.ofReal_le_ofReal hp)
  have hq_ne_top : q ≠ ⊤ := by
    simp [q]
  let C : ℝ := 2 ^ ((d : ℝ) / p)
  let δr : ℝ := ε / (4 * (C + 1))
  have hC_nonneg : 0 ≤ C := by
    dsimp [C]
    positivity
  have hδr_pos : 0 < δr := by
    dsimp [δr, C]
    positivity
  let f0 : E → ℝ := B.indicator f
  have hf0 : MemLp f0 q volume := by
    exact
      (MeasureTheory.memLp_indicator_iff_restrict
        (μ := volume) (s := B) (f := f) (p := q) measurableSet_ball.nullMeasurableSet).2 hf
  obtain ⟨g, hg_cont, hg_supp, hfg⟩ :=
    Lp_approx_by_continuous_compactly_supported
      (p := q) hq_ge_one hq_ne_top hf0 (δ := ENNReal.ofReal δr)
      (ENNReal.ofReal_pos.mpr hδr_pos)
  have hg_mem : MemLp g q volume := hg_cont.memLp_of_hasCompactSupport hg_supp
  have hfg_mem : MemLp (fun x => f0 x - g x) q volume := hf0.sub hg_mem
  have hε_half_pos : 0 < ε / 2 := by positivity
  rcases exists_unitBallDilate_close_of_continuous
      (d := d) (p := p) hp hg_cont (ε := ε / 2) hε_half_pos with
    ⟨lam, hlam_gt_one, hlam_lt_two, hmid⟩
  have hlam_pos : 0 < lam := lt_trans zero_lt_one hlam_gt_one
  have hpow_le : lam ^ ((d : ℝ) / p) ≤ C := by
    dsimp [C]
    exact Real.rpow_le_rpow (le_of_lt hlam_pos) (by linarith) (by positivity)
  have hfactor_le :
      ENNReal.ofReal (lam ^ ((d : ℝ) / p)) ≤ ENNReal.ofReal C := by
    exact ENNReal.ofReal_le_ofReal hpow_le
  let a0 : E → ℝ := fun x => DeGiorgi.unitBallDilate (d := d) lam (fun y => f0 y - g y) x
  let b : E → ℝ := fun x => DeGiorgi.unitBallDilate (d := d) lam g x - g x
  let c : E → ℝ := fun x => g x - f x
  have ha0_aesm : AEStronglyMeasurable a0 μB := by
    dsimp [a0, DeGiorgi.unitBallDilate]
    have hqmp :
        MeasureTheory.Measure.QuasiMeasurePreserving (fun x : E => lam⁻¹ • x) μB volume := by
      exact
        (MeasureTheory.Measure.quasiMeasurePreserving_smul (μ := volume) (r := lam⁻¹)
          (inv_ne_zero (ne_of_gt hlam_pos))).mono_left
          Measure.restrict_le_self.absolutelyContinuous
    exact (hfg_mem.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp).congr
      (Filter.Eventually.of_forall fun _ => rfl)
  have hb_aesm : AEStronglyMeasurable b μB := by
    dsimp [b, DeGiorgi.unitBallDilate]
    have hdil_cont : Continuous (fun x : E => g (lam⁻¹ • x)) := by
      exact (hg_cont.comp (by fun_prop)).congr fun _ => rfl
    exact hdil_cont.aestronglyMeasurable.sub hg_cont.aestronglyMeasurable
  have hc_aesm : AEStronglyMeasurable c μB := by
    dsimp [c]
    exact hg_cont.aestronglyMeasurable.sub hf.aestronglyMeasurable
  have hsum_ae :
      (fun x => DeGiorgi.unitBallDilate (d := d) lam f x - f x) =ᵐ[μB]
        (fun x => a0 x + (b x + c x)) := by
    refine ae_restrict_of_forall_mem measurableSet_ball ?_
    intro x hx
    have hx_dil : lam⁻¹ • x ∈ B := smul_inv_mem_unitBall (d := d) hlam_gt_one hx
    have hf0_dil : f0 (lam⁻¹ • x) = f (lam⁻¹ • x) := by
      simp [f0, B, hx_dil]
    change f (lam⁻¹ • x) - f x =
      (f0 (lam⁻¹ • x) - g (lam⁻¹ • x)) + (g (lam⁻¹ • x) - g x + (g x - f x))
    rw [hf0_dil]
    ring
  have htotal_le :
      eLpNorm (fun x => DeGiorgi.unitBallDilate (d := d) lam f x - f x) q μB ≤
        eLpNorm a0 q μB + (eLpNorm b q μB + eLpNorm c q μB) := by
    rw [eLpNorm_congr_ae hsum_ae]
    have hbc_aesm : AEStronglyMeasurable (fun x => b x + c x) μB := hb_aesm.add hc_aesm
    calc
      eLpNorm (fun x => a0 x + (b x + c x)) q μB ≤
          eLpNorm a0 q μB + eLpNorm (fun x => b x + c x) q μB := by
            exact eLpNorm_add_le hq_ge_one
      _ ≤ eLpNorm a0 q μB + (eLpNorm b q μB + eLpNorm c q μB) := by
            gcongr
            exact eLpNorm_add_le hq_ge_one
  have hfirst_le :
      eLpNorm a0 q μB ≤ ENNReal.ofReal (C * δr) := by
    calc
      eLpNorm a0 q μB
          ≤ ENNReal.ofReal (lam ^ ((d : ℝ) / p)) *
              eLpNorm (fun x => f0 x - g x) q volume := by
                simpa [a0, q] using
                  eLpNorm_unitBallDilate_le_global (d := d) (p := p) hp hlam_gt_one hfg_mem
      _ ≤ ENNReal.ofReal C * eLpNorm (fun x => f0 x - g x) q volume := by
            gcongr
      _ ≤ ENNReal.ofReal C * ENNReal.ofReal δr := by
            gcongr
            exact le_of_lt hfg
      _ = ENNReal.ofReal (C * δr) := by
            rw [ENNReal.ofReal_mul hC_nonneg]
  have hthird_le :
      eLpNorm c q μB ≤ ENNReal.ofReal δr := by
    have hEqAe :
        c =ᵐ[μB] (fun x => g x - f0 x) := by
      refine ae_restrict_of_forall_mem measurableSet_ball ?_
      intro x hx
      simp [c, f0, B, hx]
    calc
      eLpNorm c q μB = eLpNorm (fun x => g x - f0 x) q μB := eLpNorm_congr_ae hEqAe
      _ = eLpNorm (fun x => f0 x - g x) q μB := by
            exact eLpNorm_sub_comm g f0 q μB
      _ ≤ eLpNorm (fun x => f0 x - g x) q volume := by
            exact eLpNorm_mono_measure _ Measure.restrict_le_self
      _ ≤ ENNReal.ofReal δr := le_of_lt hfg
  refine ⟨lam, hlam_gt_one, hlam_lt_two, ?_⟩
  calc
    eLpNorm (fun x => DeGiorgi.unitBallDilate (d := d) lam f x - f x) q μB
        ≤ ENNReal.ofReal (C * δr) +
            (eLpNorm b q μB + ENNReal.ofReal δr) := by
              exact htotal_le.trans (by gcongr)
    _ < ENNReal.ofReal (C * δr) +
          (ENNReal.ofReal (ε / 2) + ENNReal.ofReal δr) := by
            have hinner :
                eLpNorm b q μB + ENNReal.ofReal δr <
                  ENNReal.ofReal (ε / 2) + ENNReal.ofReal δr := by
              exact ENNReal.add_lt_add_right ENNReal.ofReal_ne_top hmid
            exact ENNReal.add_lt_add_left ENNReal.ofReal_ne_top hinner
    _ = ENNReal.ofReal (C * δr + (ε / 2 + δr)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ < ENNReal.ofReal ε := by
          refine (ENNReal.ofReal_lt_ofReal_iff hε).2 ?_
          have hC1_pos : 0 < C + 1 := by positivity
          calc
            C * δr + (ε / 2 + δr) = (C + 1) * δr + ε / 2 := by ring
            _ = ε / 4 + ε / 2 := by
                  dsimp [δr]
                  field_simp [hC1_pos.ne']
            _ < ε := by nlinarith

omit [NeZero d] in
private theorem exists_delta_unitBallDilate_close_of_continuous
    {p : ℝ} (hp : 1 ≤ p) {g : E → ℝ} (hg_cont : Continuous g)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ ⦃lam : ℝ⦄, 1 < lam → lam < 1 + δ →
        eLpNorm (fun x => DeGiorgi.unitBallDilate (d := d) lam g x - g x)
          (ENNReal.ofReal p) (volume.restrict (Metric.ball (0 : E) 1)) < ENNReal.ofReal ε := by
  let B : Set E := Metric.ball (0 : E) 1
  let μB : Measure E := volume.restrict B
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp_ne_zero : ENNReal.ofReal p ≠ 0 := by
    exact ne_of_gt (ENNReal.ofReal_pos.mpr hp_pos)
  have hp_ne_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  let K : ℝ := (eLpNorm (fun _ : E => (1 : ℝ)) (ENNReal.ofReal p) μB).toReal
  let η : ℝ := ε / (2 * (K + 1))
  have hη_pos : 0 < η := by
    dsimp [η, K]
    positivity
  have hK_ne_top : eLpNorm (fun _ : E => (1 : ℝ)) (ENNReal.ofReal p) μB ≠ ⊤ := by
    have hμB_lt_top : μB Set.univ < ⊤ := by
      simpa [μB, B] using measure_ball_lt_top
    exact ((eLpNorm_const_lt_top_iff (μ := μB) (p := ENNReal.ofReal p) (c := (1 : ℝ))
      hp_ne_zero hp_ne_top).2 (Or.inr hμB_lt_top)).ne
  have hconst_eq :
      eLpNorm (fun _ : E => η) (ENNReal.ofReal p) μB =
        ENNReal.ofReal (η * K) := by
    rw [show (fun _ : E => η) = η • (fun _ : E => (1 : ℝ)) by
          ext x; simp, eLpNorm_const_smul]
    rw [show eLpNorm (fun _ : E => (1 : ℝ)) (ENNReal.ofReal p) μB = ENNReal.ofReal K by
          exact (ENNReal.ofReal_toReal hK_ne_top).symm]
    rw [ENNReal.ofReal_mul (le_of_lt hη_pos)]
    simp [Real.enorm_eq_ofReal, hη_pos.le]
  have hconst_lt :
      eLpNorm (fun _ : E => η) (ENNReal.ofReal p) μB < ENNReal.ofReal ε := by
    rw [hconst_eq]
    refine (ENNReal.ofReal_lt_ofReal_iff hε).2 ?_
    have hden_pos : 0 < 2 * (K + 1) := by
      dsimp [K]
      positivity
    have hC1_pos : 0 < K + 1 := by
      dsimp [K]
      positivity
    calc
      η * K = ε * (K / (2 * (K + 1))) := by
        dsimp [η]
        field_simp [hden_pos.ne']
      _ < ε * 1 := by
        gcongr
        have : K / (2 * (K + 1)) < (1 : ℝ) := by
          have hden_ne : 2 * (K + 1) ≠ 0 := by linarith
          have : K / (2 * (K + 1)) - 1 < 0 := by
            field_simp [hden_ne]
            nlinarith
          linarith
        exact this
      _ = ε := by ring
  have huc :
      UniformContinuousOn g (Metric.closedBall (0 : E) 1) :=
    (isCompact_closedBall (0 : E) 1).uniformContinuousOn_of_continuous hg_cont.continuousOn
  rcases Metric.uniformContinuousOn_iff.mp huc η hη_pos with ⟨ρ, hρ_pos, hρ⟩
  let δ : ℝ := min (ρ / 2) (1 / 2 : ℝ)
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    positivity
  refine ⟨δ, hδ_pos, ?_⟩
  intro lam hlam_gt_one hlam_lt
  have hlam_pos : 0 < lam := lt_trans zero_lt_one hlam_gt_one
  have hlam_lt_two : lam < 2 := by
    have hδ_le_half : δ ≤ (1 / 2 : ℝ) := by
      dsimp [δ]
      exact min_le_right _ _
    linarith
  have hlam_sub_lt : lam - 1 < ρ := by
    have hlam_sub_lt_delta : lam - 1 < δ := by linarith
    have hδ_le : δ ≤ ρ / 2 := by
      dsimp [δ]
      exact min_le_left _ _
    have hhalf_lt : ρ / 2 < ρ := by linarith
    exact lt_trans (lt_of_lt_of_le hlam_sub_lt_delta hδ_le) hhalf_lt
  have hlam_inv_sub_lt : |lam⁻¹ - 1| < ρ := by
    have habs :
        |lam⁻¹ - 1| = 1 - lam⁻¹ := by
      have hnonpos : lam⁻¹ - 1 ≤ 0 := by
        have hinv_lt : lam⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlam_gt_one
        linarith
      rw [abs_of_nonpos hnonpos]
      ring
    rw [habs]
    calc
      1 - lam⁻¹ = (lam - 1) / lam := by
        field_simp [ne_of_gt hlam_pos]
      _ ≤ lam - 1 := by
        have hsub_nonneg : 0 ≤ lam - 1 := sub_nonneg.mpr hlam_gt_one.le
        exact div_le_self hsub_nonneg hlam_gt_one.le
      _ < ρ := hlam_sub_lt
  have hpoint :
      ∀ x ∈ B,
        ‖DeGiorgi.unitBallDilate (d := d) lam g x - g x‖ ≤ η := by
    intro x hx
    have hx_norm : ‖x‖ < 1 := by
      simpa [B, Metric.mem_ball, dist_zero_right] using hx
    have hx_closed : x ∈ Metric.closedBall (0 : E) 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using le_of_lt hx_norm
    have hx_dil : lam⁻¹ • x ∈ Metric.ball (0 : E) 1 :=
      smul_inv_mem_unitBall (d := d) hlam_gt_one hx
    have hx_dil_closed : lam⁻¹ • x ∈ Metric.closedBall (0 : E) 1 := by
      have hx_dil_norm : ‖lam⁻¹ • x‖ < 1 := by
        simpa [Metric.mem_ball, dist_zero_right] using hx_dil
      simpa [Metric.mem_closedBall, dist_zero_right] using le_of_lt hx_dil_norm
    have hdist : dist (lam⁻¹ • x) x < ρ := by
      rw [dist_eq_norm]
      have hvec : lam⁻¹ • x - x = (lam⁻¹ - 1) • x := by
        simpa [one_smul] using (sub_smul (lam⁻¹) (1 : ℝ) x).symm
      rw [hvec, norm_smul]
      calc
        |lam⁻¹ - 1| * ‖x‖ < |lam⁻¹ - 1| * 1 := by
          have habs_pos : 0 < |lam⁻¹ - 1| := by
            refine abs_pos.mpr ?_
            exact sub_ne_zero.mpr (ne_of_lt (inv_lt_one_of_one_lt₀ hlam_gt_one))
          gcongr
        _ = |lam⁻¹ - 1| := by ring
        _ < ρ := hlam_inv_sub_lt
    have hdist_g : dist (g (lam⁻¹ • x)) (g x) < η := hρ _ hx_dil_closed _ hx_closed hdist
    simpa [DeGiorgi.unitBallDilate, Real.dist_eq, Real.norm_eq_abs, abs_sub_comm] using hdist_g.le
  have hbound_ae :
      ∀ᵐ x ∂μB,
        ‖DeGiorgi.unitBallDilate (d := d) lam g x - g x‖ ≤ η := by
    refine ae_restrict_of_forall_mem measurableSet_ball ?_
    intro x hx
    simpa [B] using hpoint x hx
  have hnorm_le :
      eLpNorm (fun x => DeGiorgi.unitBallDilate (d := d) lam g x - g x)
        (ENNReal.ofReal p) μB ≤
        eLpNorm (fun _ : E => η) (ENNReal.ofReal p) μB := by
    exact eLpNorm_mono_ae_real
      ((hg_cont.comp (continuous_const_smul lam⁻¹)).sub hg_cont).aestronglyMeasurable hbound_ae
  exact lt_of_le_of_lt hnorm_le hconst_lt

omit [NeZero d] in
private theorem exists_delta_unitBallDilate_close_of_memLp
    {p : ℝ} (hp : 1 ≤ p) {f : E → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (Metric.ball (0 : E) 1)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ ⦃lam : ℝ⦄, 1 < lam → lam < 1 + δ →
        eLpNorm (fun x => DeGiorgi.unitBallDilate (d := d) lam f x - f x)
          (ENNReal.ofReal p) (volume.restrict (Metric.ball (0 : E) 1)) < ENNReal.ofReal ε := by
  let B : Set E := Metric.ball (0 : E) 1
  let μB : Measure E := volume.restrict B
  let q : ℝ≥0∞ := ENNReal.ofReal p
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hq_ge_one : 1 ≤ q := by
    simpa [q] using (ENNReal.ofReal_le_ofReal hp)
  have hq_ne_top : q ≠ ⊤ := by
    simp [q]
  let C : ℝ := 2 ^ ((d : ℝ) / p)
  let δr : ℝ := ε / (4 * (C + 1))
  have hC_nonneg : 0 ≤ C := by
    dsimp [C]
    positivity
  have hδr_pos : 0 < δr := by
    dsimp [δr, C]
    positivity
  let f0 : E → ℝ := B.indicator f
  have hf0 : MemLp f0 q volume := by
    exact
      (MeasureTheory.memLp_indicator_iff_restrict
        (μ := volume) (s := B) (f := f) (p := q) measurableSet_ball.nullMeasurableSet).2 hf
  obtain ⟨g, hg_cont, hg_supp, hfg⟩ :=
    Lp_approx_by_continuous_compactly_supported
      (p := q) hq_ge_one hq_ne_top hf0 (δ := ENNReal.ofReal δr)
      (ENNReal.ofReal_pos.mpr hδr_pos)
  have hg_mem : MemLp g q volume := hg_cont.memLp_of_hasCompactSupport hg_supp
  have hfg_mem : MemLp (fun x => f0 x - g x) q volume := hf0.sub hg_mem
  have hε_half_pos : 0 < ε / 2 := by positivity
  obtain ⟨δ0, hδ0_pos, hcont0⟩ :=
    exists_delta_unitBallDilate_close_of_continuous
      (d := d) (p := p) hp hg_cont (ε := ε / 2) hε_half_pos
  let δ : ℝ := min δ0 (1 / 2 : ℝ)
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    positivity
  refine ⟨δ, hδ_pos, ?_⟩
  intro lam hlam_gt_one hlam_lt
  have hlam_lt_δ0 : lam < 1 + δ0 := by
    have hδ_le : δ ≤ δ0 := by
      dsimp [δ]
      exact min_le_left _ _
    linarith
  have hmid :
      eLpNorm (fun x => DeGiorgi.unitBallDilate (d := d) lam g x - g x)
        (ENNReal.ofReal p) μB < ENNReal.ofReal (ε / 2) :=
    hcont0 hlam_gt_one hlam_lt_δ0
  have hlam_pos : 0 < lam := lt_trans zero_lt_one hlam_gt_one
  have hlam_lt_two : lam < 2 := by
    have hδ_le_half : δ ≤ (1 / 2 : ℝ) := by
      dsimp [δ]
      exact min_le_right _ _
    linarith
  have hpow_le : lam ^ ((d : ℝ) / p) ≤ C := by
    dsimp [C]
    exact Real.rpow_le_rpow (le_of_lt hlam_pos) (by linarith) (by positivity)
  have hfactor_le :
      ENNReal.ofReal (lam ^ ((d : ℝ) / p)) ≤ ENNReal.ofReal C := by
    exact ENNReal.ofReal_le_ofReal hpow_le
  let a0 : E → ℝ := fun x => DeGiorgi.unitBallDilate (d := d) lam (fun y => f0 y - g y) x
  let b : E → ℝ := fun x => DeGiorgi.unitBallDilate (d := d) lam g x - g x
  let c : E → ℝ := fun x => g x - f x
  have ha0_aesm : AEStronglyMeasurable a0 μB := by
    dsimp [a0, DeGiorgi.unitBallDilate]
    have hqmp :
        MeasureTheory.Measure.QuasiMeasurePreserving (fun x : E => lam⁻¹ • x) μB volume := by
      exact
        (MeasureTheory.Measure.quasiMeasurePreserving_smul (μ := volume) (r := lam⁻¹)
          (inv_ne_zero (ne_of_gt hlam_pos))).mono_left
          Measure.restrict_le_self.absolutelyContinuous
    exact (hfg_mem.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp).congr
      (Filter.Eventually.of_forall fun _ => rfl)
  have hb_aesm : AEStronglyMeasurable b μB := by
    dsimp [b, DeGiorgi.unitBallDilate]
    have hdil_cont : Continuous (fun x : E => g (lam⁻¹ • x)) := by
      exact (hg_cont.comp (by fun_prop)).congr fun _ => rfl
    exact hdil_cont.aestronglyMeasurable.sub hg_cont.aestronglyMeasurable
  have hc_aesm : AEStronglyMeasurable c μB := by
    dsimp [c]
    exact hg_cont.aestronglyMeasurable.sub hf.aestronglyMeasurable
  have hsum_ae :
      (fun x => DeGiorgi.unitBallDilate (d := d) lam f x - f x) =ᵐ[μB]
        (fun x => a0 x + (b x + c x)) := by
    refine ae_restrict_of_forall_mem measurableSet_ball ?_
    intro x hx
    have hx_dil : lam⁻¹ • x ∈ B := smul_inv_mem_unitBall (d := d) hlam_gt_one hx
    have hf0_dil : f0 (lam⁻¹ • x) = f (lam⁻¹ • x) := by
      simp [f0, B, hx_dil]
    change f (lam⁻¹ • x) - f x =
      (f0 (lam⁻¹ • x) - g (lam⁻¹ • x)) + (g (lam⁻¹ • x) - g x + (g x - f x))
    rw [hf0_dil]
    ring
  have htotal_le :
      eLpNorm (fun x => DeGiorgi.unitBallDilate (d := d) lam f x - f x) q μB ≤
        eLpNorm a0 q μB + (eLpNorm b q μB + eLpNorm c q μB) := by
    rw [eLpNorm_congr_ae hsum_ae]
    have hbc_aesm : AEStronglyMeasurable (fun x => b x + c x) μB := hb_aesm.add hc_aesm
    calc
      eLpNorm (fun x => a0 x + (b x + c x)) q μB ≤
          eLpNorm a0 q μB + eLpNorm (fun x => b x + c x) q μB := by
            exact eLpNorm_add_le hq_ge_one
      _ ≤ eLpNorm a0 q μB + (eLpNorm b q μB + eLpNorm c q μB) := by
            gcongr
            exact eLpNorm_add_le hq_ge_one
  have hfirst_le :
      eLpNorm a0 q μB ≤ ENNReal.ofReal (C * δr) := by
    calc
      eLpNorm a0 q μB
          ≤ ENNReal.ofReal (lam ^ ((d : ℝ) / p)) *
              eLpNorm (fun x => f0 x - g x) q volume := by
                simpa [a0, q] using
                  eLpNorm_unitBallDilate_le_global (d := d) (p := p) hp hlam_gt_one hfg_mem
      _ ≤ ENNReal.ofReal C * eLpNorm (fun x => f0 x - g x) q volume := by
            gcongr
      _ ≤ ENNReal.ofReal C * ENNReal.ofReal δr := by
            gcongr
            exact le_of_lt hfg
      _ = ENNReal.ofReal (C * δr) := by
            rw [ENNReal.ofReal_mul hC_nonneg]
  have hthird_le :
      eLpNorm c q μB ≤ ENNReal.ofReal δr := by
    have hEqAe :
        c =ᵐ[μB] (fun x => g x - f0 x) := by
      refine ae_restrict_of_forall_mem measurableSet_ball ?_
      intro x hx
      simp [c, f0, B, hx]
    calc
      eLpNorm c q μB = eLpNorm (fun x => g x - f0 x) q μB := eLpNorm_congr_ae hEqAe
      _ = eLpNorm (fun x => f0 x - g x) q μB := by
            exact eLpNorm_sub_comm g f0 q μB
      _ ≤ eLpNorm (fun x => f0 x - g x) q volume := by
            exact eLpNorm_mono_measure _ Measure.restrict_le_self
      _ ≤ ENNReal.ofReal δr := le_of_lt hfg
  calc
    eLpNorm (fun x => DeGiorgi.unitBallDilate (d := d) lam f x - f x) q μB
        ≤ ENNReal.ofReal (C * δr) +
            (eLpNorm b q μB + ENNReal.ofReal δr) := by
              exact htotal_le.trans (by gcongr)
    _ < ENNReal.ofReal (C * δr) +
          (ENNReal.ofReal (ε / 2) + ENNReal.ofReal δr) := by
            have hinner :
                eLpNorm b q μB + ENNReal.ofReal δr <
                  ENNReal.ofReal (ε / 2) + ENNReal.ofReal δr := by
              exact ENNReal.add_lt_add_right ENNReal.ofReal_ne_top hmid
            exact ENNReal.add_lt_add_left ENNReal.ofReal_ne_top hinner
    _ = ENNReal.ofReal (C * δr + (ε / 2 + δr)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ < ENNReal.ofReal ε := by
          refine (ENNReal.ofReal_lt_ofReal_iff hε).2 ?_
          have hC1_pos : 0 < C + 1 := by positivity
          calc
            C * δr + (ε / 2 + δr) = (C + 1) * δr + ε / 2 := by ring
            _ = ε / 4 + ε / 2 := by
                  dsimp [δr]
                  field_simp [hC1_pos.ne']
            _ < ε := by nlinarith

private theorem exists_unitBallDilate_close_of_memLp_family
    {p : ℝ} (hp : 1 ≤ p)
    {f : E → ℝ} {G : Fin d → E → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (Metric.ball (0 : E) 1)))
    (hG : ∀ i : Fin d, MemLp (G i) (ENNReal.ofReal p) (volume.restrict (Metric.ball (0 : E) 1)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ lam : ℝ,
      1 < lam ∧ lam < 2 ∧
      eLpNorm (fun x => DeGiorgi.unitBallDilate (d := d) lam f x - f x)
        (ENNReal.ofReal p) (volume.restrict (Metric.ball (0 : E) 1)) < ENNReal.ofReal ε ∧
      (∀ i : Fin d,
        eLpNorm (fun x => DeGiorgi.unitBallDilate (d := d) lam (G i) x - G i x)
          (ENNReal.ofReal p) (volume.restrict (Metric.ball (0 : E) 1)) < ENNReal.ofReal ε) := by
  obtain ⟨δf, hδf_pos, hδf⟩ :=
    exists_delta_unitBallDilate_close_of_memLp (d := d) (p := p) hp hf (ε := ε) hε
  choose δG hδG_pos hδG using
    fun i : Fin d =>
      exists_delta_unitBallDilate_close_of_memLp (d := d) (p := p) hp (hG i) (ε := ε) hε
  let δgrad : ℝ := Finset.univ.inf' Finset.univ_nonempty δG
  have hδgrad_pos : 0 < δgrad := by
    dsimp [δgrad]
    rw [Finset.lt_inf'_iff]
    intro i hi
    exact hδG_pos i
  let δ : ℝ := min 1 (min δf δgrad)
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    positivity
  let lam : ℝ := 1 + δ / 2
  have hlam_gt_one : 1 < lam := by
    dsimp [lam]
    have : 0 < δ / 2 := by positivity
    linarith
  have hlam_lt_two : lam < 2 := by
    dsimp [lam, δ]
    have hδ_le_one : δ ≤ 1 := by
      dsimp [δ]
      exact min_le_left _ _
    linarith
  have hlam_lt_f : lam < 1 + δf := by
    have hδ_le : δ ≤ δf := by
      dsimp [δ]
      exact (min_le_right _ _).trans (min_le_left _ _)
    have hδ_half_lt : δ / 2 < δf := by
      have : δ / 2 < δ := by
        have hδp : 0 < δ := hδ_pos
        nlinarith
      exact lt_of_lt_of_le this hδ_le
    dsimp [lam]
    linarith
  have hlam_lt_G : ∀ i : Fin d, lam < 1 + δG i := by
    intro i
    have hδgrad_le : δgrad ≤ δG i := by
      dsimp [δgrad]
      exact Finset.inf'_le (s := Finset.univ) (f := δG) (by simp)
    have hδ_le : δ ≤ δG i := by
      dsimp [δ]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans hδgrad_le)
    have hδ_half_lt : δ / 2 < δG i := by
      have : δ / 2 < δ := by
        have hδp : 0 < δ := hδ_pos
        nlinarith
      exact lt_of_lt_of_le this hδ_le
    dsimp [lam]
    linarith
  refine ⟨lam, hlam_gt_one, hlam_lt_two, hδf hlam_gt_one hlam_lt_f, ?_⟩
  intro i
  exact (hδG i) hlam_gt_one (hlam_lt_G i)

omit [NeZero d] in
private theorem exists_delta_unitBallDilate_scaled_close_of_memLp
    {p : ℝ} (hp : 1 ≤ p) {f : E → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (Metric.ball (0 : E) 1)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ ⦃lam : ℝ⦄, 1 < lam → lam < 1 + δ →
        eLpNorm (fun x => lam⁻¹ * DeGiorgi.unitBallDilate (d := d) lam f x - f x)
          (ENNReal.ofReal p) (volume.restrict (Metric.ball (0 : E) 1)) < ENNReal.ofReal ε := by
  let B : Set E := Metric.ball (0 : E) 1
  let μB : Measure E := volume.restrict B
  let q : ℝ≥0∞ := ENNReal.ofReal p
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hq_ge_one : 1 ≤ q := by
    simpa [q] using (ENNReal.ofReal_le_ofReal hp)
  have hε_half_pos : 0 < ε / 2 := by positivity
  obtain ⟨δ0, hδ0_pos, hdil0⟩ :=
    exists_delta_unitBallDilate_close_of_memLp (d := d) (p := p) hp hf (ε := ε / 2) hε_half_pos
  let M : ℝ := (eLpNorm f q μB).toReal + 1
  have hM_nonneg : 0 ≤ M := by
    dsimp [M]
    positivity
  obtain ⟨δ1, hδ1_pos, hδ1_mul⟩ := exists_pos_mul_lt hε_half_pos M
  let δ : ℝ := min δ0 (min δ1 (1 / 2 : ℝ))
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    positivity
  refine ⟨δ, hδ_pos, ?_⟩
  intro lam hlam_gt_one hlam_lt
  have hlam_pos : 0 < lam := lt_trans zero_lt_one hlam_gt_one
  have hlam_lt_δ0 : lam < 1 + δ0 := by
    have hδ_le : δ ≤ δ0 := by
      dsimp [δ]
      exact min_le_left _ _
    linarith
  have hmid :
      eLpNorm (fun x => DeGiorgi.unitBallDilate (d := d) lam f x - f x) q μB <
        ENNReal.ofReal (ε / 2) :=
    hdil0 hlam_gt_one hlam_lt_δ0
  have hlam_lt_two : lam < 2 := by
    have hδ_le_half : δ ≤ (1 / 2 : ℝ) := by
      dsimp [δ]
      exact (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hδ_le_δ1 : δ ≤ δ1 := by
    dsimp [δ]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hlam_inv_sub_lt : |lam⁻¹ - 1| < δ1 := by
    have habs :
        |lam⁻¹ - 1| = 1 - lam⁻¹ := by
      have hnonpos : lam⁻¹ - 1 ≤ 0 := by
        have hinv_lt : lam⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlam_gt_one
        linarith
      rw [abs_of_nonpos hnonpos]
      ring
    rw [habs]
    have hsub_lt_delta : lam - 1 < δ := by linarith
    calc
      1 - lam⁻¹ = (lam - 1) / lam := by
        field_simp [ne_of_gt hlam_pos]
      _ ≤ lam - 1 := by
        have hsub_nonneg : 0 ≤ lam - 1 := sub_nonneg.mpr hlam_gt_one.le
        exact div_le_self hsub_nonneg hlam_gt_one.le
      _ < δ := hsub_lt_delta
      _ ≤ δ1 := hδ_le_δ1
  have hnorm_ne_top : eLpNorm f q μB ≠ ⊤ := hf.eLpNorm_ne_top
  have hnorm_le_M : eLpNorm f q μB ≤ ENNReal.ofReal M := by
    rw [← ENNReal.ofReal_toReal hnorm_ne_top]
    have htoReal_nonneg : 0 ≤ (eLpNorm f q μB).toReal := ENNReal.toReal_nonneg
    gcongr
    dsimp [M]
    linarith
  let f0 : E → ℝ := B.indicator f
  have hf0 : MemLp f0 q volume := by
    exact
      (MeasureTheory.memLp_indicator_iff_restrict
        (μ := volume) (s := B) (f := f) (p := q) measurableSet_ball.nullMeasurableSet).2 hf
  have hEqAe :
      (fun x => DeGiorgi.unitBallDilate (d := d) lam f x) =ᵐ[μB]
        (fun x => DeGiorgi.unitBallDilate (d := d) lam f0 x) := by
    refine ae_restrict_of_forall_mem measurableSet_ball ?_
    intro x hx
    have hx_dil : lam⁻¹ • x ∈ B := smul_inv_mem_unitBall (d := d) hlam_gt_one hx
    have hf0_dil : f0 (lam⁻¹ • x) = f (lam⁻¹ • x) := by
      simp [f0, B, hx_dil]
    change f (lam⁻¹ • x) = f0 (lam⁻¹ • x)
    exact hf0_dil.symm
  have hdil_aesm : AEStronglyMeasurable (fun x => DeGiorgi.unitBallDilate (d := d) lam f x) μB := by
    have hqmp :
        MeasureTheory.Measure.QuasiMeasurePreserving (fun x : E => lam⁻¹ • x) μB volume := by
      exact
        (MeasureTheory.Measure.quasiMeasurePreserving_smul (μ := volume) (r := lam⁻¹)
          (inv_ne_zero (ne_of_gt hlam_pos))).mono_left
          Measure.restrict_le_self.absolutelyContinuous
    have hdil0_aesm : AEStronglyMeasurable (fun x => DeGiorgi.unitBallDilate (d := d) lam f0 x)
      μB := by
      dsimp [DeGiorgi.unitBallDilate]
      exact (hf0.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp).congr
        (Filter.Eventually.of_forall fun _ => rfl)
    exact hdil0_aesm.congr hEqAe.symm
  have hcoeff_inv_le_one : ENNReal.ofReal lam⁻¹ ≤ 1 := by
    simpa using
      (ENNReal.ofReal_le_ofReal (show lam⁻¹ ≤ 1 by exact inv_le_one_of_one_le₀ hlam_gt_one.le))
  have hfirst_lt :
      eLpNorm (fun x => lam⁻¹ * (DeGiorgi.unitBallDilate (d := d) lam f x - f x)) q μB <
        ENNReal.ofReal (ε / 2) := by
    calc
      eLpNorm (fun x => lam⁻¹ * (DeGiorgi.unitBallDilate (d := d) lam f x - f x)) q μB
          = ENNReal.ofReal lam⁻¹ *
              eLpNorm (fun x => DeGiorgi.unitBallDilate (d := d) lam f x - f x) q μB := by
                rw [show (fun x => lam⁻¹ * (DeGiorgi.unitBallDilate (d := d) lam f x - f x)) =
                      lam⁻¹ • (fun x => DeGiorgi.unitBallDilate (d := d) lam f x - f x) by
                        ext x; simp, eLpNorm_const_smul]
                simp [Real.enorm_eq_ofReal (inv_nonneg.mpr hlam_pos.le)]
      _ ≤ eLpNorm (fun x => DeGiorgi.unitBallDilate (d := d) lam f x - f x) q μB := by
            calc
              ENNReal.ofReal lam⁻¹ *
                  eLpNorm (fun x => DeGiorgi.unitBallDilate (d := d) lam f x - f x) q μB
                  ≤ 1 * eLpNorm (fun x => DeGiorgi.unitBallDilate (d := d) lam f x - f x) q μB := by
                        gcongr
              _ = eLpNorm (fun x => DeGiorgi.unitBallDilate (d := d) lam f x - f x) q μB := by simp
      _ < ENNReal.ofReal (ε / 2) := hmid
  have hscale_err_lt :
      eLpNorm (fun x => (lam⁻¹ - 1) * f x) q μB < ENNReal.ofReal (ε / 2) := by
    calc
      eLpNorm (fun x => (lam⁻¹ - 1) * f x) q μB
          = ENNReal.ofReal |lam⁻¹ - 1| * eLpNorm f q μB := by
                rw [show (fun x => (lam⁻¹ - 1) * f x) = (lam⁻¹ - 1) • f by
                      ext x; simp, eLpNorm_const_smul]
                rw [Real.enorm_eq_ofReal_abs]
      _ ≤ ENNReal.ofReal |lam⁻¹ - 1| * ENNReal.ofReal M := by
            exact mul_le_mul' le_rfl hnorm_le_M
      _ = ENNReal.ofReal (|lam⁻¹ - 1| * M) := by
            rw [← ENNReal.ofReal_mul (abs_nonneg _)]
      _ ≤ ENNReal.ofReal (δ1 * M) := by
            exact ENNReal.ofReal_le_ofReal <|
              mul_le_mul_of_nonneg_right (le_of_lt hlam_inv_sub_lt) hM_nonneg
      _ < ENNReal.ofReal (ε / 2) := by
            refine (ENNReal.ofReal_lt_ofReal_iff hε_half_pos).2 ?_
            simpa [mul_comm] using hδ1_mul
  have hsum_ae :
      (fun x => lam⁻¹ * DeGiorgi.unitBallDilate (d := d) lam f x - f x) =ᵐ[μB]
        (fun x => lam⁻¹ * (DeGiorgi.unitBallDilate (d := d) lam f x - f x) +
          (lam⁻¹ - 1) * f x) := by
    exact Eventually.of_forall (by intro x; ring)
  have hdiff_aesm :
      AEStronglyMeasurable
        (fun x => DeGiorgi.unitBallDilate (d := d) lam f x - f x) μB := by
    exact hdil_aesm.sub hf.aestronglyMeasurable
  calc
    eLpNorm (fun x => lam⁻¹ * DeGiorgi.unitBallDilate (d := d) lam f x - f x) q μB
        = eLpNorm (fun x => lam⁻¹ * (DeGiorgi.unitBallDilate (d := d) lam f x - f x) +
            (lam⁻¹ - 1) * f x) q μB := by
              exact eLpNorm_congr_ae hsum_ae
    _ ≤ eLpNorm (fun x => lam⁻¹ * (DeGiorgi.unitBallDilate (d := d) lam f x - f x)) q μB +
          eLpNorm (fun x => (lam⁻¹ - 1) * f x) q μB := by
            exact eLpNorm_add_le hq_ge_one
    _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
          exact ENNReal.add_lt_add hfirst_lt hscale_err_lt
    _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          ring_nf

private theorem exists_unitBallDilate_scaled_close_of_memLp_family
    {p : ℝ} (hp : 1 ≤ p)
    {G : Fin d → E → ℝ}
    (hG : ∀ i : Fin d, MemLp (G i) (ENNReal.ofReal p) (volume.restrict (Metric.ball (0 : E) 1)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ lam : ℝ,
      1 < lam ∧ lam < 2 ∧
      (∀ i : Fin d,
        eLpNorm (fun x => lam⁻¹ * DeGiorgi.unitBallDilate (d := d) lam (G i) x - G i x)
          (ENNReal.ofReal p) (volume.restrict (Metric.ball (0 : E) 1)) < ENNReal.ofReal ε) := by
  choose δG hδG_pos hδG using
    fun i : Fin d =>
      exists_delta_unitBallDilate_scaled_close_of_memLp (d := d) (p := p) hp (hG i)
        (ε := ε) hε
  let δgrad : ℝ := Finset.univ.inf' Finset.univ_nonempty δG
  have hδgrad_pos : 0 < δgrad := by
    dsimp [δgrad]
    rw [Finset.lt_inf'_iff]
    intro i hi
    exact hδG_pos i
  let δ : ℝ := min 1 δgrad
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    positivity
  let lam : ℝ := 1 + δ / 2
  have hlam_gt_one : 1 < lam := by
    dsimp [lam]
    have : 0 < δ / 2 := by positivity
    linarith
  have hlam_lt_two : lam < 2 := by
    dsimp [lam, δ]
    have hδ_le_one : δ ≤ 1 := by
      dsimp [δ]
      exact min_le_left _ _
    linarith
  have hlam_lt_G : ∀ i : Fin d, lam < 1 + δG i := by
    intro i
    have hδgrad_le : δgrad ≤ δG i := by
      dsimp [δgrad]
      exact Finset.inf'_le (s := Finset.univ) (f := δG) (by simp)
    have hδ_le : δ ≤ δG i := by
      dsimp [δ]
      exact (min_le_right _ _).trans hδgrad_le
    have hδ_half_lt : δ / 2 < δG i := by
      have : δ / 2 < δ := by
        have hδp : 0 < δ := hδ_pos
        nlinarith
      exact lt_of_lt_of_le this hδ_le
    dsimp [lam]
    linarith
  refine ⟨lam, hlam_gt_one, hlam_lt_two, ?_⟩
  intro i
  exact (hδG i) hlam_gt_one (hlam_lt_G i)

omit [NeZero d] in
private lemma unitBall_subset_ball_of_one_lt {lam : ℝ} (hlam : 1 < lam) :
    Metric.ball (0 : E) 1 ⊆ Metric.ball (0 : E) lam := by
  intro x hx
  rw [Metric.mem_ball, dist_zero_right] at hx ⊢
  exact lt_trans hx hlam

omit [NeZero d] in
private lemma cutoff_fderiv_eq_zero_on_unitBall
    {lam : ℝ} (_hlam : 1 < lam)
    {η : Cutoff (0 : E) 1 ((1 + lam) / 2)} {x : E}
    (hx : x ∈ Metric.ball (0 : E) 1) :
    fderiv ℝ η.toFun x = 0 := by
  have hηeq : η.toFun =ᶠ[𝓝 x] (fun _ : E => (1 : ℝ)) := by
    exact Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hx) (by
      intro y hy
      exact η.eq_one y hy)
  exact (hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq hηeq |>.fderiv

omit [NeZero d] in
private lemma cutoff_fderiv_apply_eq_zero_on_unitBall
    {lam : ℝ} (hlam : 1 < lam)
    {η : Cutoff (0 : E) 1 ((1 + lam) / 2)} {x : E}
    (hx : x ∈ Metric.ball (0 : E) 1) (i : Fin d) :
    (fderiv ℝ η.toFun x) (EuclideanSpace.single i 1) = 0 := by
  simp [cutoff_fderiv_eq_zero_on_unitBall (d := d) hlam hx]

/-- One-shot `W^{1,p}` approximation on the unit ball.

This is the core density statement we want. For every `ε > 0`, there is a
globally smooth approximant whose function and weak-gradient errors are all
smaller than `ε` on `B(0,1)`. -/
theorem exists_smooth_W1p_oneShot_on_unitBall
    {p : ℝ} (hp : 1 < p) {u : E → ℝ}
    (hw : MemW1pWitness (ENNReal.ofReal p) u (Metric.ball (0 : E) 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : E → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ ∧
      HasCompactSupport ψ ∧
      eLpNorm (fun x => ψ x - u x)
        (ENNReal.ofReal p) (volume.restrict (Metric.ball (0 : E) 1)) < ENNReal.ofReal ε ∧
      ∀ i : Fin d,
        eLpNorm
          (fun x => (fderiv ℝ ψ x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
          (ENNReal.ofReal p) (volume.restrict (Metric.ball (0 : E) 1)) < ENNReal.ofReal ε := by
  let B : Set E := Metric.ball (0 : E) 1
  let q : ℝ≥0∞ := ENNReal.ofReal p
  have hp_le : 1 ≤ p := le_of_lt hp
  have hq_ge_one : 1 ≤ q := by
    simpa [q] using (ENNReal.ofReal_le_ofReal hp_le)
  have hε_half_pos : 0 < ε / 2 := by positivity
  have hε_quarter_pos : 0 < ε / 4 := by positivity
  have hquarter_lt_half : ENNReal.ofReal (ε / 4) < ENNReal.ofReal (ε / 2) := by
    refine (ENNReal.ofReal_lt_ofReal_iff hε_half_pos).2 ?_
    nlinarith
  obtain ⟨δu, hδu_pos, hδu⟩ :=
    exists_delta_unitBallDilate_close_of_memLp (d := d) (p := p) hp_le hw.memLp
      (ε := ε / 2) hε_half_pos
  choose δG hδG_pos hδG using
    fun i : Fin d =>
      exists_delta_unitBallDilate_scaled_close_of_memLp (d := d) (p := p) hp_le
        (hw.weakGrad_component_memLp i) (ε := ε / 2) hε_half_pos
  let δgrad : ℝ := Finset.univ.inf' Finset.univ_nonempty δG
  have hδgrad_pos : 0 < δgrad := by
    dsimp [δgrad]
    rw [Finset.lt_inf'_iff]
    intro i hi
    exact hδG_pos i
  let δ : ℝ := min 1 (min δu δgrad)
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    positivity
  let lam : ℝ := 1 + δ / 2
  have hlam_gt_one : 1 < lam := by
    dsimp [lam]
    have : 0 < δ / 2 := by positivity
    linarith
  have hlam_lt_two : lam < 2 := by
    dsimp [lam, δ]
    have hδ_le_one : δ ≤ 1 := by
      dsimp [δ]
      exact min_le_left _ _
    linarith
  have hlam_lt_u : lam < 1 + δu := by
    have hδ_le : δ ≤ δu := by
      dsimp [δ]
      exact (min_le_right _ _).trans (min_le_left _ _)
    have hδ_half_lt : δ / 2 < δu := by
      have : δ / 2 < δ := by
        have hδp : 0 < δ := hδ_pos
        nlinarith
      exact lt_of_lt_of_le this hδ_le
    dsimp [lam]
    linarith
  have hlam_lt_G : ∀ i : Fin d, lam < 1 + δG i := by
    intro i
    have hδgrad_le : δgrad ≤ δG i := by
      dsimp [δgrad]
      exact Finset.inf'_le (s := Finset.univ) (f := δG) (by simp)
    have hδ_le : δ ≤ δG i := by
      dsimp [δ]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans hδgrad_le)
    have hδ_half_lt : δ / 2 < δG i := by
      have : δ / 2 < δ := by
        have hδp : 0 < δ := hδ_pos
        nlinarith
      exact lt_of_lt_of_le this hδ_le
    dsimp [lam]
    linarith
  have hfun_dil :
      eLpNorm (fun x => DeGiorgi.unitBallDilate (d := d) lam u x - u x)
        (ENNReal.ofReal p) (volume.restrict (Metric.ball (0 : E) 1)) <
        ENNReal.ofReal (ε / 2) := hδu hlam_gt_one hlam_lt_u
  have hgrad_dil :
      ∀ i : Fin d,
        eLpNorm
          (fun x => lam⁻¹ * DeGiorgi.unitBallDilate (d := d) lam (fun y => hw.weakGrad y i) x -
            hw.weakGrad x i)
          (ENNReal.ofReal p) (volume.restrict (Metric.ball (0 : E) 1)) < ENNReal.ofReal
            (ε / 2) := by
    intro i
    exact hδG i hlam_gt_one (hlam_lt_G i)
  obtain ⟨η, hη_sub⟩ := exists_unitBallCutoff_inside (d := d) hlam_gt_one
  let Ω : Set E := Metric.ball (0 : E) lam
  let udil : E → ℝ := DeGiorgi.unitBallDilate (d := d) lam u
  let v : E → ℝ := fun x => η.toFun x * udil x
  let hwDil : MemW1pWitness (ENNReal.ofReal p) udil Ω :=
    MemW1pWitness.unitBallDilateLargeBall (d := d) (p := p) hp_le hlam_gt_one hw
  have hη_bound : ∀ x, |η.toFun x| ≤ 1 := by
    intro x
    rw [abs_of_nonneg (η.nonneg x)]
    exact η.le_one x
  let C1 : ℝ := ↑Mst * (((1 + lam) / 2) - 1)⁻¹
  have hC1_nonneg : 0 ≤ C1 := by
    have hmid_pos : 0 < ((1 + lam) / 2 : ℝ) - 1 := by
      nlinarith
    dsimp [C1]
    exact mul_nonneg (by positivity) (inv_nonneg.mpr hmid_pos.le)
  let hwLoc : MemW1pWitness (ENNReal.ofReal p) v Ω :=
    MemW1pWitness.mulSmoothBoundedP (d := d) (p := ENNReal.ofReal p) hq_ge_one isOpen_ball hwDil
      η.smooth zero_le_one hC1_nonneg hη_bound (by
        intro x
        simpa [C1] using η.grad_bound x)
  have hv_sub : tsupport v ⊆ Ω := by
    dsimp [v, Ω, udil]
    exact (tsupport_smul_subset_left η.toFun (DeGiorgi.unitBallDilate (d := d) lam u)).trans hη_sub
  have hv_compact : HasCompactSupport v := by
    apply HasCompactSupport.intro' (isCompact_closedBall (0 : E) ((1 + lam) / 2))
      isClosed_closedBall
    intro x hx
    exact zero_outside_of_tsupport_subset
      (Ω := Metric.closedBall (0 : E) ((1 + lam) / 2))
      ((tsupport_smul_subset_left η.toFun (DeGiorgi.unitBallDilate (d := d) lam u)).trans
        η.support_subset) hx
  have hKΩ : Metric.closedBall (0 : E) ((1 + lam) / 2) ⊆ Ω := by
    dsimp [Ω]
    exact Metric.closedBall_subset_ball (midpoint_lt_of_one_lt hlam_gt_one)
  have hgrad_sub :
      ∀ i : Fin d,
        tsupport (fun x => hwLoc.weakGrad x i) ⊆ Metric.closedBall (0 : E) ((1 + lam) / 2) := by
    intro i
    rw [← isClosed_closedBall.closure_eq]
    apply closure_mono
    refine Function.support_subset_iff'.2 ?_
    intro x hx
    have hηx : η.toFun x = 0 := zero_outside_of_tsupport_subset
      (Ω := Metric.closedBall (0 : E) ((1 + lam) / 2))
      η.support_subset hx
    have hηdx :
        (fderiv ℝ η.toFun x) (EuclideanSpace.single i 1) = 0 :=
      fderiv_apply_zero_outside_of_tsupport_subset
        (Ω := Metric.closedBall (0 : E) ((1 + lam) / 2))
        (hf := η.smooth) η.support_subset hx i
    simp [hwLoc, MemW1pWitness.mulSmoothBoundedP, hwDil,
      MemW1pWitness.unitBallDilateLargeBall, udil, DeGiorgi.unitBallDilate,
      PiLp.toLp_apply, hηx, hηdx]
  rcases exists_smooth_W1p_approx_of_supportedWitness
      (d := d) (Ω := Ω) (K := Metric.closedBall (0 : E) ((1 + lam) / 2))
      isOpen_ball hp hwLoc (isCompact_closedBall (0 : E) ((1 + lam) / 2)) hKΩ
      ((tsupport_smul_subset_left η.toFun (DeGiorgi.unitBallDilate (d := d) lam u)).trans
        η.support_subset)
      hgrad_sub with
    ⟨φ, hφ_smooth, hφ_compact, hφ_sub, hφ_fun, hφ_grad⟩
  have hB_sub_Ω : B ⊆ Ω := unitBall_subset_ball_of_one_lt (d := d) hlam_gt_one
  have hφ_fun_ev :
      ∀ᶠ n in atTop,
        eLpNorm (fun x => φ n x - v x) q (volume.restrict B) < ENNReal.ofReal (ε / 2) := by
    filter_upwards [ENNReal.tendsto_nhds_zero.1 hφ_fun (ENNReal.ofReal (ε / 4))
      (ENNReal.ofReal_pos.mpr hε_quarter_pos)] with n hn
    have hmono :
        eLpNorm (fun x => φ n x - v x) q (volume.restrict B) ≤
          eLpNorm (fun x => φ n x - v x) q (volume.restrict Ω) :=
      eLpNorm_mono_measure _ (Measure.restrict_mono_set volume hB_sub_Ω)
    exact lt_of_le_of_lt hmono (lt_of_le_of_lt (by simpa [q] using hn) hquarter_lt_half)
  have hφ_grad_ev :
      ∀ i : Fin d, ∀ᶠ n in atTop,
        eLpNorm
          (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) -
            Ω.indicator (fun y => hwLoc.weakGrad y i) x)
          q (volume.restrict B) < ENNReal.ofReal (ε / 2) := by
    intro i
    filter_upwards [ENNReal.tendsto_nhds_zero.1 (hφ_grad i) (ENNReal.ofReal (ε / 4))
      (ENNReal.ofReal_pos.mpr hε_quarter_pos)] with n hn
    have hEq :
        (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) -
            Ω.indicator (fun y => hwLoc.weakGrad y i) x) =ᵐ[volume.restrict B]
          (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hwLoc.weakGrad x i) := by
      refine ae_restrict_of_forall_mem measurableSet_ball ?_
      intro x hx
      have hxΩ : x ∈ Ω := hB_sub_Ω hx
      simp [Ω, hxΩ]
    rw [eLpNorm_congr_ae hEq]
    have hmono :
        eLpNorm
            (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hwLoc.weakGrad x i)
            q (volume.restrict B) ≤
          eLpNorm
            (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hwLoc.weakGrad x i)
            q (volume.restrict Ω) :=
      eLpNorm_mono_measure _ (Measure.restrict_mono_set volume hB_sub_Ω)
    exact lt_of_le_of_lt hmono (lt_of_le_of_lt (by simpa [q] using hn) hquarter_lt_half)
  have hφ_grad_all :
      ∀ᶠ n in atTop,
        ∀ i ∈ Finset.univ,
          eLpNorm
            (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) -
              Ω.indicator (fun y => hwLoc.weakGrad y i) x)
            q (volume.restrict B) < ENNReal.ofReal (ε / 2) := by
    simpa using (Finset.eventually_all (I := Finset.univ)
      (l := atTop)
      (p := fun i n =>
        eLpNorm
          (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) -
            Ω.indicator (fun y => hwLoc.weakGrad y i) x)
          q (volume.restrict B) < ENNReal.ofReal (ε / 2))).2
      (by intro i hi; exact hφ_grad_ev i)
  have hchoose :
      ∀ᶠ n in atTop,
        eLpNorm (fun x => φ n x - v x) q (volume.restrict B) < ENNReal.ofReal (ε / 2) ∧
        ∀ i ∈ Finset.univ,
          eLpNorm
            (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) -
              Ω.indicator (fun y => hwLoc.weakGrad y i) x)
            q (volume.restrict B) < ENNReal.ofReal (ε / 2) := by
    exact hφ_fun_ev.and hφ_grad_all
  rcases Filter.eventually_atTop.1 hchoose with ⟨N, hN⟩
  let ψ : E → ℝ := φ N
  have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ := hφ_smooth N
  have hψ_compact : HasCompactSupport ψ := hφ_compact N
  have hψ_fun_half :
      eLpNorm (fun x => ψ x - v x) q (volume.restrict B) < ENNReal.ofReal (ε / 2) := by
    simpa [ψ] using (hN N le_rfl).1
  have hψ_grad_half :
      ∀ i : Fin d,
        eLpNorm
          (fun x => (fderiv ℝ ψ x) (EuclideanSpace.single i 1) -
            Ω.indicator (fun y => hwLoc.weakGrad y i) x)
          q (volume.restrict B) < ENNReal.ofReal (ε / 2) := by
    intro i
    simpa [ψ] using (hN N le_rfl).2 i (by simp)
  have hv_memLp_B : MemLp v q (volume.restrict B) := by
    exact hwLoc.memLp.mono_measure (Measure.restrict_mono_set volume hB_sub_Ω)
  have hv_sub_eq_udil_sub :
      (fun x => v x - u x) =ᵐ[volume.restrict B] (fun x => udil x - u x) := by
    refine ae_restrict_of_forall_mem measurableSet_ball ?_
    intro x hx
    simp [v, η.eq_one x hx]
  have hψ_sub_sum_ae :
      (fun x => ψ x - u x) =ᵐ[volume.restrict B]
        (fun x => (ψ x - v x) + (v x - u x)) := by
    exact Eventually.of_forall (by intro x; ring)
  have hψ_minus_v_aesm :
      AEStronglyMeasurable (fun x => ψ x - v x) (volume.restrict B) := by
    exact
      ((hψ_smooth.continuous.aestronglyMeasurable.mono_ac
        Measure.restrict_le_self.absolutelyContinuous).sub hv_memLp_B.aestronglyMeasurable)
  have hv_minus_u_aesm :
      AEStronglyMeasurable (fun x => v x - u x) (volume.restrict B) := by
    exact hv_memLp_B.aestronglyMeasurable.sub hw.memLp.aestronglyMeasurable
  have hv_minus_u_lt :
      eLpNorm (fun x => v x - u x) q (volume.restrict B) < ENNReal.ofReal (ε / 2) := by
    rw [eLpNorm_congr_ae hv_sub_eq_udil_sub]
    simpa [B, udil] using hfun_dil
  have hhalf_add :
      ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) = ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    ring_nf
  have hfun_final :
      eLpNorm (fun x => ψ x - u x) q (volume.restrict B) < ENNReal.ofReal ε := by
    calc
      eLpNorm (fun x => ψ x - u x) q (volume.restrict B)
          = eLpNorm (fun x => (ψ x - v x) + (v x - u x)) q (volume.restrict B) := by
              exact eLpNorm_congr_ae hψ_sub_sum_ae
      _ ≤ eLpNorm (fun x => ψ x - v x) q (volume.restrict B) +
            eLpNorm (fun x => v x - u x) q (volume.restrict B) := by
              exact eLpNorm_add_le hq_ge_one
      _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
            exact ENNReal.add_lt_add hψ_fun_half hv_minus_u_lt
      _ = ENNReal.ofReal ε := hhalf_add
  have hgrad_local_eq :
      ∀ i : Fin d,
        (fun x => Ω.indicator (fun y => hwLoc.weakGrad y i) x - hw.weakGrad x i)
          =ᵐ[volume.restrict B]
        (fun x => lam⁻¹ * DeGiorgi.unitBallDilate (d := d) lam (fun y => hw.weakGrad y i) x -
          hw.weakGrad x i) := by
    intro i
    refine ae_restrict_of_forall_mem measurableSet_ball ?_
    intro x hx
    have hxΩ : x ∈ Ω := hB_sub_Ω hx
    have hηx : η.toFun x = 1 := η.eq_one x hx
    have hηdx :
        (fderiv ℝ η.toFun x) (EuclideanSpace.single i 1) = 0 :=
      cutoff_fderiv_apply_eq_zero_on_unitBall (d := d) hlam_gt_one hx i
    change Ω.indicator (fun y => hwLoc.weakGrad y i) x - hw.weakGrad x i =
      lam⁻¹ * DeGiorgi.unitBallDilate (d := d) lam (fun y => hw.weakGrad y i) x - hw.weakGrad x i
    have hΩ_ind :
        Ω.indicator (fun y => hwLoc.weakGrad y i) x = hwLoc.weakGrad x i := by
      simp [Ω, hxΩ]
    rw [hΩ_ind]
    change hwLoc.weakGrad x i - hw.weakGrad x i =
      lam⁻¹ * DeGiorgi.unitBallDilate (d := d) lam (fun y => hw.weakGrad y i) x - hw.weakGrad x i
    simp [hwLoc, MemW1pWitness.mulSmoothBoundedP, hwDil, MemW1pWitness.unitBallDilateLargeBall,
      v, udil, DeGiorgi.unitBallDilate, hηx, hηdx, smul_eq_mul]
  have hgrad_final :
      ∀ i : Fin d,
        eLpNorm
          (fun x => (fderiv ℝ ψ x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
          q (volume.restrict B) < ENNReal.ofReal ε := by
    intro i
    let giLoc : E → ℝ := fun x => Ω.indicator (fun y => hwLoc.weakGrad y i) x
    have hgiLoc_eq :
        giLoc =ᵐ[volume.restrict B] (fun x => hwLoc.weakGrad x i) := by
      refine ae_restrict_of_forall_mem measurableSet_ball ?_
      intro x hx
      have hxΩ : x ∈ Ω := hB_sub_Ω hx
      simp [giLoc, hxΩ]
    have hgiLoc_memLp_B : MemLp giLoc q (volume.restrict B) := by
      have htmp :
          MemLp (fun x => hwLoc.weakGrad x i) q (volume.restrict B) := by
        exact (hwLoc.weakGrad_component_memLp i).mono_measure
          (Measure.restrict_mono_set volume hB_sub_Ω)
      exact (memLp_congr_ae hgiLoc_eq).2 htmp
    let ei : E := EuclideanSpace.single i (1 : ℝ)
    have hderiv_cont : Continuous (fun x => (fderiv ℝ ψ x) ei) := by
      simpa [ei] using
        ((hψ_smooth.continuous_fderiv
          (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).clm_apply continuous_const)
    have hderiv_minus_loc_aesm :
        AEStronglyMeasurable
          (fun x => (fderiv ℝ ψ x) ei - giLoc x) (volume.restrict B) := by
      exact
        ((hderiv_cont.aestronglyMeasurable.mono_ac
          Measure.restrict_le_self.absolutelyContinuous).sub hgiLoc_memLp_B.aestronglyMeasurable)
    have hloc_minus_grad_aesm :
        AEStronglyMeasurable (fun x => giLoc x - hw.weakGrad x i) (volume.restrict B) := by
      exact hgiLoc_memLp_B.aestronglyMeasurable.sub
        (hw.weakGrad_component_memLp i).aestronglyMeasurable
    have hsum_ae :
        (fun x => (fderiv ℝ ψ x) ei - hw.weakGrad x i) =ᵐ[volume.restrict B]
          (fun x => ((fderiv ℝ ψ x) ei - giLoc x) + (giLoc x - hw.weakGrad x i)) := by
      exact Eventually.of_forall (by intro x; ring)
    have hloc_minus_grad_lt :
        eLpNorm (fun x => giLoc x - hw.weakGrad x i) q (volume.restrict B)
          < ENNReal.ofReal (ε / 2) := by
      have hEq :
          (fun x => giLoc x - hw.weakGrad x i) =ᵐ[volume.restrict B]
            (fun x => lam⁻¹ * DeGiorgi.unitBallDilate (d := d) lam (fun y => hw.weakGrad y i) x -
              hw.weakGrad x i) := by
        simpa [giLoc] using hgrad_local_eq i
      rw [eLpNorm_congr_ae hEq]
      simpa [B] using hgrad_dil i
    calc
      eLpNorm (fun x => (fderiv ℝ ψ x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
          q (volume.restrict B)
          = eLpNorm (fun x => ((fderiv ℝ ψ x) ei - giLoc x) +
              (giLoc x - hw.weakGrad x i)) q (volume.restrict B) := by
                exact eLpNorm_congr_ae hsum_ae
      _ ≤ eLpNorm (fun x => (fderiv ℝ ψ x) ei - giLoc x) q (volume.restrict B) +
            eLpNorm (fun x => giLoc x - hw.weakGrad x i) q (volume.restrict B) := by
              exact eLpNorm_add_le hq_ge_one
      _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
            exact ENNReal.add_lt_add (hψ_grad_half i) hloc_minus_grad_lt
      _ = ENNReal.ofReal ε := hhalf_add
  refine ⟨ψ, hψ_smooth, hψ_compact, ?_, ?_⟩
  · simpa [B, q] using hfun_final
  · intro i
    simpa [B, q] using hgrad_final i

/-- Sequence form of full `W^{1,p}` smooth approximation on the unit ball. -/
theorem exists_smooth_W1p_approx_on_unitBall
    {p : ℝ} (hp : 1 < p) {u : E → ℝ}
    (hw : MemW1pWitness (ENNReal.ofReal p) u (Metric.ball (0 : E) 1)) :
    ∃ ψ : ℕ → E → ℝ,
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (ψ n)) ∧
      (∀ n, HasCompactSupport (ψ n)) ∧
      Tendsto
        (fun n => eLpNorm (fun x => ψ n x - u x)
          (ENNReal.ofReal p) (volume.restrict (Metric.ball (0 : E) 1)))
        atTop (nhds 0) ∧
      (∀ i : Fin d,
        Tendsto
          (fun n => eLpNorm
            (fun x => (fderiv ℝ (ψ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
            (ENNReal.ofReal p) (volume.restrict (Metric.ball (0 : E) 1)))
          atTop (nhds 0)) := by
  let eps : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have heps_pos : ∀ n, 0 < eps n := by
    intro n
    exact inv_pos.mpr (by positivity)
  choose ψ hψ using
    fun n => exists_smooth_W1p_oneShot_on_unitBall (d := d) (p := p) hp hw
      (ε := eps n) (heps_pos n)
  have hψ_smooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (ψ n) := fun n => (hψ n).1
  have hψ_compact : ∀ n, HasCompactSupport (ψ n) := fun n => (hψ n).2.1
  have hψ_fun :
      ∀ n,
        eLpNorm (fun x => ψ n x - u x)
          (ENNReal.ofReal p) (volume.restrict (Metric.ball (0 : E) 1)) <
          ENNReal.ofReal (eps n) := fun n => (hψ n).2.2.1
  have hψ_grad :
      ∀ n (i : Fin d),
        eLpNorm
          (fun x => (fderiv ℝ (ψ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
          (ENNReal.ofReal p) (volume.restrict (Metric.ball (0 : E) 1)) <
          ENNReal.ofReal (eps n) := fun n => (hψ n).2.2.2
  refine ⟨ψ, hψ_smooth, hψ_compact, ?_, ?_⟩
  · have h_eps_tendsto_real' :
        Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds (0 : ℝ)) := by
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    have h_eps_tendsto_real : Tendsto eps atTop (nhds (0 : ℝ)) := by
      simpa [eps] using h_eps_tendsto_real'
    have h_eps_tendsto : Tendsto (fun n => ENNReal.ofReal (eps n)) atTop (nhds 0) := by
      have h := (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp h_eps_tendsto_real
      change Tendsto (fun n => ENNReal.ofReal (eps n)) atTop
        (nhds (ENNReal.ofReal 0)) at h
      simpa only [ENNReal.ofReal_zero] using h
    refine ENNReal.tendsto_nhds_zero.2 ?_
    intro ε hε
    filter_upwards [ENNReal.tendsto_nhds_zero.1 h_eps_tendsto ε hε] with n hn
    exact le_trans (le_of_lt (hψ_fun n)) hn
  · intro i
    have h_eps_tendsto_real' :
        Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds (0 : ℝ)) := by
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    have h_eps_tendsto_real : Tendsto eps atTop (nhds (0 : ℝ)) := by
      simpa [eps] using h_eps_tendsto_real'
    have h_eps_tendsto : Tendsto (fun n => ENNReal.ofReal (eps n)) atTop (nhds 0) := by
      have h := (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp h_eps_tendsto_real
      change Tendsto (fun n => ENNReal.ofReal (eps n)) atTop
        (nhds (ENNReal.ofReal 0)) at h
      simpa only [ENNReal.ofReal_zero] using h
    refine ENNReal.tendsto_nhds_zero.2 ?_
    intro ε hε
    filter_upwards [ENNReal.tendsto_nhds_zero.1 h_eps_tendsto ε hε] with n hn
    exact le_trans (le_of_lt (hψ_grad n i)) hn

/-- `L²` specialization of the unit-ball smooth approximation theorem. -/
theorem exists_smooth_W12_approx_on_unitBall
    {u : E → ℝ}
    (hw : MemW1pWitness 2 u (Metric.ball (0 : E) 1)) :
    ∃ ψ : ℕ → E → ℝ,
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (ψ n)) ∧
      (∀ n, HasCompactSupport (ψ n)) ∧
      Tendsto
        (fun n => eLpNorm (fun x => ψ n x - u x)
          2 (volume.restrict (Metric.ball (0 : E) 1)))
        atTop (nhds 0) ∧
      (∀ i : Fin d,
        Tendsto
          (fun n => eLpNorm
            (fun x => (fderiv ℝ (ψ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
            2 (volume.restrict (Metric.ball (0 : E) 1)))
          atTop (nhds 0)) := by
  let hw' : MemW1pWitness (ENNReal.ofReal (2 : ℝ)) u (Metric.ball (0 : E) 1) :=
    { memLp := by
        simpa using hw.memLp
      weakGrad := hw.weakGrad
      weakGrad_component_memLp := by
        intro i
        simpa using hw.weakGrad_component_memLp i
      isWeakGrad := hw.isWeakGrad }
  rcases exists_smooth_W1p_approx_on_unitBall (d := d) (p := (2 : ℝ)) (by norm_num) hw' with
    ⟨ψ, hψ_smooth, hψ_compact, hψ_fun, hψ_grad⟩
  refine ⟨ψ, hψ_smooth, hψ_compact, ?_, ?_⟩
  · simpa [hw'] using hψ_fun
  · intro i
    simpa [hw'] using hψ_grad i

end DeGiorgi
end
end
-- ====== end DifferentialGeometry/External/DeGiorgi/UnitBallApproximationCore/Approximation.lean ======

-- ====== begin DifferentialGeometry/External/DeGiorgi/UnitBallApproximationCore.lean ======
section


/-!
# Chapter 02: Unit-Ball Approximation

Public facade for the unit-ball approximation infrastructure.
-/
end
-- ====== end DifferentialGeometry/External/DeGiorgi/UnitBallApproximationCore.lean ======

-- ====== begin DifferentialGeometry/External/DeGiorgi/UnitBallApproximation.lean ======
section


/-!
# Chapter 02: Unit-Ball Approximation

This module is the public entry point for the unit-ball approximation results.

It re-exports the detailed implementation from
`DeGiorgi.UnitBallApproximationCore`, so downstream files can import the
approximation material without depending on the internal proof layout.
-/
end
-- ====== end DifferentialGeometry/External/DeGiorgi/UnitBallApproximation.lean ======
