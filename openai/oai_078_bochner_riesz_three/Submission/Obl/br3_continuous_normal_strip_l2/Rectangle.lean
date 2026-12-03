import Submission.Obl.br3_continuous_normal_strip_l2.Slice

open MeasureTheory Set
open scoped ComplexConjugate

namespace Submission.Obl.br3_continuous_normal_strip_l2

set_option backward.isDefEq.respectTransparency false

/-- Physical positions in a translated orthonormal frame. -/
noncomputable def framePosition (U : Plane →ₗᵢ[ℝ] Plane) (X : Plane) :
    (ℝ × ℝ) ≃ᵐ Plane :=
  (frameCoordinates U).symm.trans (MeasurableEquiv.addLeft X)

theorem framePosition_apply (U : Plane →ₗᵢ[ℝ] Plane) (X : Plane) (p : ℝ × ℝ) :
    framePosition U X p = X + (frameCoordinates U).symm p := rfl

theorem measurePreserving_framePosition (U : Plane →ₗᵢ[ℝ] Plane) (X : Plane) :
    MeasurePreserving (framePosition U X) volume volume :=
  (measurePreserving_add_left volume X).comp (measurePreserving_frameCoordinates U).symm

/-- The exact change of variables from an oriented rectangle to a product of
intervals; it holds for Bochner integrals without any integrability premise. -/
theorem rectangle_integral_coordinates (U : Plane →ₗᵢ[ℝ] Plane) (X : Plane)
    (s d : ℝ) (F : Plane → ℝ) :
    (∫ x in {x | |(U (x - X)) 0| ≤ s ∧ |(U (x - X)) 1| ≤ d}, F x) =
      ∫ p in Icc (-s) s ×ˢ Icc (-d) d, F (framePosition U X p) := by
  have hcoords (p : ℝ × ℝ) : frameCoordinates U (framePosition U X p - X) = p := by
    rw [framePosition_apply, add_sub_cancel_left, MeasurableEquiv.apply_symm_apply]
  have hpre : (framePosition U X) ⁻¹'
      {x | |(U (x - X)) 0| ≤ s ∧ |(U (x - X)) 1| ≤ d} =
        Icc (-s) s ×ˢ Icc (-d) d := by
    ext p
    have h0 : (U (framePosition U X p - X)) 0 = p.1 := congrArg Prod.fst (hcoords p)
    have h1 : (U (framePosition U X p - X)) 1 = p.2 := congrArg Prod.snd (hcoords p)
    simp only [mem_preimage, mem_ofPred_eq, h0, h1, mem_prod, mem_Icc, abs_le]
  simpa only [hpre] using ((measurePreserving_framePosition U X).setIntegral_preimage_emb
    (framePosition U X).measurableEmbedding F
    {x | |(U (x - X)) 0| ≤ s ∧ |(U (x - X)) 1| ≤ d}).symm

/-- The physical rectangle energy estimate, conditional only on the explicit
one-dimensional oscillatory Gram kernel bound. -/
theorem rectangle_l2_of_kernel_bound
    (U : Plane →ₗᵢ[ℝ] Plane) (V X : Plane) {s d B : ℝ}
    (hs : 0 < s) (hd : 0 ≤ d) (hB : 0 ≤ B)
    (b : ℝ → ℝ) (hbm : Measurable b) (hb : ∀ t, |b t| ≤ 1)
    (hb1 : ∀ t, |t| ≤ 1 → b t = 1) (hb0 : ∀ t, 2 ≤ |t| → b t = 0)
    {D : Set Plane} (hD : MeasurableSet D) (hDf : volume D < ⊤)
    (hDs : D ⊆ normalStrip U V s)
    (q : Plane × Plane → ℂ) (hqm : StronglyMeasurable q) (hqb : ∀ p, ‖q p‖ ≤ 1)
    (hkernel : ∀ x0 v, v ∈ D → ∀ w ∈ D,
      ‖∫ t : ℝ, ((b (t / s) ^ 2 : ℝ) : ℂ) *
        q (x0 + t • frameDirection U 0, v) * conj (q (x0 + t • frameDirection U 0, w))‖ ≤
        B * s * tangentDecay ((U (w - v)) 0 / s))
    (f : Plane → ℂ) (hf : MemLp f 2 (volume.restrict D)) :
    (∫ x in {x | |(U (x - X)) 0| ≤ s ∧ |(U (x - X)) 1| ≤ d},
      ‖∫ v in D, q (x, v) * f v‖ ^ 2) ≤
        (4 * B * ∫ t, tangentDecay t) * d * s ^ 3 * ∫ v in D, ‖f v‖ ^ 2 := by
  let μ := volume.restrict D
  let T : Set ℝ := Icc (-s) s
  let N : Set ℝ := Icc (-d) d
  let νT := volume.restrict T
  let νN := volume.restrict N
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hDf.ne
  have : IsFiniteMeasure νT := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  have : IsFiniteMeasure νN := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  let Q : (ℝ × ℝ) × Plane → ℂ := fun p => q (framePosition U X p.1, p.2)
  have hQm : StronglyMeasurable Q :=
    hqm.comp_measurable (((framePosition U X).measurable.comp measurable_fst).prodMk measurable_snd)
  have hQb (p : (ℝ × ℝ) × Plane) : ‖Q p‖ ≤ 1 := hqb _
  have hprod := integrable_sq_integral_of_bound (μ := μ) (ν := νT.prod νN)
    Q hQm hQb (hf.integrable (by norm_num))
  let L := B * s * (2 * s ^ 2 * ∫ t, tangentDecay t) * ∫ v in D, ‖f v‖ ^ 2
  have hpos (t y : ℝ) : framePosition U X (t, y) =
      (X + y • frameDirection U 1) + t • frameDirection U 0 := by
    rw [framePosition_apply, frameCoordinates_symm_apply]
    abel
  have hslice (y : ℝ) : (∫ t in T, ‖∫ v, Q ((t, y), v) * f v ∂μ‖ ^ 2) ≤ L := by
    simpa only [T, Q, μ, hpos, L] using slice_l2_of_kernel_bound U V
      (X + y • frameDirection U 1) hs hB b hbm hb hb1 hb0 hD hDf hDs q hqm hqb
      (hkernel (X + y • frameDirection U 1)) f hf
  have houter : (∫ y in N, ∫ t in T, ‖∫ v, Q ((t, y), v) * f v ∂μ‖ ^ 2) ≤ 2 * d * L := by
    calc
      _ ≤ ∫ _y in N, L := integral_mono hprod.integral_prod_right (integrable_const L) hslice
      _ = _ := by
        rw [setIntegral_const, smul_eq_mul, Measure.real,
          show N = Icc (-d) d from rfl, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith : 0 ≤ d - -d)]
        ring
  rw [rectangle_integral_coordinates]
  change (∫ p in T ×ˢ N, ‖∫ v, Q (p, v) * f v ∂μ‖ ^ 2) ≤ _
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hprod]
  apply houter.trans_eq
  dsimp [L]
  ring

/-- The unrestricted-input formulation of the rectangle estimate. Bounded
velocity support makes its input measure finite; the normal-strip support
supplies the transverse hypothesis of the pairwise kernel estimate. -/
theorem normal_strip_l2_of_kernel_bound
    (U : Plane →ₗᵢ[ℝ] Plane) (V X : Plane) (R : ℝ) {s d B : ℝ}
    (hs : 0 < s) (hd : 0 ≤ d) (hB : 0 ≤ B)
    (b : ℝ → ℝ) (hbm : Measurable b) (hb : ∀ t, |b t| ≤ 1)
    (hb1 : ∀ t, |t| ≤ 1 → b t = 1) (hb0 : ∀ t, 2 ≤ |t| → b t = 0)
    (q : Plane × Plane → ℂ) (hqm : StronglyMeasurable q) (hqb : ∀ p, ‖q p‖ ≤ 1)
    (hkernel : ∀ x0 v w, |(U (v - w)) 1| ≤ 2 * s →
      ‖∫ t : ℝ, ((b (t / s) ^ 2 : ℝ) : ℂ) *
        q (x0 + t • frameDirection U 0, v) * conj (q (x0 + t • frameDirection U 0, w))‖ ≤
        B * s * tangentDecay ((U (w - v)) 0 / s))
    (f : Plane → ℂ) (hf : MemLp f 2)
    (hfs : ∀ v, f v ≠ 0 → ‖v - V‖ ≤ R ∧ |(U (v - V)) 1| ≤ s) :
    (∫ x in {x | |(U (x - X)) 0| ≤ s ∧ |(U (x - X)) 1| ≤ d},
      ‖∫ v, q (x, v) * f v‖ ^ 2) ≤
        (4 * B * ∫ t, tangentDecay t) * d * s ^ 3 * ∫ v, ‖f v‖ ^ 2 := by
  let D := Metric.closedBall V R ∩ normalStrip U V s
  have hD : MeasurableSet D := measurableSet_closedBall.inter (measurableSet_normalStrip U V s)
  have hDf : volume D < ⊤ :=
    (measure_mono inter_subset_left).trans_lt (isCompact_closedBall V R).measure_lt_top
  have hDs : D ⊆ normalStrip U V s := inter_subset_right
  have hfzero (v : Plane) (hv : v ∉ D) : f v = 0 := by
    by_contra hne
    apply hv
    obtain ⟨hvr, hvs⟩ := hfs v hne
    exact ⟨by simpa only [Metric.mem_closedBall, dist_eq_norm] using hvr, hvs⟩
  have hpair (x0 v : Plane) (hv : v ∈ D) (w : Plane) (hw : w ∈ D) :
      ‖∫ t : ℝ, ((b (t / s) ^ 2 : ℝ) : ℂ) *
        q (x0 + t • frameDirection U 0, v) * conj (q (x0 + t • frameDirection U 0, w))‖ ≤
        B * s * tangentDecay ((U (w - v)) 0 / s) := by
    apply hkernel
    have hvn : |(U (v - V)) 1| ≤ s := hDs hv
    have hwn : |(U (w - V)) 1| ≤ s := hDs hw
    have he : v - w = (v - V) - (w - V) := by abel
    rw [he, map_sub, PiLp.sub_apply]
    exact (abs_sub _ _).trans (by linarith)
  have h := rectangle_l2_of_kernel_bound U V X hs hd hB b hbm hb hb1 hb0 hD hDf hDs
    q hqm hqb hpair f (hf.restrict D)
  have hop (x : Plane) : (∫ v in D, q (x, v) * f v) = ∫ v, q (x, v) * f v :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => by rw [hfzero v hv, mul_zero]
  have hmass : (∫ v in D, ‖f v‖ ^ 2) = ∫ v, ‖f v‖ ^ 2 :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => by simp only [hfzero v hv, norm_zero, zero_pow two_ne_zero]
  simpa only [hop, hmass] using h

/-- The phase formulation, with the exact Bochner integral and frequency of
the frozen theorem. -/
theorem phase_rectangle_l2_of_kernel_bound
    (Φ : ℝ → Plane → Plane → ℝ)
    (hΦ : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (fun c => Function.uncurry (Φ c))))
    (U : Plane →ₗᵢ[ℝ] Plane) (V X : Plane) (R c : ℝ) {s d B : ℝ}
    (hs : 0 < s) (hd : 0 ≤ d) (hB : 0 ≤ B)
    (b : ℝ → ℝ) (hbm : Measurable b) (hb : ∀ t, |b t| ≤ 1)
    (hb1 : ∀ t, |t| ≤ 1 → b t = 1) (hb0 : ∀ t, 2 ≤ |t| → b t = 0)
    (hkernel : ∀ x0 v w, |(U (v - w)) 1| ≤ 2 * s →
      ‖∫ t : ℝ, ((b (t / s) ^ 2 : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((s ^ (-2 : ℤ) * Φ c (x0 + t • frameDirection U 0) v : ℝ) : ℂ)) *
        conj (Complex.exp (Complex.I * ((s ^ (-2 : ℤ) * Φ c (x0 + t • frameDirection U 0) w : ℝ) : ℂ)))‖ ≤
        B * s * tangentDecay ((U (w - v)) 0 / s))
    (f : Plane → ℂ) (hf : MemLp f 2)
    (hfs : ∀ v, f v ≠ 0 → ‖v - V‖ ≤ R ∧ |(U (v - V)) 1| ≤ s) :
    (∫ x in {x | |(U (x - X)) 0| ≤ s ∧ |(U (x - X)) 1| ≤ d},
      ‖∫ v, Complex.exp (Complex.I * ((s ^ (-2 : ℤ) * Φ c x v : ℝ) : ℂ)) * f v‖ ^ 2) ≤
        (4 * B * Real.pi) * d * s ^ 3 * ∫ v, ‖f v‖ ^ 2 := by
  let q : Plane × Plane → ℂ := fun p =>
    Complex.exp (Complex.I * ((s ^ (-2 : ℤ) * Φ c p.1 p.2 : ℝ) : ℂ))
  have hφc : Continuous (fun p : Plane × Plane => Φ c p.1 p.2) :=
    hΦ.continuous.comp (continuous_const.prodMk continuous_id)
  have hqm : StronglyMeasurable q :=
    ((continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.mul hφc))).cexp).stronglyMeasurable
  have hqb (p : Plane × Plane) : ‖q p‖ ≤ 1 := by
    simp only [q, Complex.norm_exp_I_mul_ofReal, le_refl]
  have h := normal_strip_l2_of_kernel_bound U V X R hs hd hB b hbm hb hb1 hb0
    q hqm hqb hkernel f hf hfs
  have hJ : (∫ t, tangentDecay t) = Real.pi := integral_univ_inv_one_add_sq
  simpa only [hJ] using h

end Submission.Obl.br3_continuous_normal_strip_l2
