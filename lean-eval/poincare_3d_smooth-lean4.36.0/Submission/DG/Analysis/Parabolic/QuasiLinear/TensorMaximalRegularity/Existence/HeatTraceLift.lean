-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Parabolic/TimeSobolev/Bochner/FiniteCover.lean, DifferentialGeometry/Topology/Order/IntervalContinuation.lean, DifferentialGeometry/Analysis/Parabolic/TimeSobolev/Bochner/LocalSmallness.lean, DifferentialGeometry/Analysis/Parabolic/QuasiLinear/TensorMaximalRegularity/Solution/HeatEvolutionRestart.lean, DifferentialGeometry/Analysis/Parabolic/QuasiLinear/TensorMaximalRegularity/Existence/HeatTraceLift.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Submission.DG.Analysis.Integration.Lp.FiniteCover
import Submission.DG.Analysis.Parabolic.TimeSobolev.H1.Approximation.Slice
import Mathlib.Algebra.Order.Archimedean.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Order.Interval.Set.LinearOrder
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Submission.DG.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Solution.HeatEvolutionFinite
import Submission.DG.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Existence.LinearTimeDependentInclusion
import Submission.DG.Analysis.Parabolic.QuasiLinear.CrossScaleParabolicTraceContinuity
import Mathlib.Topology.UnitInterval

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Parabolic/TimeSobolev/Bochner/FiniteCover.lean ======
section


noncomputable section

open Set MeasureTheory Filter

namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev

private theorem measurePreserving_sub_timeMeasure_restrict
    {T c d : ℝ} (hI : Icc c d ⊆ Icc (0 : ℝ) T) :
    MeasurePreserving (fun t : ℝ => t - c)
      ((timeMeasure T).restrict (Icc c d)) (timeMeasure (d - c)) := by
  have hf : MeasurePreserving (MeasurableEquiv.addLeft c)
      (timeMeasure (d - c)) ((timeMeasure T).restrict (Icc c d)) :=
    measurePreserving_add_right_timeMeasure_restrict hI
  simpa only [MeasurableEquiv.symm_addLeft, MeasurableEquiv.coe_addLeft,
    sub_eq_add_neg, add_comm] using MeasurePreserving.symm (MeasurableEquiv.addLeft c) hf

namespace timeL2

variable {X Y ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Finite ι]

theorem exists_lift_of_finite_slices
    {T : ℝ} (J : X →L[ℝ] Y) (hJ : Function.Injective J) (F : timeL2 Y T)
    (c d : ι → ℝ) (hc : ∀ i, 0 ≤ c i) (hdT : ∀ i, d i ≤ T)
    (hcover : ∀ᵐ t ∂timeMeasure T, t ∈ ⋃ i, Icc (c i) (d i))
    (v : ∀ i, timeL2 X (d i - c i))
    (hv : ∀ i, J.compLpL 2 (timeMeasure (d i - c i)) (v i) =
      slice F (c i) (d i) (hc i) (hdT i)) :
    ∃ FH : timeL2 X T, J.compLpL 2 (timeMeasure T) FH = F ∧
      ∀ i, slice FH (c i) (d i) (hc i) (hdT i) = v i := by
  have hI (i : ι) : Icc (c i) (d i) ⊆ Icc (0 : ℝ) T :=
    fun t ht => ⟨(hc i).trans ht.1, ht.2.trans (hdT i)⟩
  let w (i : ι) : Lp X 2 ((timeMeasure T).restrict (Icc (c i) (d i))) :=
    Lp.compMeasurePreserving (fun t : ℝ => t - c i)
      (measurePreserving_sub_timeMeasure_restrict (hI i)) (v i)
  have hw (i : ι) : (fun t => w i t) =ᵐ[(timeMeasure T).restrict (Icc (c i) (d i))]
      fun t => v i (t - c i) :=
    Lp.coeFn_compMeasurePreserving (v i)
      (measurePreserving_sub_timeMeasure_restrict (hI i))
  have hproj (i : ι) : (fun t => J (w i t))
      =ᵐ[(timeMeasure T).restrict (Icc (c i) (d i))] fun t => F t := by
    have hlocal : (fun s => J (v i s)) =ᵐ[timeMeasure (d i - c i)]
        fun s => F (s + c i) := by
      have h := J.coeFn_compLpL (p := 2) (μ := timeMeasure (d i - c i)) (v i)
      rw [hv i] at h
      exact h.symm.trans (slice_coe F (c i) (d i) (hc i) (hdT i))
    have hpull := (measurePreserving_sub_timeMeasure_restrict (hI i)).quasiMeasurePreserving.ae_eq_comp
      hlocal
    filter_upwards [hw i, hpull] with t hwt hpt
    simpa only [Function.comp_apply, sub_add_cancel, hwt] using hpt
  obtain ⟨FH, hFH, hFHlocal⟩ := exists_lp_lift_of_finite_ae_cover hJ
    (fun i => Icc (c i) (d i)) (fun _ => measurableSet_Icc) hcover w hproj
  refine ⟨FH, ?_, ?_⟩
  · apply Lp.ext
    exact (J.coeFn_compLpL (p := 2) (μ := timeMeasure T) FH).trans hFH
  · intro i
    have hlocal : (fun t => FH t)
        =ᵐ[(timeMeasure T).restrict (Icc (c i) (d i))]
          fun t => v i (t - c i) := (hFHlocal i).trans (hw i)
    have hshift :=
      (measurePreserving_add_right_timeMeasure_restrict (hI i)).quasiMeasurePreserving.ae_eq_comp hlocal
    apply Lp.ext
    filter_upwards [slice_coe FH (c i) (d i) (hc i) (hdT i), hshift] with t hslice htranslated
    simpa only [Function.comp_apply, add_comm (c i), add_sub_cancel_right, hslice]
      using htranslated

end timeL2

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/TimeSobolev/Bochner/FiniteCover.lean ======

-- ====== begin DifferentialGeometry/Topology/Order/IntervalContinuation.lean ======
section


namespace Set

theorem mem_Icc_iff_exists_mem_Icc_adjacent
    {α : Type*} [LinearOrder α] {s : ℕ → α} (hs : Monotone s)
    {n : ℕ} (hn : 0 < n) {t : α} :
    t ∈ Icc (s 0) (s n) ↔ ∃ i < n, t ∈ Icc (s i) (s (i + 1)) := by
  constructor
  · have hcover : ∀ m : ℕ, t ∈ Icc (s 0) (s (m + 1)) →
        ∃ i < m + 1, t ∈ Icc (s i) (s (i + 1)) := by
      intro m
      induction m with
      | zero =>
          intro ht
          exact ⟨0, Nat.zero_lt_one, ht⟩
      | succ m ih =>
          intro ht
          by_cases htm : t ≤ s (m + 1)
          · obtain ⟨i, hi, hti⟩ := ih ⟨ht.1, htm⟩
            exact ⟨i, Nat.lt_succ_of_lt hi, hti⟩
          · exact ⟨m + 1, Nat.lt_succ_self _, ⟨(lt_of_not_ge htm).le, ht.2⟩⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact hcover m
  · rintro ⟨i, hi, ht⟩
    exact ⟨(hs (Nat.zero_le i)).trans ht.1, ht.2.trans (hs (Nat.succ_le_of_lt hi))⟩

theorem forall_mem_Icc_of_uniform_forward_propagation
    {α : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]
    [Archimedean α] {a b δ : α} {P : α → Prop} (hδ : 0 < δ) (ha : P a)
    (hstep : ∀ s ∈ Icc a b, P s → ∀ t ∈ Icc s (min (s + δ) b), P t) :
    ∀ t ∈ Icc a b, P t := by
  have hprefix : ∀ n : ℕ, ∀ t ∈ Icc a b, t ≤ a + n • δ → P t := by
    intro n
    induction n with
    | zero =>
        intro t ht hbound
        have hta : t = a := le_antisymm (by simpa using hbound) ht.1
        simpa only [hta] using ha
    | succ n ih =>
        intro t ht hbound
        by_cases hprev : t ≤ a + n • δ
        · exact ih t ht hprev
        · have hst : a + n • δ ≤ t := (lt_of_not_ge hprev).le
          have hs : a + n • δ ∈ Icc a b :=
            ⟨le_add_of_nonneg_right (nsmul_nonneg hδ.le n), hst.trans ht.2⟩
          apply hstep (a + n • δ) hs (ih _ hs le_rfl) t
          refine ⟨hst, le_min ?_ ht.2⟩
          simpa only [succ_nsmul, ← add_assoc] using hbound
  intro t ht
  obtain ⟨n, hn⟩ := Archimedean.arch (t - a) hδ
  apply hprefix n t ht
  calc
    t = (t - a) + a := (sub_add_cancel t a).symm
    _ ≤ n • δ + a := add_le_add hn le_rfl
    _ = a + n • δ := add_comm _ _

end Set
end
-- ====== end DifferentialGeometry/Topology/Order/IntervalContinuation.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/TimeSobolev/Bochner/LocalSmallness.lean ======
section


open MeasureTheory Set
open scoped ENNReal NNReal

private theorem exists_pos_eLpNorm_two_Icc_lt {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {T : ℝ} (hT : 0 < T)
    (hf : MemLp f 2 (volume.restrict (Icc 0 T))) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, δ ≤ T ∧ ∀ s t : ℝ, Icc s t ⊆ Icc 0 T → t - s ≤ δ →
      eLpNorm f 2 (volume.restrict (Icc s t)) < ENNReal.ofReal ε := by
  obtain ⟨η, hη, hsmall⟩ := hf.eLpNorm_indicator_le
    (by norm_num) (by norm_num) (ENNReal.ofReal_pos.mpr (half_pos hε))
  obtain ⟨r, hr, hrη⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hη
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  refine ⟨min (r : ℝ) T, lt_min hrpos hT, min_le_right _ _, ?_⟩
  intro s t hsub hlength
  have hmeasure : (volume.restrict (Icc 0 T)) (Icc s t) ≤ η := by
    calc
      (volume.restrict (Icc 0 T)) (Icc s t) ≤ volume (Icc s t) :=
        Measure.restrict_apply_le _ _
      _ = ENNReal.ofReal (t - s) := Real.volume_Icc
      _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal
        (hlength.trans (min_le_left _ _))
      _ ≤ η := by simpa only [ENNReal.ofReal_coe_nnreal] using hrη.le
  have hnorm := hsmall (Icc s t) measurableSet_Icc.nullMeasurableSet hmeasure
  rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Icc.nullMeasurableSet,
    Measure.restrict_restrict_of_subset hsub] at hnorm
  exact hnorm.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).2 (half_lt_self hε))

namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev

theorem exists_pos_l2_slice_contraction_lt {X : Type*} [NormedAddCommGroup X]
    {T : ℝ} (hT : 0 < T) (f : timeL2 X T) (C : ℝ≥0) (hC : (C : ℝ) < 1) :
    ∃ δ > 0, δ ≤ T ∧ ∀ a b : ℝ, ∀ ha : 0 ≤ a, ∀ hbT : b ≤ T,
      0 ≤ b - a → b - a ≤ δ →
        (C : ℝ) * (1 + (b - a)) + Real.sqrt (1 + (b - a)) *
          ‖timeL2.slice f a b ha hbT‖ < 1 := by
  let ε := (1 - (C : ℝ)) / 4
  have hgap : 0 < 1 - (C : ℝ) := sub_pos.mpr hC
  have hε : 0 < ε := by dsimp only [ε]; positivity
  obtain ⟨η, hη, hηT, hsmall⟩ :=
    exists_pos_eLpNorm_two_Icc_lt hT (Lp.memLp f) hε
  let δ := min η (min 1 ((1 - (C : ℝ)) / (4 * ((C : ℝ) + 1))))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  refine ⟨δ, hδ, (min_le_left _ _).trans hηT, ?_⟩
  intro a b ha hbT hd hdδ
  have hsub : Icc a b ⊆ Icc (0 : ℝ) T :=
    fun _ ht => ⟨ha.trans ht.1, ht.2.trans hbT⟩
  have hnorm := hsmall a b hsub (hdδ.trans (min_le_left _ _))
  have hmem : MemLp f 2 (volume.restrict (Icc a b)) :=
    (Lp.memLp f).mono_measure (Measure.restrict_mono hsub le_rfl)
  have hn : ‖timeL2.slice f a b ha hbT‖ < ε := by
    rw [timeL2.norm_slice_eq]
    have h := (ENNReal.toReal_lt_toReal hmem.eLpNorm_ne_top ENNReal.ofReal_ne_top).2 hnorm
    simpa only [ENNReal.toReal_ofReal hε.le] using h
  have hd1 : b - a ≤ 1 :=
    hdδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hdC : b - a ≤ (1 - (C : ℝ)) / (4 * ((C : ℝ) + 1)) :=
    hdδ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hCd : (C : ℝ) * (b - a) ≤ ε := by
    have hden : 0 < 4 * ((C : ℝ) + 1) := by positivity
    have hprod := (le_div_iff₀ hden).mp hdC
    have hCnonneg : 0 ≤ (C : ℝ) := C.coe_nonneg
    have hmulnonneg : 0 ≤ (C : ℝ) * (b - a) := mul_nonneg hCnonneg hd
    dsimp only [ε]
    nlinarith
  have hsqrt : Real.sqrt (1 + (b - a)) ≤ 2 := by
    apply Real.sqrt_le_iff.mpr
    constructor <;> linarith
  have hmul := mul_le_mul_of_nonneg_right hsqrt
    (norm_nonneg (timeL2.slice f a b ha hbT))
  dsimp only [ε] at hn hCd
  nlinarith

theorem exists_pos_l2_slice_contraction_lt_of_norm_sub_lt
    {X : Type*} [NormedAddCommGroup X] {T : ℝ} (hT : 0 < T)
    (f : timeL2 X T) (C : ℝ≥0) (hC : (C : ℝ) < 1) :
    ∃ δ > 0, δ ≤ T ∧ ∃ ε > 0, ∃ q ∈ Ico (0 : ℝ) 1,
      ∀ g : timeL2 X T, ‖g - f‖ < ε →
        ∀ a b : ℝ, ∀ ha : 0 ≤ a, ∀ hbT : b ≤ T,
          0 ≤ b - a → b - a ≤ δ →
            (C : ℝ) * (1 + (b - a)) + Real.sqrt (1 + (b - a)) *
              ‖timeL2.slice g a b ha hbT‖ ≤ q := by
  let D : ℝ≥0 := (1 + C) / 2
  have hD : (D : ℝ) = (1 + (C : ℝ)) / 2 := by simp [D]
  have hD1 : (D : ℝ) < 1 := by rw [hD]; linarith
  obtain ⟨η, hη, hηT, hsmall⟩ := exists_pos_l2_slice_contraction_lt hT f D hD1
  let δ := min η 1
  let ε := (1 - (C : ℝ)) / 8
  let q := (3 + (C : ℝ)) / 4
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hq : q ∈ Ico (0 : ℝ) 1 := by
    have hC0 := C.coe_nonneg
    dsimp only [q]
    constructor <;> linarith
  refine ⟨δ, lt_min hη zero_lt_one, (min_le_left _ _).trans hηT,
    ε, hε, q, hq, ?_⟩
  intro g hg a b ha hbT hd hdδ
  have hdη : b - a ≤ η := hdδ.trans (min_le_left _ _)
  have hd1 : b - a ≤ 1 := hdδ.trans (min_le_right _ _)
  have hbase := hsmall a b ha hbT hd hdη
  have hsub : Icc a b ⊆ Icc (0 : ℝ) T :=
    fun _ ht => ⟨ha.trans ht.1, ht.2.trans hbT⟩
  have hrestrict : volume.restrict (Icc a b) ≤ timeMeasure T :=
    Measure.restrict_mono hsub le_rfl
  have hnorm : ‖timeL2.slice (g - f) a b ha hbT‖ ≤ ‖g - f‖ := by
    rw [timeL2.norm_slice_eq, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.memLp (g - f)).eLpNorm_ne_top
      (eLpNorm_mono_measure (g - f) hrestrict)
  have hsplit : timeL2.slice g a b ha hbT =
      timeL2.slice f a b ha hbT + timeL2.slice (g - f) a b ha hbT := by
    rw [← timeL2.slice_add, add_sub_cancel]
  have hgnorm : ‖timeL2.slice g a b ha hbT‖ ≤
      ‖timeL2.slice f a b ha hbT‖ + ‖g - f‖ := by
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add le_rfl hnorm)
  have hsqrt : Real.sqrt (1 + (b - a)) ≤ 2 := by
    apply Real.sqrt_le_iff.mpr
    constructor <;> linarith
  have hmul : Real.sqrt (1 + (b - a)) * ‖timeL2.slice g a b ha hbT‖ ≤
      Real.sqrt (1 + (b - a)) *
        (‖timeL2.slice f a b ha hbT‖ + ‖g - f‖) :=
    mul_le_mul_of_nonneg_left hgnorm (Real.sqrt_nonneg _)
  have herror : Real.sqrt (1 + (b - a)) * ‖g - f‖ ≤ 2 * ‖g - f‖ :=
    mul_le_mul_of_nonneg_right hsqrt (norm_nonneg (g - f))
  have hgap : 0 ≤ (1 - (C : ℝ)) * (b - a) := by
    exact mul_nonneg (sub_pos.mpr hC).le hd
  rw [hD] at hbase
  dsimp only [ε] at hg
  dsimp only [q]
  nlinarith [hbase, hmul, herror]

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/TimeSobolev/Bochner/LocalSmallness.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/QuasiLinear/TensorMaximalRegularity/Solution/HeatEvolutionRestart.lean ======
section


noncomputable section

open MeasureTheory Set Filter
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear

open TensorHeatEquation TensorSpectral TimeSobolev MaximalRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
variable {g : SmoothRiemannianMetric I M} {r s : ℕ} {a T : ℝ}

theorem strongPair_eq_heatDuhamelEvolution (hT : 0 < T)
    (hc : IsCompactOperator (tensorResolventL2 (I := I) (M := M) g r s))
    (u₀ : TensorHs g r s (a + 1)) (F : timeL2 (TensorHs g r s a) T)
    (u : timeH1 (TensorHs g r s a) T)
    (field : timeL2 (TensorHs g r s (a + 2)) T)
    (htrace : timeH1.trace0 _ T u =
      tensorHsInclusion (g := g) (r := r) (s := s) (show a ≤ a + 1 by linarith) u₀)
    (hlink : timeL2Inclusion (g := g) (r := r) (s := s)
      (show a ≤ a + 2 by linarith) field = timeH1.toTimeL2 _ T u)
    (heq : timeH1.timeDeriv _ T u = timeScaleLaplacian a field + F) :
    field = heatDuhamelEvolutionField a hT u₀ F ∧
      u = heatDuhamelEvolution a hT u₀ F := by
  let ud := heatDuhamelEvolution a hT u₀ F
  let fd := heatDuhamelEvolutionField a hT u₀ F
  have hzeroTrace : timeH1.trace0 _ T (u - ud) = 0 := by
    rw [map_sub, htrace, heatDuhamelEvolution_trace0, sub_self]
  have hzeroLink : timeL2Inclusion (g := g) (r := r) (s := s)
      (show a ≤ a + 2 by linarith) (field - fd) =
        timeH1.toTimeL2 _ T (u - ud) := by
    rw [map_sub, map_sub, hlink, heatDuhamelEvolutionField_toTimeL2 hT hc]
  have hzeroEq : timeH1.timeDeriv _ T (u - ud) =
      timeScaleLaplacian a (field - fd) := by
    rw [map_sub, map_sub, heq, heatDuhamelEvolution_timeDeriv hT hc]
    abel
  obtain ⟨hu, hf⟩ := strongPair_zero hT (u - ud) (field - fd)
    hzeroTrace hzeroLink hzeroEq
  exact ⟨sub_eq_zero.mp hf, sub_eq_zero.mp hu⟩

variable {ι : Type*} [Fintype ι]

theorem strongPair_eq_heatDuhamelVectorEvolution (hT : 0 < T)
    (hc : IsCompactOperator (tensorResolventL2 (I := I) (M := M) g r s))
    (u₀ : PiLp 2 (fun _ : ι => TensorHs g r s (a + 1)))
    (F : timeL2 (PiLp 2 (fun _ : ι => TensorHs g r s a)) T)
    (u : timeH1 (PiLp 2 (fun _ : ι => TensorHs g r s a)) T)
    (field : timeL2 (PiLp 2 (fun _ : ι => TensorHs g r s (a + 2))) T)
    (htrace : timeH1.trace0 _ T u =
      ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
        (g := g) (r := r) (s := s) (show a ≤ a + 1 by linarith)) u₀)
    (hlink : (ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
        (g := g) (r := r) (s := s) (show a ≤ a + 2 by linarith))).compLpL
          2 (timeMeasure T) field = u.toFunL2)
    (heq : timeH1.timeDeriv _ T u =
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorScaleLaplacian
        (g := g) (r := r) (s := s) a)).compLpL 2 (timeMeasure T) field + F) :
    field = heatDuhamelVectorField hT u₀ F ∧
      u = heatDuhamelVectorEvolution hT u₀ F := by
  have hparts (i : ι) :
      Lp.piLpEquiv (𝕜 := ℝ) (timeMeasure T) field i =
        heatDuhamelEvolutionField a hT (u₀ i)
          (Lp.piLpEquiv (𝕜 := ℝ) (timeMeasure T) F i) ∧
      timeH1.piLpEquiv u i = heatDuhamelEvolution a hT (u₀ i)
        (Lp.piLpEquiv (𝕜 := ℝ) (timeMeasure T) F i) := by
    apply strongPair_eq_heatDuhamelEvolution hT hc
    · exact congrArg (fun x => x i) htrace
    · have h := congrArg (fun x => Lp.piLpEquiv (𝕜 := ℝ) (timeMeasure T) x i) hlink
      rw [Lp.piLpEquiv_compLpL] at h
      simpa only [ContinuousLinearMap.piLpMap_apply, timeH1.toTimeL2_apply,
        timeH1.piLpEquiv_toFunL2, timeL2Inclusion] using h
    · have h := congrArg (fun x => Lp.piLpEquiv (𝕜 := ℝ) (timeMeasure T) x i) heq
      rw [map_add, Lp.piLpEquiv_compLpL] at h
      exact h
  constructor
  · let e := Lp.piLpEquiv (𝕜 := ℝ)
      (X := fun _ : ι => TensorHs (I := I) (M := M) g r s (a + 2)) (timeMeasure T)
    have he : Function.Injective e := e.toEquiv.injective
    apply he
    change _ = e (e.symm _)
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact PiLp.ext fun i => (hparts i).1
  · apply timeH1.piLpEquiv.injective
    change _ = timeH1.piLpEquiv (timeH1.piLpEquiv.symm _)
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact PiLp.ext fun i => (hparts i).2

def heatDuhamelVectorTrace (hT : 0 < T)
    (hc : IsCompactOperator (tensorResolventL2 (I := I) (M := M) g r s))
    (u₀ : PiLp 2 (fun _ : ι => TensorHs g r s (a + 1)))
    (F : timeL2 (PiLp 2 (fun _ : ι => TensorHs g r s a)) T)
    (t : ℝ) : PiLp 2 (fun _ : ι => TensorHs g r s (a + 1)) :=
  WithLp.toLp 2 (fun i =>
    (strongCross (heatDuhamelEvolutionField a hT (u₀ i)
      (Lp.piLpEquiv (𝕜 := ℝ) (timeMeasure T) F i))
      (heatDuhamelEvolution a hT (u₀ i)
        (Lp.piLpEquiv (𝕜 := ℝ) (timeMeasure T) F i))
      (heatDuhamelEvolutionField_toTimeL2 hT hc (u₀ i)
        (Lp.piLpEquiv (𝕜 := ℝ) (timeMeasure T) F i))).repr t)

theorem heatDuhamelVectorTrace_inclusion (hT : 0 < T)
    (hc : IsCompactOperator (tensorResolventL2 (I := I) (M := M) g r s))
    (u₀ : PiLp 2 (fun _ : ι => TensorHs g r s (a + 1)))
    (F : timeL2 (PiLp 2 (fun _ : ι => TensorHs g r s a)) T)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
      (g := g) (r := r) (s := s) (show a ≤ a + 1 by linarith))
      (heatDuhamelVectorTrace hT hc u₀ F t) = (heatDuhamelVectorEvolution hT u₀ F).toFun t := by
  rw [heatDuhamelVectorEvolution, timeH1.piLpEquiv_symm_toFun _ ht]
  apply PiLp.ext
  intro i
  apply TensorHs.ext
  funext j
  change (tensorHsInclusion (g := g) (r := r) (s := s) (show a ≤ a + 1 by linarith)
    ((strongCross _ _ _).repr t)).coeff j = _
  rw [tensorHsInclusion_coeff_apply, CrossScaleField.repr_coeff _ hT ht]
  rfl

theorem heatDuhamelVectorEvolution_slice (hT : 0 < T)
    (hc : IsCompactOperator (tensorResolventL2 (I := I) (M := M) g r s))
    (u₀ : PiLp 2 (fun _ : ι => TensorHs g r s (a + 1)))
    (F : timeL2 (PiLp 2 (fun _ : ι => TensorHs g r s a)) T)
    {c d : ℝ} (hc0 : 0 ≤ c) (hcd : c < d) (hdT : d ≤ T) :
    timeL2.slice (heatDuhamelVectorField hT u₀ F) c d hc0 hdT =
        heatDuhamelVectorField (sub_pos.mpr hcd) (heatDuhamelVectorTrace hT hc u₀ F c)
          (timeL2.slice F c d hc0 hdT) ∧
      timeH1.slice (heatDuhamelVectorEvolution hT u₀ F) c d hc0 hdT =
        heatDuhamelVectorEvolution (sub_pos.mpr hcd) (heatDuhamelVectorTrace hT hc u₀ F c)
          (timeL2.slice F c d hc0 hdT) := by
  apply strongPair_eq_heatDuhamelVectorEvolution (sub_pos.mpr hcd) hc
  · change (heatDuhamelVectorEvolution hT u₀ F).toFun c = _
    exact (heatDuhamelVectorTrace_inclusion hT hc u₀ F ⟨hc0, hcd.le.trans hdT⟩).symm
  · rw [timeH1.slice_toFunL2, ← timeL2.slice_compLpL,
      heatDuhamelVectorField_toFunL2 hT hc]
  · change timeL2.slice (heatDuhamelVectorEvolution hT u₀ F).deriv c d hc0 hdT = _
    rw [show (heatDuhamelVectorEvolution hT u₀ F).deriv =
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorScaleLaplacian
        (g := g) (r := r) (s := s) a)).compLpL 2 (timeMeasure T)
          (heatDuhamelVectorField hT u₀ F) + F from
        heatDuhamelVectorEvolution_timeDeriv hT hc u₀ F,
      timeL2.slice_add, timeL2.slice_compLpL]

theorem heatDuhamelVectorEvolution_toFun_add (hT : 0 < T)
    (hc : IsCompactOperator (tensorResolventL2 (I := I) (M := M) g r s))
    (u₀ : PiLp 2 (fun _ : ι => TensorHs g r s (a + 1)))
    (F : timeL2 (PiLp 2 (fun _ : ι => TensorHs g r s a)) T)
    {c d t : ℝ} (hc0 : 0 ≤ c) (hcd : c < d) (hdT : d ≤ T)
    (ht : t ∈ Icc (0 : ℝ) (d - c)) :
    (heatDuhamelVectorEvolution hT u₀ F).toFun (c + t) =
      (heatDuhamelVectorEvolution (sub_pos.mpr hcd) (heatDuhamelVectorTrace hT hc u₀ F c)
        (timeL2.slice F c d hc0 hdT)).toFun t := by
  rw [← (heatDuhamelVectorEvolution_slice hT hc u₀ F hc0 hcd hdT).2]
  exact (timeH1.slice_toFun _ c d hc0 hdT ht).symm

theorem heatDuhamelVectorTrace_continuousOn (hT : 0 < T)
    (hc : IsCompactOperator (tensorResolventL2 (I := I) (M := M) g r s))
    (u₀ : PiLp 2 (fun _ : ι => TensorHs g r s (a + 1)))
    (F : timeL2 (PiLp 2 (fun _ : ι => TensorHs g r s a)) T) :
    ContinuousOn (heatDuhamelVectorTrace hT hc u₀ F) (Icc (0 : ℝ) T) :=
  (PiLp.continuous_toLp 2 _).comp_continuousOn
    (continuousOn_pi.mpr fun i =>
      (strongCross (heatDuhamelEvolutionField a hT (u₀ i)
        (Lp.piLpEquiv (𝕜 := ℝ) (timeMeasure T) F i))
        (heatDuhamelEvolution a hT (u₀ i)
          (Lp.piLpEquiv (𝕜 := ℝ) (timeMeasure T) F i))
        (heatDuhamelEvolutionField_toTimeL2 hT hc (u₀ i)
          (Lp.piLpEquiv (𝕜 := ℝ) (timeMeasure T) F i))).continuousOn_repr)

theorem heatDuhamelVectorTrace_initial (hT : 0 < T)
    (hc : IsCompactOperator (tensorResolventL2 (I := I) (M := M) g r s))
    (u₀ : PiLp 2 (fun _ : ι => TensorHs g r s (a + 1)))
    (F : timeL2 (PiLp 2 (fun _ : ι => TensorHs g r s a)) T) :
    heatDuhamelVectorTrace hT hc u₀ F 0 = u₀ := by
  have htrace := heatDuhamelVectorTrace_inclusion hT hc u₀ F ⟨le_rfl, hT.le⟩
  have hinitial : (heatDuhamelVectorEvolution hT u₀ F).toFun 0 =
      ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
        (g := g) (r := r) (s := s) (show a ≤ a + 1 by linarith)) u₀ := by
    rw [timeH1.toFun_zero]
    exact heatDuhamelVectorEvolution_trace0 hT u₀ F
  apply PiLp.ext
  intro i
  apply tensorHsInclusion_injective (show a ≤ a + 1 by linarith)
  exact congrArg (fun v => v i) (htrace.trans hinitial)

theorem heatDuhamelVectorTrace_toFun_add (hT : 0 < T)
    (hc : IsCompactOperator (tensorResolventL2 (I := I) (M := M) g r s))
    (u₀ : PiLp 2 (fun _ : ι => TensorHs g r s (a + 1)))
    (F : timeL2 (PiLp 2 (fun _ : ι => TensorHs g r s a)) T)
    {c d t : ℝ} (hc0 : 0 ≤ c) (hcd : c < d) (hdT : d ≤ T)
    (ht : t ∈ Icc (0 : ℝ) (d - c)) :
    heatDuhamelVectorTrace hT hc u₀ F (c + t) =
      heatDuhamelVectorTrace (sub_pos.mpr hcd) hc (heatDuhamelVectorTrace hT hc u₀ F c)
        (timeL2.slice F c d hc0 hdT) t := by
  have hct : c + t ∈ Icc (0 : ℝ) T := by
    constructor <;> linarith [ht.1, ht.2]
  have hold := heatDuhamelVectorTrace_inclusion hT hc u₀ F hct
  have hnew := heatDuhamelVectorTrace_inclusion (sub_pos.mpr hcd) hc
    (heatDuhamelVectorTrace hT hc u₀ F c) (timeL2.slice F c d hc0 hdT) ht
  have hfun := heatDuhamelVectorEvolution_toFun_add hT hc u₀ F hc0 hcd hdT ht
  apply PiLp.ext
  intro i
  apply tensorHsInclusion_injective (show a ≤ a + 1 by linarith)
  exact congrArg (fun v => v i) (hold.trans (hfun.trans hnew.symm))


variable {b : ℝ}

theorem heatDuhamelVectorEvolution_toFun_tensorHsInclusion
    (hab : a ≤ b) (hT : 0 < T)
    (hc : IsCompactOperator (tensorResolventL2 (I := I) (M := M) g r s))
    (u₀ : PiLp 2 (fun _ : ι => TensorHs g r s (b + 1)))
    (F : timeL2 (PiLp 2 (fun _ : ι => TensorHs g r s b)) T)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
      (g := g) (r := r) (s := s) hab)
      ((heatDuhamelVectorEvolution hT u₀ F).toFun t) =
      (heatDuhamelVectorEvolution hT
        (ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
          (g := g) (r := r) (s := s) (show a + 1 ≤ b + 1 by linarith)) u₀)
        ((ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
          (g := g) (r := r) (s := s) hab)).compLpL 2 (timeMeasure T) F)).toFun t := by
  let J₀ := ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
    (g := g) (r := r) (s := s) hab)
  let J₁ := ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
    (g := g) (r := r) (s := s) (show a + 1 ≤ b + 1 by linarith))
  let J₂ := ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
    (g := g) (r := r) (s := s) (show a + 2 ≤ b + 2 by linarith))
  let Ka := ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
    (g := g) (r := r) (s := s) (show a ≤ a + 2 by linarith))
  let Kb := ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
    (g := g) (r := r) (s := s) (show b ≤ b + 2 by linarith))
  let FH := F
  let FL := J₀.compLpL 2 (timeMeasure T) FH
  let UH := heatDuhamelVectorField hT u₀ FH
  let UL := heatDuhamelVectorField hT (J₁ u₀) FL
  let uH := heatDuhamelVectorEvolution hT u₀ FH
  let uL := heatDuhamelVectorEvolution hT (J₁ u₀) FL
  have hfield : J₂.compLpL 2 (timeMeasure T) UH = UL :=
    heatDuhamelVectorField_compLpL_tensorHsInclusion hab hT hc u₀ F
  have hhigh : Kb.compLpL 2 (timeMeasure T) UH = uH.toFunL2 :=
    heatDuhamelVectorField_toFunL2 hT hc u₀ FH
  have hlow : Ka.compLpL 2 (timeMeasure T) UL = uL.toFunL2 :=
    heatDuhamelVectorField_toFunL2 hT hc (J₁ u₀) FL
  have hfieldAe : UL =ᵐ[timeMeasure T] fun q => J₂ (UH q) := by
    rw [← hfield]
    exact J₂.coeFn_compLpL (p := 2) (μ := timeMeasure T) UH
  have hhighAe : uH.toFun =ᵐ[timeMeasure T] fun q => Kb (UH q) := by
    have hrep : uH.toFunL2 =ᵐ[timeMeasure T] uH.toFun :=
      coeFn_ofContinuousOn uH.continuousOn_toFun
    rw [← hhigh] at hrep
    exact hrep.symm.trans (Kb.coeFn_compLpL (p := 2) (μ := timeMeasure T) UH)
  have hlowAe : uL.toFun =ᵐ[timeMeasure T] fun q => Ka (UL q) := by
    have hrep : uL.toFunL2 =ᵐ[timeMeasure T] uL.toFun :=
      coeFn_ofContinuousOn uL.continuousOn_toFun
    rw [← hlow] at hrep
    exact hrep.symm.trans (Ka.coeFn_compLpL (p := 2) (μ := timeMeasure T) UL)
  have hae : (fun q => J₀ (uH.toFun q)) =ᵐ[timeMeasure T] uL.toFun := by
    filter_upwards [hfieldAe, hhighAe, hlowAe] with q hf hh hl
    rw [hh, hl, hf]
    apply PiLp.ext
    intro i
    apply TensorHs.ext
    rfl
  exact Measure.eqOn_Icc_of_ae_eq (μ := (volume : Measure ℝ)) (ne_of_lt hT) hae
    (J₀.continuous.comp_continuousOn uH.continuousOn_toFun) uL.continuousOn_toFun ht

theorem heatDuhamelVectorTrace_tensorHsInclusion
    (hab : a ≤ b) (hT : 0 < T)
    (hc : IsCompactOperator (tensorResolventL2 (I := I) (M := M) g r s))
    (u₀ : PiLp 2 (fun _ : ι => TensorHs g r s (b + 1)))
    (F : timeL2 (PiLp 2 (fun _ : ι => TensorHs g r s b)) T)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
      (g := g) (r := r) (s := s) (show a + 1 ≤ b + 1 by linarith))
      (heatDuhamelVectorTrace hT hc u₀ F t) =
      heatDuhamelVectorTrace hT hc
        (ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
          (g := g) (r := r) (s := s) (show a + 1 ≤ b + 1 by linarith)) u₀)
        ((ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
          (g := g) (r := r) (s := s) hab)).compLpL 2 (timeMeasure T) F) t := by
  let J₀ := ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
    (g := g) (r := r) (s := s) hab)
  let J₁ := ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
    (g := g) (r := r) (s := s) (show a + 1 ≤ b + 1 by linarith))
  let FL := J₀.compLpL 2 (timeMeasure T) F
  have hh := heatDuhamelVectorTrace_inclusion hT hc u₀ F ht
  have hl := heatDuhamelVectorTrace_inclusion hT hc (J₁ u₀) FL ht
  have hf := heatDuhamelVectorEvolution_toFun_tensorHsInclusion hab hT hc u₀ F ht
  have heq := (congrArg J₀ hh).trans (hf.trans hl.symm)
  apply PiLp.ext
  intro i
  apply tensorHsInclusion_injective (g := g) (r := r) (s := s)
    (show a ≤ a + 1 by linarith)
  apply TensorHs.ext
  funext j
  exact congrArg (fun v => (v i).coeff j) heq


end DifferentialGeometry.Analysis.Parabolic.QuasiLinear

end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/QuasiLinear/TensorMaximalRegularity/Solution/HeatEvolutionRestart.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/QuasiLinear/TensorMaximalRegularity/Existence/HeatTraceLift.lean ======
section


noncomputable section

open MeasureTheory Set Filter
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev

private theorem memLp_operator_add_timeMeasure
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {T c d : ℝ}
    (A : ℝ → X →L[ℝ] Y) (hA : MemLp A 2 (timeMeasure T))
    (hc : 0 ≤ c) (hd : d ≤ T) :
    MemLp (fun t => A (t + c)) 2 (timeMeasure (d - c)) :=
  MemLp.ae_eq ((timeL2.slice_coe (hA.toLp A) c d hc hd).trans
    (ae_add_right_timeMeasure hc hd hA.coeFn_toLp))
    (Lp.memLp (timeL2.slice (hA.toLp A) c d hc hd))

private theorem toLp_operator_add_eq_slice
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {T c d : ℝ}
    (A : ℝ → X →L[ℝ] Y) (hA : MemLp A 2 (timeMeasure T))
    (hc : 0 ≤ c) (hd : d ≤ T)
    (hshift : MemLp (fun t => A (t + c)) 2 (timeMeasure (d - c))) :
    hshift.toLp (fun t => A (t + c)) = timeL2.slice (hA.toLp A) c d hc hd := by
  apply Lp.ext
  exact hshift.coeFn_toLp.trans
    (((timeL2.slice_coe (hA.toLp A) c d hc hd).trans
      (ae_add_right_timeMeasure hc hd hA.coeFn_toLp)).symm)

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev

namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear

open TensorHeatEquation TensorSpectral TimeSobolev MaximalRegularity

variable {ι : Type*} [Fintype ι]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
variable {g : SmoothRiemannianMetric I M} {r s : ℕ} {a b T : ℝ}

private abbrev HsPi (q : ℝ) := PiLp 2 (fun _ : ι => TensorHs g r s q)

omit [NeZero (Module.finrank ℝ E)] in
private theorem heat_vector_forcing_equation_slice
    (hT : 0 < T)
    (hc : IsCompactOperator (tensorResolventL2 (I := I) (M := M) g r s))
    (u₀L : HsPi (a + 1)) (FL : timeL2 (HsPi a) T)
    (A2l : ℝ → HsPi (a + 2) →L[ℝ] HsPi a)
    (A1l : ℝ → HsPi (a + 1) →L[ℝ] HsPi a) (f0l : timeL2 (HsPi a) T)
    (hfLeq : ∀ᵐ t ∂timeMeasure T,
      FL t = A2l t (heatDuhamelVectorField hT u₀L FL t) +
        A1l t ((ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
          (g := g) (r := r) (s := s) (show a + 1 ≤ a + 2 by linarith)))
          (heatDuhamelVectorField hT u₀L FL t)) + f0l t)
    {c d : ℝ} (hc0 : 0 ≤ c) (hcd : c < d) (hdT : d ≤ T) :
    let vL := heatDuhamelVectorTrace hT hc u₀L FL c
    let Fs := timeL2.slice FL c d hc0 hdT
    let Us := heatDuhamelVectorField (sub_pos.mpr hcd) vL Fs
    ∀ᵐ t ∂timeMeasure (d - c),
      Fs t = A2l (t + c) (Us t) +
        A1l (t + c) ((ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
          (g := g) (r := r) (s := s) (show a + 1 ≤ a + 2 by linarith))) (Us t)) +
        timeL2.slice f0l c d hc0 hdT t := by
  intro vL Fs Us
  have hUs : timeL2.slice (heatDuhamelVectorField hT u₀L FL) c d hc0 hdT = Us :=
    (heatDuhamelVectorEvolution_slice hT hc u₀L FL hc0 hcd hdT).1
  have hUseq : Us =ᵐ[timeMeasure (d - c)]
      fun t => heatDuhamelVectorField hT u₀L FL (t + c) := by
    rw [← hUs]
    exact timeL2.slice_coe _ c d hc0 hdT
  filter_upwards [ae_add_right_timeMeasure hc0 hdT hfLeq,
    timeL2.slice_coe FL c d hc0 hdT, timeL2.slice_coe f0l c d hc0 hdT,
    hUseq] with t he hF hf hU
  change Fs t = FL (t + c) at hF
  rw [hF, hU, hf]
  exact he

omit [NeZero (Module.finrank ℝ E)] in
private theorem heat_vector_trace_eq_on_Icc_of_lift
    (hab : a ≤ b) (hT : 0 < T)
    (hc : IsCompactOperator (tensorResolventL2 (I := I) (M := M) g r s))
    (u₀L : HsPi (a + 1)) (FL : timeL2 (HsPi a) T)
    {c d : ℝ} (hc0 : 0 ≤ c) (hcd : c < d) (hdT : d ≤ T)
    (vH : HsPi (b + 1))
    (hvH : heatDuhamelVectorTrace hT hc u₀L FL c =
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
        (g := g) (r := r) (s := s) (show a + 1 ≤ b + 1 by linarith))) vH)
    (FH : timeL2 (HsPi b) (d - c))
    (hFH : timeL2.slice FL c d hc0 hdT =
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
        (g := g) (r := r) (s := s) hab)).compLpL 2 (timeMeasure (d - c)) FH) :
    ∀ t ∈ Icc c d,
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
        (g := g) (r := r) (s := s) (show a + 1 ≤ b + 1 by linarith)))
        (heatDuhamelVectorTrace (sub_pos.mpr hcd) hc vH FH (t - c)) =
        heatDuhamelVectorTrace hT hc u₀L FL t := by
  intro t ht
  have ht' : t - c ∈ Icc (0 : ℝ) (d - c) := by
    constructor <;> linarith [ht.1, ht.2]
  have htrace := heatDuhamelVectorTrace_tensorHsInclusion hab (sub_pos.mpr hcd)
    hc vH FH ht'
  rw [← hvH, ← hFH] at htrace
  have hrestart := heatDuhamelVectorTrace_toFun_add hT hc u₀L FL hc0 hcd hdT ht'
  have hct : c + (t - c) = t := by ring
  simpa only [hct] using htrace.trans hrestart.symm

theorem exists_heat_vector_trace_lift_on_Icc
    (hab : a ≤ b) (hT : 0 < T)
    (hc : IsCompactOperator (tensorResolventL2 (I := I) (M := M) g r s))
    (u₀L : HsPi (a + 1)) (FL : timeL2 (HsPi a) T)
    (A2h : ℝ → HsPi (b + 2) →L[ℝ] HsPi b)
    (hA2h : AEStronglyMeasurable A2h (timeMeasure T))
    (C2h : ℝ≥0) (hC2h : ∀ᵐ t ∂timeMeasure T, ‖A2h t‖ ≤ C2h)
    (A1h : ℝ → HsPi (b + 1) →L[ℝ] HsPi b)
    (hA1h : MemLp A1h 2 (timeMeasure T)) (f0h : timeL2 (HsPi b) T)
    (A2l : ℝ → HsPi (a + 2) →L[ℝ] HsPi a)
    (hA2l : AEStronglyMeasurable A2l (timeMeasure T))
    (C2l : ℝ≥0) (hC2l : ∀ᵐ t ∂timeMeasure T, ‖A2l t‖ ≤ C2l)
    (A1l : ℝ → HsPi (a + 1) →L[ℝ] HsPi a)
    (hA1l : MemLp A1l 2 (timeMeasure T)) (f0l : timeL2 (HsPi a) T)
    (hA2 : ∀ᵐ t ∂timeMeasure T, ∀ x,
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
        (g := g) (r := r) (s := s) hab)) (A2h t x) =
        A2l t ((ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
          (g := g) (r := r) (s := s) (show a + 2 ≤ b + 2 by linarith))) x))
    (hA1 : ∀ᵐ t ∂timeMeasure T, ∀ x,
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
        (g := g) (r := r) (s := s) hab)) (A1h t x) =
        A1l t ((ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
          (g := g) (r := r) (s := s) (show a + 1 ≤ b + 1 by linarith))) x))
    (hf0 : f0l = (ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
      (g := g) (r := r) (s := s) hab)).compLpL 2 (timeMeasure T) f0h)
    (hfLeq : ∀ᵐ t ∂timeMeasure T,
      FL t = A2l t (heatDuhamelVectorField hT u₀L FL t) +
        A1l t ((ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
          (g := g) (r := r) (s := s) (show a + 1 ≤ a + 2 by linarith)))
          (heatDuhamelVectorField hT u₀L FL t)) + f0l t)
    {c d : ℝ} (hc0 : 0 ≤ c) (hcd : c < d) (hdT : d ≤ T)
    (vH : HsPi (b + 1))
    (hvH : heatDuhamelVectorTrace hT hc u₀L FL c =
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
        (g := g) (r := r) (s := s) (show a + 1 ≤ b + 1 by linarith))) vH)
    (hsmallh : (C2h : ℝ) * (1 + (d - c)) + Real.sqrt (1 + (d - c)) *
      ‖timeL2.slice (hA1h.toLp A1h) c d hc0 hdT‖ < 1)
    (hsmalll : (C2l : ℝ) * (1 + (d - c)) + Real.sqrt (1 + (d - c)) *
      ‖timeL2.slice (hA1l.toLp A1l) c d hc0 hdT‖ < 1) :
    ∃ FH : timeL2 (HsPi b) (d - c),
      (∀ᵐ t ∂timeMeasure (d - c),
        FH t = A2h (t + c) (heatDuhamelVectorField (sub_pos.mpr hcd) vH FH t) +
          A1h (t + c) ((ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
            (g := g) (r := r) (s := s) (show b + 1 ≤ b + 2 by linarith)))
            (heatDuhamelVectorField (sub_pos.mpr hcd) vH FH t)) +
          timeL2.slice f0h c d hc0 hdT t) ∧
      timeL2.slice FL c d hc0 hdT =
        (ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
          (g := g) (r := r) (s := s) hab)).compLpL 2 (timeMeasure (d - c)) FH ∧
      ∀ t ∈ Icc c d,
        (ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
          (g := g) (r := r) (s := s) (show a + 1 ≤ b + 1 by linarith)))
          (heatDuhamelVectorTrace (sub_pos.mpr hcd) hc vH FH (t - c)) =
          heatDuhamelVectorTrace hT hc u₀L FL t := by
  let vL := heatDuhamelVectorTrace hT hc u₀L FL c
  let Fs := timeL2.slice FL c d hc0 hdT
  have hFsEq := heat_vector_forcing_equation_slice hT hc u₀L FL A2l A1l f0l
    hfLeq hc0 hcd hdT
  have hf0s : timeL2.slice f0l c d hc0 hdT =
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
        (g := g) (r := r) (s := s) hab)).compLpL 2 (timeMeasure (d - c))
          (timeL2.slice f0h c d hc0 hdT) := by
    rw [hf0, timeL2.slice_compLpL]
  have hshifth : MemLp (fun t => A1h (t + c)) 2 (timeMeasure (d - c)) :=
    memLp_operator_add_timeMeasure A1h hA1h hc0 hdT
  have hshiftl : MemLp (fun t => A1l (t + c)) 2 (timeMeasure (d - c)) :=
    memLp_operator_add_timeMeasure A1l hA1l hc0 hdT
  have hsmallh' : (C2h : ℝ) * (1 + (d - c)) + Real.sqrt (1 + (d - c)) *
      ‖hshifth.toLp (fun t => A1h (t + c))‖ < 1 := by
    rw [toLp_operator_add_eq_slice A1h hA1h hc0 hdT hshifth]
    exact hsmallh
  have hsmalll' : (C2l : ℝ) * (1 + (d - c)) + Real.sqrt (1 + (d - c)) *
      ‖hshiftl.toLp (fun t => A1l (t + c))‖ < 1 := by
    rw [toLp_operator_add_eq_slice A1l hA1l hc0 hdT hshiftl]
    exact hsmalll
  obtain ⟨FH, hFH, _⟩ := exists_unique_heat_vector_forcing_lift_of_l2_coefficients
    (ι := ι) (E := E) (H := H) (I := I) (M := M) (g := g)
    (r := r) (s := s) (a := a) (b := b) (T := d - c)
    hab (sub_pos.mpr hcd) vH vL hvH
    (fun t => A2h (t + c))
    (aestronglyMeasurable_add_timeMeasure (X := HsPi (b + 2) →L[ℝ] HsPi b) hA2h hc0 hdT)
    C2h (ae_add_right_timeMeasure hc0 hdT hC2h)
    (fun t => A1h (t + c)) hshifth (timeL2.slice f0h c d hc0 hdT) hsmallh'
    (fun t => A2l (t + c))
    (aestronglyMeasurable_add_timeMeasure (X := HsPi (a + 2) →L[ℝ] HsPi a) hA2l hc0 hdT)
    C2l (ae_add_right_timeMeasure hc0 hdT hC2l)
    (fun t => A1l (t + c)) hshiftl (timeL2.slice f0l c d hc0 hdT) hsmalll'
    (ae_add_right_timeMeasure hc0 hdT hA2) (ae_add_right_timeMeasure hc0 hdT hA1)
    hf0s Fs hFsEq
  exact ⟨FH, hFH.1, hFH.2,
    heat_vector_trace_eq_on_Icc_of_lift hab hT hc u₀L FL hc0 hcd hdT vH hvH FH hFH.2⟩

theorem exists_heat_vector_trace_lift_of_l2_coefficients
    (hab : a ≤ b) (hT : 0 < T)
    (hc : IsCompactOperator (tensorResolventL2 (I := I) (M := M) g r s))
    (u₀L : HsPi (a + 1)) (FL : timeL2 (HsPi a) T)
    (A2h : ℝ → HsPi (b + 2) →L[ℝ] HsPi b)
    (hA2h : AEStronglyMeasurable A2h (timeMeasure T))
    (C2h : ℝ≥0) (hC2h : ∀ᵐ t ∂timeMeasure T, ‖A2h t‖ ≤ C2h)
    (A1h : ℝ → HsPi (b + 1) →L[ℝ] HsPi b)
    (hA1h : MemLp A1h 2 (timeMeasure T)) (f0h : timeL2 (HsPi b) T)
    (A2l : ℝ → HsPi (a + 2) →L[ℝ] HsPi a)
    (hA2l : AEStronglyMeasurable A2l (timeMeasure T))
    (C2l : ℝ≥0) (hC2l : ∀ᵐ t ∂timeMeasure T, ‖A2l t‖ ≤ C2l)
    (A1l : ℝ → HsPi (a + 1) →L[ℝ] HsPi a)
    (hA1l : MemLp A1l 2 (timeMeasure T)) (f0l : timeL2 (HsPi a) T)
    (hA2 : ∀ᵐ t ∂timeMeasure T, ∀ x,
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
        (g := g) (r := r) (s := s) hab)) (A2h t x) =
        A2l t ((ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
          (g := g) (r := r) (s := s) (show a + 2 ≤ b + 2 by linarith))) x))
    (hA1 : ∀ᵐ t ∂timeMeasure T, ∀ x,
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
        (g := g) (r := r) (s := s) hab)) (A1h t x) =
        A1l t ((ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
          (g := g) (r := r) (s := s) (show a + 1 ≤ b + 1 by linarith))) x))
    (hf0 : f0l = (ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
      (g := g) (r := r) (s := s) hab)).compLpL 2 (timeMeasure T) f0h)
    (hfLeq : ∀ᵐ t ∂timeMeasure T,
      FL t = A2l t (heatDuhamelVectorField hT u₀L FL t) +
        A1l t ((ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
          (g := g) (r := r) (s := s) (show a + 1 ≤ a + 2 by linarith)))
          (heatDuhamelVectorField hT u₀L FL t)) + f0l t)
    (hC2h_lt : (C2h : ℝ) < 1) (hC2l_lt : (C2l : ℝ) < 1)
    (u₀H : HsPi (b + 1))
    (hu₀ : u₀L = (ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
      (g := g) (r := r) (s := s) (show a + 1 ≤ b + 1 by linarith))) u₀H) :
    ∀ t ∈ Icc (0 : ℝ) T, ∃ vH : HsPi (b + 1),
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
        (g := g) (r := r) (s := s) (show a + 1 ≤ b + 1 by linarith))) vH =
        heatDuhamelVectorTrace hT hc u₀L FL t := by
  obtain ⟨δh, hδh, _, hwindowh⟩ :=
    exists_pos_l2_slice_contraction_lt hT (hA1h.toLp A1h) C2h hC2h_lt
  obtain ⟨δl, hδl, _, hwindowl⟩ :=
    exists_pos_l2_slice_contraction_lt hT (hA1l.toLp A1l) C2l hC2l_lt
  let δ := min δh δl
  have hδ : 0 < δ := lt_min hδh hδl
  refine Set.forall_mem_Icc_of_uniform_forward_propagation (a := 0) (b := T) (δ := δ)
    (P := fun t => ∃ vH : HsPi (b + 1),
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
        (g := g) (r := r) (s := s) (show a + 1 ≤ b + 1 by linarith))) vH =
        heatDuhamelVectorTrace hT hc u₀L FL t) hδ ?_ ?_
  · refine ⟨u₀H, ?_⟩
    rw [heatDuhamelVectorTrace_initial]
    exact hu₀.symm
  · intro c hcI hPc t ht
    by_cases hcT : c < T
    · obtain ⟨vH, hvH⟩ := hPc
      let d := min (c + δ) T
      have hcd : c < d := lt_min (lt_add_of_pos_right c hδ) hcT
      have hdT : d ≤ T := min_le_right _ _
      have hDc : 0 ≤ d - c := sub_nonneg.mpr hcd.le
      have hDδ : d - c ≤ δ := by
        have h := min_le_left (c + δ) T
        dsimp only [d]
        linarith
      have hsmallh := hwindowh c d hcI.1 hdT hDc (hDδ.trans (min_le_left _ _))
      have hsmalll := hwindowl c d hcI.1 hdT hDc (hDδ.trans (min_le_right _ _))
      obtain ⟨FH, _, _, htrace⟩ := exists_heat_vector_trace_lift_on_Icc
        hab hT hc u₀L FL A2h hA2h C2h hC2h A1h hA1h f0h
        A2l hA2l C2l hC2l A1l hA1l f0l hA2 hA1 hf0 hfLeq
        hcI.1 hcd hdT vH hvH.symm hsmallh hsmalll
      exact ⟨heatDuhamelVectorTrace (sub_pos.mpr hcd) hc vH FH (t - c), htrace t ht⟩
    · have hcT' : c = T := le_antisymm hcI.2 (le_of_not_gt hcT)
      have htc : t = c := le_antisymm
        (ht.2.trans ((min_le_right _ _).trans hcT'.ge)) ht.1
      simpa only [htc] using hPc

theorem exists_heat_vector_forcing_lift_of_l2_coefficients
    (hab : a ≤ b) (hT : 0 < T)
    (hc : IsCompactOperator (tensorResolventL2 (I := I) (M := M) g r s))
    (u₀L : HsPi (a + 1)) (FL : timeL2 (HsPi a) T)
    (A2h : ℝ → HsPi (b + 2) →L[ℝ] HsPi b)
    (hA2h : AEStronglyMeasurable A2h (timeMeasure T))
    (C2h : ℝ≥0) (hC2h : ∀ᵐ t ∂timeMeasure T, ‖A2h t‖ ≤ C2h)
    (A1h : ℝ → HsPi (b + 1) →L[ℝ] HsPi b)
    (hA1h : MemLp A1h 2 (timeMeasure T)) (f0h : timeL2 (HsPi b) T)
    (A2l : ℝ → HsPi (a + 2) →L[ℝ] HsPi a)
    (hA2l : AEStronglyMeasurable A2l (timeMeasure T))
    (C2l : ℝ≥0) (hC2l : ∀ᵐ t ∂timeMeasure T, ‖A2l t‖ ≤ C2l)
    (A1l : ℝ → HsPi (a + 1) →L[ℝ] HsPi a)
    (hA1l : MemLp A1l 2 (timeMeasure T)) (f0l : timeL2 (HsPi a) T)
    (hA2 : ∀ᵐ t ∂timeMeasure T, ∀ x,
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
        (g := g) (r := r) (s := s) hab)) (A2h t x) =
        A2l t ((ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
          (g := g) (r := r) (s := s) (show a + 2 ≤ b + 2 by linarith))) x))
    (hA1 : ∀ᵐ t ∂timeMeasure T, ∀ x,
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
        (g := g) (r := r) (s := s) hab)) (A1h t x) =
        A1l t ((ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
          (g := g) (r := r) (s := s) (show a + 1 ≤ b + 1 by linarith))) x))
    (hf0 : f0l = (ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
      (g := g) (r := r) (s := s) hab)).compLpL 2 (timeMeasure T) f0h)
    (hfLeq : ∀ᵐ t ∂timeMeasure T,
      FL t = A2l t (heatDuhamelVectorField hT u₀L FL t) +
        A1l t ((ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
          (g := g) (r := r) (s := s) (show a + 1 ≤ a + 2 by linarith)))
          (heatDuhamelVectorField hT u₀L FL t)) + f0l t)
    (hC2h_lt : (C2h : ℝ) < 1) (hC2l_lt : (C2l : ℝ) < 1)
    (u₀H : HsPi (b + 1))
    (hu₀ : u₀L = (ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
      (g := g) (r := r) (s := s) (show a + 1 ≤ b + 1 by linarith))) u₀H) :
    ∃ FH : timeL2 (HsPi b) T,
      FL = (ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
        (g := g) (r := r) (s := s) hab)).compLpL 2 (timeMeasure T) FH := by
  classical
  have hpoint := exists_heat_vector_trace_lift_of_l2_coefficients
    hab hT hc u₀L FL A2h hA2h C2h hC2h A1h hA1h f0h
    A2l hA2l C2l hC2l A1l hA1l f0l hA2 hA1 hf0 hfLeq hC2h_lt hC2l_lt u₀H hu₀
  obtain ⟨δh, hδh, _, hwindowh⟩ :=
    exists_pos_l2_slice_contraction_lt hT (hA1h.toLp A1h) C2h hC2h_lt
  obtain ⟨δl, hδl, _, hwindowl⟩ :=
    exists_pos_l2_slice_contraction_lt hT (hA1l.toLp A1l) C2l hC2l_lt
  let δ := min δh δl
  have hδ : 0 < δ := lt_min hδh hδl
  let grid (i : ℕ) : ℝ := Set.Icc.addNSMul hT.le δ i
  have hgrid0 : grid 0 = 0 := Set.Icc.addNSMul_zero hT.le
  have hmono : Monotone grid := Set.Icc.monotone_addNSMul hT.le hδ.le
  obtain ⟨n, hn⟩ := Set.Icc.addNSMul_eq_right hT.le hδ
  have hgridN : grid (n + 1) = T := hn _ (Nat.le_succ n)
  let c (i : Fin (n + 1)) := grid i.val
  let d (i : Fin (n + 1)) := grid (i.val + 1)
  have hc0 (i : Fin (n + 1)) : 0 ≤ c i := (Set.Icc.addNSMul hT.le δ i.val).property.1
  have hdT (i : Fin (n + 1)) : d i ≤ T :=
    (Set.Icc.addNSMul hT.le δ (i.val + 1)).property.2
  have hcd (i : Fin (n + 1)) : c i ≤ d i := hmono (Nat.le_succ i.val)
  have hlength (i : Fin (n + 1)) : d i - c i ≤ δ := by
    have h := Set.Icc.abs_sub_addNSMul_le hT.le hδ.le
      (t := Set.Icc.addNSMul hT.le δ (i.val + 1)) i.val
      ⟨hmono (Nat.le_succ i.val), le_rfl⟩
    exact (le_abs_self (d i - c i)).trans h
  let J : HsPi b →L[ℝ] HsPi a :=
    ContinuousLinearMap.piLpMap 2 (fun _ : ι => tensorHsInclusion
      (g := g) (r := r) (s := s) hab)
  have hJ : Function.Injective J := by
    intro x y hxy
    apply PiLp.ext
    intro i
    apply tensorHsInclusion_injective hab
    exact congrArg (fun v => v i) hxy
  have hlocal (i : Fin (n + 1)) : ∃ v : timeL2 (HsPi b) (d i - c i),
      J.compLpL 2 (timeMeasure (d i - c i)) v =
        timeL2.slice FL (c i) (d i) (hc0 i) (hdT i) := by
    by_cases hpos : c i < d i
    · obtain ⟨vH, hvH⟩ := hpoint (c i) ⟨hc0 i, (hcd i).trans (hdT i)⟩
      have hsmallh := hwindowh (c i) (d i) (hc0 i) (hdT i)
        (sub_nonneg.mpr (hcd i)) ((hlength i).trans (min_le_left _ _))
      have hsmalll := hwindowl (c i) (d i) (hc0 i) (hdT i)
        (sub_nonneg.mpr (hcd i)) ((hlength i).trans (min_le_right _ _))
      obtain ⟨FH, _, hFH, _⟩ := exists_heat_vector_trace_lift_on_Icc
        hab hT hc u₀L FL A2h hA2h C2h hC2h A1h hA1h f0h
        A2l hA2l C2l hC2l A1l hA1l f0l hA2 hA1 hf0 hfLeq
        (hc0 i) hpos (hdT i) vH hvH.symm hsmallh hsmalll
      exact ⟨FH, hFH.symm⟩
    · have heq : d i = c i := le_antisymm (le_of_not_gt hpos) (hcd i)
      refine ⟨0, ?_⟩
      rw [map_zero]
      apply Lp.ext
      simp [timeMeasure, heq, Filter.EventuallyEq]
  choose v hv using hlocal
  have hcover : ∀ᵐ t ∂timeMeasure T,
      t ∈ ⋃ i : Fin (n + 1), Icc (c i) (d i) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
    have ht' : t ∈ Icc (grid 0) (grid (n + 1)) := by
      simpa only [hgrid0, hgridN] using ht
    obtain ⟨i, hi, hti⟩ :=
      (Set.mem_Icc_iff_exists_mem_Icc_adjacent hmono (Nat.succ_pos n)).mp ht'
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hti⟩
  obtain ⟨FH, hFH, _⟩ := timeL2.exists_lift_of_finite_slices
    J hJ FL c d hc0 hdT hcover v hv
  exact ⟨FH, hFH.symm⟩

end DifferentialGeometry.Analysis.Parabolic.QuasiLinear

end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/QuasiLinear/TensorMaximalRegularity/Existence/HeatTraceLift.lean ======
