-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Integration/Measure/Parametric/Composition.lean, DifferentialGeometry/Analysis/Integration/Lp/Operator.lean, DifferentialGeometry/Analysis/Parabolic/TimeSobolev/Operator/Basic.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
import Submission.DG.Analysis.Parabolic.TimeSobolev.Bochner.L2

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Integration/Measure/Parametric/Composition.lean ======
section


set_option autoImplicit false

open Filter Set
open scoped Topology

namespace MeasureTheory

theorem aestronglyMeasurable_apply_of_ae_continuous
    {α β γ : Type*} [MeasurableSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] [TopologicalSpace.PseudoMetrizableSpace γ] {μ : Measure α}
    {F : α → β → γ} (hF : ∀ y, AEStronglyMeasurable (fun a => F a y) μ)
    (hcont : ∀ᵐ a ∂μ, Continuous (F a)) {f : α → β} (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun a => F a (f a)) μ := by
  classical
  cases isEmpty_or_nonempty α with
  | inl hα =>
    let := hα
    exact StronglyMeasurable.of_subsingleton_dom.aestronglyMeasurable
  | inr hα =>
    let : Nonempty β := ⟨f (Classical.choice hα)⟩
    have hs (s : SimpleFunc α β) : AEStronglyMeasurable (fun a => F a (s a)) μ := by
      induction s with
      | const y => exact hF y
      | @pcw s t A hA hs ht =>
        have hh := AEStronglyMeasurable.piecewise hA.nullMeasurableSet hs.restrict ht.restrict
        simpa only [SimpleFunc.coe_piecewise, Set.apply_piecewise] using hh
    apply aestronglyMeasurable_of_tendsto_ae (u := atTop)
      (fun n => hs (hf.stronglyMeasurable_mk.approx n))
    filter_upwards [hf.ae_eq_mk, hcont] with a ha hca
    rw [ha]
    exact (hca.tendsto _).comp (hf.stronglyMeasurable_mk.tendsto_approx a)

end MeasureTheory
end
-- ====== end DifferentialGeometry/Analysis/Integration/Measure/Parametric/Composition.lean ======

-- ====== begin DifferentialGeometry/Analysis/Integration/Lp/Operator.lean ======
section


set_option autoImplicit false

open Filter
open scoped ENNReal NNReal

namespace MeasureTheory

variable {α 𝕜 E F : Type*} [MeasurableSpace α] [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {μ : Measure α} {p : ℝ≥0∞}

theorem MemLp.clm_apply_of_bound {f : α → E} (hf : MemLp f p μ)
    (A : α → E →L[𝕜] F)
    (hA : ∀ v, AEStronglyMeasurable (fun a => A a v) μ)
    {C : ℝ} (hC : ∀ᵐ a ∂μ, ‖A a‖ ≤ C) :
    MemLp (fun a => A a (f a)) p μ := by
  have hm := aestronglyMeasurable_apply_of_ae_continuous hA
    (Filter.Eventually.of_forall (fun a => (A a).continuous)) hf.aestronglyMeasurable
  apply MemLp.of_le_mul (c := C) hf hm
  filter_upwards [hC] with a ha
  exact ((A a).le_opNorm (f a)).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))

variable [Fact (1 ≤ p)]

noncomputable def Lp.multiplicationOperator
    (A : α → E →L[𝕜] F)
    (hA : ∀ v, AEStronglyMeasurable (fun a => A a v) μ)
    (C : ℝ≥0) (hC : ∀ᵐ a ∂μ, ‖A a‖ ≤ (C : ℝ)) :
    Lp E p μ →L[𝕜] Lp F p μ := by
  let M : Lp E p μ → Lp F p μ := fun f =>
    ((Lp.memLp f).clm_apply_of_bound A hA hC).toLp (fun a => A a (f a))
  have hM (f : Lp E p μ) : M f =ᵐ[μ] fun a => A a (f a) :=
    ((Lp.memLp f).clm_apply_of_bound A hA hC).coeFn_toLp
  let L : Lp E p μ →ₗ[𝕜] Lp F p μ := {
    toFun := M
    map_add' := fun f g => by
      apply Lp.ext
      filter_upwards [hM (f + g), hM f, hM g, Lp.coeFn_add f g, Lp.coeFn_add (M f) (M g)]
        with a hfg hf hg hfgin hfgout
      rw [hfg, hfgout, hfgin]
      simp only [Pi.add_apply]
      rw [hf, hg, map_add]
    map_smul' := fun c f => by
      apply Lp.ext
      filter_upwards [hM (c • f), hM f, Lp.coeFn_smul c f, Lp.coeFn_smul c (M f)]
        with a hcf hf hcfin hcfout
      simp only [RingHom.id_apply]
      rw [hcf, hcfout, hcfin]
      simp only [Pi.smul_apply]
      rw [hf, map_smul] }
  apply L.mkContinuous (C : ℝ)
  intro f
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hM f, hC] with a hfa ha
  change ‖M f a‖ ≤ _
  rw [hfa]
  exact ((A a).le_opNorm (f a)).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))

theorem Lp.multiplicationOperator_apply_ae
    (A : α → E →L[𝕜] F)
    (hA : ∀ v, AEStronglyMeasurable (fun a => A a v) μ)
    (C : ℝ≥0) (hC : ∀ᵐ a ∂μ, ‖A a‖ ≤ (C : ℝ)) (f : Lp E p μ) :
    Lp.multiplicationOperator A hA C hC f =ᵐ[μ] fun a => A a (f a) :=
  ((Lp.memLp f).clm_apply_of_bound A hA hC).coeFn_toLp

theorem Lp.multiplicationOperator_norm_le
    (A : α → E →L[𝕜] F)
    (hA : ∀ v, AEStronglyMeasurable (fun a => A a v) μ)
    (C : ℝ≥0) (hC : ∀ᵐ a ∂μ, ‖A a‖ ≤ (C : ℝ)) :
    ‖Lp.multiplicationOperator (p := p) A hA C hC‖ ≤ (C : ℝ) := by
  apply ContinuousLinearMap.opNorm_le_bound _ C.coe_nonneg
  intro f
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.multiplicationOperator_apply_ae A hA C hC f, hC] with a hfa ha
  rw [hfa]
  exact ((A a).le_opNorm (f a)).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))


theorem Lp.multiplicationOperator_congr
    {A B : α → E →L[𝕜] F}
    (hA : ∀ v, AEStronglyMeasurable (fun a => A a v) μ)
    (hB : ∀ v, AEStronglyMeasurable (fun a => B a v) μ)
    {C D : ℝ≥0} (hC : ∀ᵐ a ∂μ, ‖A a‖ ≤ (C : ℝ))
    (hD : ∀ᵐ a ∂μ, ‖B a‖ ≤ (D : ℝ)) (hAB : A =ᵐ[μ] B) :
    Lp.multiplicationOperator (p := p) A hA C hC =
      Lp.multiplicationOperator B hB D hD := by
  ext1 f
  apply Lp.ext
  filter_upwards [Lp.multiplicationOperator_apply_ae A hA C hC f,
    Lp.multiplicationOperator_apply_ae B hB D hD f, hAB] with a ha hb hab
  rw [ha, hb, hab]

theorem Lp.multiplicationOperator_const (A : E →L[𝕜] F) :
    Lp.multiplicationOperator (μ := μ) (p := p) (fun _ => A)
      (fun _ => aestronglyMeasurable_const) ‖A‖₊ (Filter.Eventually.of_forall (fun _ => le_rfl)) =
        A.compLpL p μ := by
  ext1 f
  apply Lp.ext
  exact (Lp.multiplicationOperator_apply_ae (fun _ => A)
    (fun _ => aestronglyMeasurable_const) ‖A‖₊
      (Filter.Eventually.of_forall (fun _ => le_rfl)) f).trans (A.coeFn_compLpL f).symm

end MeasureTheory
end
-- ====== end DifferentialGeometry/Analysis/Integration/Lp/Operator.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/TimeSobolev/Operator/Basic.lean ======
section


set_option autoImplicit false

noncomputable section

open MeasureTheory

namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {T : ℝ}

theorem memLp_timeOp
    (A : ℝ → X →L[ℝ] Y)
    (hA : AEStronglyMeasurable A (timeMeasure T))
    (C : NNReal) (hC : ∀ᵐ t ∂timeMeasure T, ‖A t‖ ≤ (C : ℝ))
    (f : timeL2 X T) :
    MemLp (fun t => A t (f t)) 2 (timeMeasure T) :=
  (Lp.memLp f).clm_apply_of_bound A (fun v => hA.apply_continuousLinearMap v) hC

noncomputable def timeOp
    (A : ℝ → X →L[ℝ] Y)
    (hA : AEStronglyMeasurable A (timeMeasure T))
    (C : NNReal) (hC : ∀ᵐ t ∂timeMeasure T, ‖A t‖ ≤ (C : ℝ)) :
    timeL2 X T →L[ℝ] timeL2 Y T :=
  Lp.multiplicationOperator A (fun v => hA.apply_continuousLinearMap v) C hC

theorem timeOp_apply_ae
    (A : ℝ → X →L[ℝ] Y)
    (hA : AEStronglyMeasurable A (timeMeasure T))
    (C : NNReal) (hC : ∀ᵐ t ∂timeMeasure T, ‖A t‖ ≤ (C : ℝ))
    (f : timeL2 X T) :
    timeOp A hA C hC f =ᵐ[timeMeasure T] fun t => A t (f t) :=
  Lp.multiplicationOperator_apply_ae A (fun v => hA.apply_continuousLinearMap v) C hC f

theorem timeOp_norm_le
    (A : ℝ → X →L[ℝ] Y)
    (hA : AEStronglyMeasurable A (timeMeasure T))
    (C : NNReal) (hC : ∀ᵐ t ∂timeMeasure T, ‖A t‖ ≤ (C : ℝ)) :
    ‖timeOp A hA C hC‖ ≤ (C : ℝ) :=
  Lp.multiplicationOperator_norm_le A (fun v => hA.apply_continuousLinearMap v) C hC

theorem timeOp_sub
    (A B : ℝ → X →L[ℝ] Y)
    (hA : AEStronglyMeasurable A (timeMeasure T))
    (hB : AEStronglyMeasurable B (timeMeasure T))
    (CA CB C : NNReal)
    (hCA : ∀ᵐ t ∂timeMeasure T, ‖A t‖ ≤ (CA : ℝ))
    (hCB : ∀ᵐ t ∂timeMeasure T, ‖B t‖ ≤ (CB : ℝ))
    (hC : ∀ᵐ t ∂timeMeasure T, ‖A t - B t‖ ≤ (C : ℝ)) :
    timeOp A hA CA hCA - timeOp B hB CB hCB =
      timeOp (fun t ↦ A t - B t) (hA.sub hB) C hC := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (timeOp A hA CA hCA f) (timeOp B hB CB hCB f),
    timeOp_apply_ae A hA CA hCA f, timeOp_apply_ae B hB CB hCB f,
    timeOp_apply_ae (fun t ↦ A t - B t) (hA.sub hB) C hC f]
    with t hsub hAf hBf hDf
  change ((timeOp A hA CA hCA f - timeOp B hB CB hCB f : timeL2 Y T) : ℝ → Y) t = _
  rw [hsub, Pi.sub_apply, hAf, hBf, hDf, sub_apply]

theorem timeOp_sub_norm_le
    (A B : ℝ → X →L[ℝ] Y)
    (hA : AEStronglyMeasurable A (timeMeasure T))
    (hB : AEStronglyMeasurable B (timeMeasure T))
    (CA CB C : NNReal)
    (hCA : ∀ᵐ t ∂timeMeasure T, ‖A t‖ ≤ (CA : ℝ))
    (hCB : ∀ᵐ t ∂timeMeasure T, ‖B t‖ ≤ (CB : ℝ))
    (hC : ∀ᵐ t ∂timeMeasure T, ‖A t - B t‖ ≤ (C : ℝ)) :
    ‖timeOp A hA CA hCA - timeOp B hB CB hCB‖ ≤ (C : ℝ) := by
  rw [timeOp_sub A B hA hB CA CB C hCA hCB hC]
  exact timeOp_norm_le _ _ C hC


end DifferentialGeometry.Analysis.Parabolic.TimeSobolev
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/TimeSobolev/Operator/Basic.lean ======
