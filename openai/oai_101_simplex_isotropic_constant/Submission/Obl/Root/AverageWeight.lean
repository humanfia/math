import Submission.Obl.Root.AverageDerivative

open Set MeasureTheory Filter
open scoped Topology ENNReal

namespace Submission.Obl.Root.WeakMongeAmpere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

noncomputable def averagedWeight (V : E → ℝ) (F : E → E) (J : E → E →L[ℝ] E)
    (h : E) (ε : ℝ) (x : E) : ℝ≥0∞ :=
  ENNReal.ofReal (|(averageJacobian J h ε x).det| * Real.exp (-V (averageMap F h ε x)))

lemma averageMap_measurable {F : E → E} (hF : Measurable F) (h : E) (ε : ℝ) :
    Measurable (averageMap F h ε) := by
  unfold averageMap
  fun_prop

lemma averageJacobian_aestronglyMeasurable {J : E → E →L[ℝ] E}
    (hJ : AEStronglyMeasurable J volume) (h : E) (ε : ℝ) :
    AEStronglyMeasurable (averageJacobian J h ε) volume := by
  have hp := hJ.comp_measurePreserving (measurePreserving_add_right volume h)
  have hm := hJ.comp_measurePreserving (measurePreserving_add_right volume (-h))
  convert! (hp.add hm).const_smul ((2+ε)⁻¹) using 1
  ext x
  simp only [averageJacobian,Function.comp_apply,Pi.smul_apply,Pi.add_apply,sub_eq_add_neg]

lemma averagedWeight_aemeasurable {V : E → ℝ} (hV : Measurable V)
    {F : E → E} (hF : Measurable F) {J : E → E →L[ℝ] E}
    (hJ : AEStronglyMeasurable J volume) (h : E) (ε : ℝ) :
    AEMeasurable (averagedWeight V F J h ε) volume := by
  have hdet := ContinuousLinearMap.continuous_det.measurable.comp_aemeasurable
    (averageJacobian_aestronglyMeasurable hJ h ε).aemeasurable
  have htarget := (hV.comp (averageMap_measurable hF h ε)).neg.exp
  exact (hdet.abs.mul htarget.aemeasurable).ennreal_ofReal

lemma averagedWeight_tendsto {V : E → ℝ} (hV : Continuous V)
    (F : E → E) (J : E → E →L[ℝ] E) (h x : E)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => averagedWeight V F J h (ε n) x) atTop
      (𝓝 (averagedWeight V F J h 0 x)) := by
  have hdet := (ContinuousLinearMap.continuous_det.tendsto
    (averageJacobian J h 0 x)).comp (averageJacobian_tendsto (J := J) (h := h) (x := x) hε)
  have ht := (Real.continuous_exp.tendsto _).comp
    (((hV.tendsto (averageMap F h 0 x)).comp (averageMap_tendsto hε)).neg)
  exact ENNReal.tendsto_ofReal (hdet.abs.mul ht)

end Submission.Obl.Root.WeakMongeAmpere
