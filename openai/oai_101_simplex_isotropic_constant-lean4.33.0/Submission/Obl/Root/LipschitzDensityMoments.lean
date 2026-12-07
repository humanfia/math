import Mathlib
import Submission.Obl.Root.VectorDensityIBP

/-! Second moments discharge the integrability conditions of weak density IBP. -/

open Set MeasureTheory Filter
open scoped Topology BigOperators

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.Root.LipschitzDensityIBP

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "e" => fun i : Fin m => (PiLp.single 2 i (1 : ℝ) : E)

/-- A Lipschitz function preserves finite second moments on a finite measure. -/
theorem memLp_of_lipschitz {Y : Type*} [NormedAddCommGroup Y]
    {μ : Measure E} [IsFiniteMeasure μ] {f : E → Y} {K : NNReal}
    (hf : LipschitzWith K f) (h2 : MemLp (fun x : E => x) 2 μ) : MemLp f 2 μ := by
  have hh : MemLp (fun x => f x-f 0) 2 μ := h2.of_le_mul
    (hf.continuous.sub continuous_const).aestronglyMeasurable
    (Eventually.of_forall fun x => by simpa only [sub_zero] using hf.norm_sub_le x 0)
  convert! hh.add (memLp_const (f 0)) using 1
  ext x
  exact (sub_add_cancel (f x) (f 0)).symm

/-- On a finite density with a second moment, Lipschitz observables and a
Lipschitz score satisfy all weighted integrability requirements. -/
theorem weighted_integrability {H : E → E} {V : E → ℝ} {K D : NNReal}
    (hH : LipschitzWith K H) (hV : ContDiff ℝ 1 V)
    (hDV : LipschitzWith D (fderiv ℝ V))
    (hν : IsFiniteMeasure (volume.withDensity (fun y => ENNReal.ofReal (Real.exp (-V y)))))
    (h2 : MemLp (fun y : E => y) 2
      (volume.withDensity (fun y => ENNReal.ofReal (Real.exp (-V y))))) :
    Integrable (fun y => Real.exp (-V y)) volume ∧
    (∀ i, Integrable (fun y => H y i * Real.exp (-V y)) volume) ∧
    (∀ i, Integrable (fun y => Real.exp (-V y)*H y i*fderiv ℝ V y (e i)) volume) := by
  let ν : Measure E := volume.withDensity (fun y => ENNReal.ofReal (Real.exp (-V y)))
  have : IsFiniteMeasure ν := hν
  have hm : Measurable (fun y => ENNReal.ofReal (Real.exp (-V y))) :=
    hV.continuous.neg.rexp.measurable.ennreal_ofReal
  have hw (g : E → ℝ) : Integrable g ν ↔
      Integrable (fun y => Real.exp (-V y)*g y) volume := by
    change Integrable g (volume.withDensity _) ↔ _
    rw [integrable_withDensity_iff_integrable_smul' hm
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
  have hH2 := memLp_of_lipschitz (μ := ν) hH h2
  have hD2 := memLp_of_lipschitz (μ := ν) hDV h2
  refine ⟨?_, ?_, ?_⟩
  · simpa only [mul_one] using (hw (fun _ => 1)).mp (integrable_const (1 : ℝ))
  · intro i
    have hi : Integrable (fun y => H y i) ν :=
      (hH2.continuousLinearMap_comp (EuclideanSpace.proj i : E →L[ℝ] ℝ)).integrable
        (by norm_num)
    simpa only [mul_comm (H _ i) (Real.exp _)] using (hw _).mp hi
  · intro i
    have hHi : MemLp (fun y => H y i) 2 ν :=
      hH2.continuousLinearMap_comp (EuclideanSpace.proj i : E →L[ℝ] ℝ)
    have hDi : MemLp (fun y => fderiv ℝ V y (e i)) 2 ν :=
      hD2.continuousLinearMap_comp (ContinuousLinearMap.apply ℝ ℝ (e i))
    have hi := (hw _).mp (hHi.integrable_mul hDi)
    simpa only [Pi.mul_apply, mul_assoc] using hi

/-- The divergence identity with all growth integrability discharged. -/
theorem vector_potential_ibp_of_secondMoment {H : E → E} {V : E → ℝ} {K D : NNReal}
    (hH : LipschitzWith K H) (hV : ContDiff ℝ 1 V)
    (hDV : LipschitzWith D (fderiv ℝ V))
    (hν : IsFiniteMeasure (volume.withDensity (fun y => ENNReal.ofReal (Real.exp (-V y)))))
    (h2 : MemLp (fun y : E => y) 2
      (volume.withDensity (fun y => ENNReal.ofReal (Real.exp (-V y))))) :
    (∫ y, Real.exp (-V y) * ∑ i, fderiv ℝ H y (e i) i) =
      ∫ y, Real.exp (-V y) * fderiv ℝ V y (H y) := by
  obtain ⟨hρ,hHρ,hscore⟩ := weighted_integrability hH hV hDV hν h2
  exact vector_potential_ibp hH hV hρ hHρ hscore

end Submission.Obl.Root.LipschitzDensityIBP
