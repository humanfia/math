import Submission.Obl.Surgery__sphericalTetrahedronSignedCount.GenericTargets

/-!
# Null sets in the spherical ratio coordinates

Off the equator, divide the three imaginary coordinates by the real
coordinate. The resulting measure on three-space is absolutely continuous
with respect to volume. This follows from Fubini on the radial cone.
-/

namespace Submission.Obl.Surgery__sphericalTetrahedronSignedCount

open Submission.Lib.TetrahedronIntegral
open Set Filter MeasureTheory Topology
open scoped Pointwise

noncomputable section

abbrev Triple := Fin 3 → ℝ

def ratios (v : E) (j : Fin 3) : ℝ := v j.succ / v 0

theorem measurable_ratios : Measurable ratios := by unfold ratios; fun_prop

theorem ratios_smul {c : ℝ} (hc : c ≠ 0) (v : E) : ratios (c • v) = ratios v := by
  ext i
  simp [ratios, mul_div_mul_left, hc]

private theorem null_ratio_preimage {S : Set Triple} (hs : MeasurableSet S) (h0 : volume S = 0) :
    volume (ratios ⁻¹' S) = 0 := by
  let e : (Fin 4 → ℝ) ≃ᵐ (ℝ × Triple) := MeasurableEquiv.piFinSuccAbove _ 0
  have hm : MeasurePreserving e.symm := (volume_preserving_piFinSuccAbove (fun _ : Fin 4 ↦ ℝ) 0).symm
  let F (z : ℝ × Triple) : E := WithLp.toLp 2 (e.symm z)
  have hF : MeasurePreserving F := (PiLp.volume_preserving_toLp (Fin 4)).comp hm
  rw [← hF.measure_preimage (measurable_ratios hs).nullMeasurableSet]
  apply Measure.measure_prod_null_of_ae_null (hF.measurable (measurable_ratios hs))
  have hc0 : ∀ᵐ c : ℝ, c ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton 0)
  filter_upwards [hc0] with c hc
  have he (w : Triple) : ratios (F (c,w)) = c⁻¹ • w := by
    ext j
    change (Fin.insertNth (α := fun _ : Fin 4 ↦ ℝ) 0 c w j.succ) /
      (Fin.insertNth (α := fun _ : Fin 4 ↦ ℝ) 0 c w 0) = _
    simp [Fin.insertNth_zero', div_eq_inv_mul]
  exact measure_mono_null (fun w (hw : ratios (F (c,w)) ∈ S) ↦ show c⁻¹ • w ∈ S from he w ▸ hw)
    ((Measure.quasiMeasurePreserving_smul (volume : Measure Triple) (inv_ne_zero hc)).preimage_null h0)

/-- Linear ratio coordinates transfer null sets to the actual sphere measure. -/
theorem ratios_quasiMeasurePreserving :
    QuasiMeasurePreserving (fun y : Sphere ↦ ratios y.val) sphereMeasure volume := by
  have hm : Measurable (fun y : Sphere ↦ ratios y.val) := measurable_ratios.comp measurable_subtype_coe
  refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun S hs h0 ↦ ?_⟩
  rw [Measure.map_apply hm hs, Measure.toSphere_apply' _ (hm hs)]
  apply mul_eq_zero.mpr ∘ Or.inr
  apply measure_mono_null _ (null_ratio_preimage hs h0)
  rintro _ ⟨r,hr,_,⟨u,hu,rfl⟩,rfl⟩
  change ratios (r • u.val) ∈ S
  rwa [ratios_smul hr.1.ne']

private theorem ac_pi_fin {B : Type*} [MeasurableSpace B]
    {μ ν : Measure B} [SigmaFinite μ] [SigmaFinite ν] (h : μ ≪ ν) (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ μ) ≪ Measure.pi (fun _ : Fin n ↦ ν) := by
  induction n with
  | zero => rw [Measure.pi_of_empty (fun _ : Fin 0 ↦ μ), Measure.pi_of_empty (fun _ : Fin 0 ↦ ν)]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ B) 0
    have hμ : MeasurePreserving e.symm (μ.prod (Measure.pi fun _ : Fin n ↦ μ)) _ :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) ↦ μ) 0).symm
    have hν : MeasurePreserving e.symm (ν.prod (Measure.pi fun _ : Fin n ↦ ν)) _ :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) ↦ ν) 0).symm
    rw [← hμ.map_eq, ← hν.map_eq]
    exact (h.prod ih).map e.symm.measurable

theorem tupleRatios_quasiMeasurePreserving :
    QuasiMeasurePreserving (fun y : Fin 6 → Sphere ↦ fun e ↦ ratios (y e).val) (targetMeasure 6) volume := by
  have hm : Measurable (fun y : Sphere ↦ ratios y.val) := measurable_ratios.comp measurable_subtype_coe
  refine ⟨(measurable_pi_iff.mpr fun i ↦ hm.comp (measurable_pi_apply i)).aemeasurable, ?_⟩
  rw [Measure.pi_map_pi (fun _ : Fin 6 ↦ hm.aemeasurable)]
  exact ac_pi_fin ratios_quasiMeasurePreserving.absolutelyContinuous 6

end

end Submission.Obl.Surgery__sphericalTetrahedronSignedCount
