import Submission.Obl.Configuration__tetrahedronSignedAreaFormula.Radial
import Submission.Lib.SignedArea
import Submission.Lib.TetrahedronJacobian
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
Adapted from this LOT tree, o012, x0027 commit 018de52,
Submission/Obl/Surgery__nonzeroClutchedTetrahedronIntegral/RadialMeasure.lean.

# Polar coordinates on the six target spheres

Lebesgue measure on the product of six four-balls splits into independent
directions and radii. The finite signed fiber count therefore extends to
almost every target of the Euclidean radial extension.
-/

namespace Submission.Obl.Configuration__tetrahedronSignedAreaFormula

open Set MeasureTheory MeasureTheory.Measure Function
open Submission.Lib.TetrahedronIntegral Submission.Lib.TetrahedronDegree
open scoped ENNReal ContDiff

noncomputable section

abbrev Direction := Metric.sphere (0 : E) 1
abbrev Radius := Ioi (0 : ℝ)

/-- Group each successive four coordinates into an ambient direction vector. -/
def targetVector (x : ThickSpace) (e : Fin 6) : E := WithLp.toLp 2 (fun j ↦ x (e,j))

def targetRegion : Set ThickSpace := {x | ∀ e, ‖targetVector x e‖ < 1}

theorem measurableSet_targetRegion : MeasurableSet targetRegion := by
  change MeasurableSet {x : ThickSpace | ∀ e : Fin 6, ‖targetVector x e‖ < 1}
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun e ↦ measurableSet_lt ?_ measurable_const
  dsimp [targetVector]
  fun_prop

private def flatten (v : Fin 6 → E) : ThickSpace := fun ej ↦ v ej.1 ej.2

private theorem flatten_preserves : MeasurePreserving flatten := by
  let c := (MeasurableEquiv.curry (Fin 6) (Fin 4) ℝ).symm
  have hc : MeasurePreserving c := by
    refine ⟨c.measurable, Measure.pi_eq (fun s hs ↦ ?_) |>.symm⟩
    rw [Measure.map_apply c.measurable (MeasurableSet.univ_pi hs)]
    have hpre : c ⁻¹' univ.pi s = univ.pi (fun e : Fin 6 ↦ univ.pi (fun j : Fin 4 ↦ s (e,j))) := by
      ext x
      simp [c, MeasurableEquiv.curry, Prod.forall]
    rw [hpre, volume_pi_pi, Fintype.prod_prod_type]
    simp only [volume_pi_pi]
  exact hc.comp (volume_preserving_pi (fun _ : Fin 6 ↦ PiLp.volume_preserving_ofLp (Fin 4)))

private theorem flatten_injective : Injective flatten := by
  intro w v he
  funext e
  exact PiLp.ext (fun j ↦ congrFun he (e,j))

private abbrev angularMeasure : Measure Direction := (volume : Measure E).toSphere
private abbrev radialMeasure : Measure Radius := volumeIoiPow (Module.finrank ℝ E - 1)

private def polarVector (t : Direction × Radius) : E := t.2.val • t.1.val

private theorem polarVector_preserves :
    MeasurePreserving polarVector (angularMeasure.prod radialMeasure) volume := by
  have hi := measurePreserving_subtype_coe (μa := (volume : Measure E))
    (measurableSet_singleton (0 : E)).compl
  rw [Measure.restrict_eq_self_of_ae_mem ((volume : Measure E).ae_ne 0)] at hi
  have hp := MeasurePreserving.symm (homeomorphUnitSphereProd E).toMeasurableEquiv
    (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
  convert hi.comp hp using 1
  funext t
  exact (homeomorphUnitSphereProd_symm_apply_coe E t).symm

private theorem polarVector_injective : Injective polarVector := by
  intro a b h
  apply (homeomorphUnitSphereProd E).symm.injective
  apply Subtype.ext
  simpa only [homeomorphUnitSphereProd_symm_apply_coe, polarVector] using h

private def polarTarget (t : Fin 6 → Direction × Radius) : ThickSpace :=
  flatten (fun e ↦ polarVector (t e))

private theorem polarTarget_preserves :
    MeasurePreserving polarTarget (Measure.pi fun _ : Fin 6 ↦ angularMeasure.prod radialMeasure) volume :=
  flatten_preserves.comp (measurePreserving_pi _ _ (fun _ ↦ polarVector_preserves))

private theorem polarTarget_embedding : MeasurableEmbedding polarTarget := by
  let : PolishSpace Direction := Metric.isClosed_sphere.polishSpace
  let : PolishSpace Radius := isOpen_Ioi.polishSpace
  apply polarTarget_preserves.measurable.measurableEmbedding
  intro a b h
  exact funext fun e ↦ polarVector_injective (congrFun (flatten_injective h) e)

private theorem polarTarget_eq (t : Fin 6 → Direction × Radius) :
    polarTarget t = sphericalTarget (fun e ↦ (t e).2.val) (fun e ↦ (t e).1) := rfl

private theorem polarTarget_mem (t : Fin 6 → Direction × Radius) :
    polarTarget t ∈ targetRegion ↔ ∀ e, (t e).2.val < 1 := by
  have ht (e : Fin 6) : targetVector (polarTarget t) e = polarVector (t e) := rfl
  change (∀ e, ‖targetVector (polarTarget t) e‖ < 1) ↔ _
  have hr (e : Fin 6) : |(t e).2.val| = (t e).2.val := abs_of_pos (t e).2.property
  simp [ht, polarVector, norm_smul, hr]

/-- A Lebesgue-almost-everywhere signed fiber count for the thickened map.
Outside the product of unit balls the inverse image in the restricted source is empty. -/
theorem ae_radial_signed_fiber {p : SmoothLoop} (g : DirectionMap p) (k : ℤ) (hk : HasSignedCount g k) :
    ∀ᵐ y : ThickSpace, ∃ t : Finset ThickSpace,
      (∀ x, x ∈ t ↔ x ∈ radialDomain ∧ radialExtension g x = y) ∧
      (∀ x ∈ t, (fderiv ℝ (radialExtension g) x).det ≠ 0) ∧
      (∑ x ∈ t, if 0 < (fderiv ℝ (radialExtension g) x).det then (1 : ℤ) else -1) =
        targetRegion.indicator (fun _ ↦ k) y := by
  classical
  rw [← polarTarget_preserves.map_eq, polarTarget_embedding.ae_map_iff]
  have hsplit := measurePreserving_arrowProdEquivProdArrow Direction Radius (Fin 6)
    (fun _ ↦ angularMeasure) (fun _ ↦ radialMeasure)
  filter_upwards [hsplit.quasiMeasurePreserving.ae (quasiMeasurePreserving_fst.ae hk)]
    with t ⟨u,hu,hr,hc⟩
  by_cases ht : ∀ e, (t e).2.val < 1
  · rw [Set.indicator_of_mem ((polarTarget_mem t).mpr ht), polarTarget_eq]
    exact radial_signed_fiber g k _ (fun i ↦ ⟨(t i).2.property, ht i⟩) _ u hu hr hc
  · rw [Set.indicator_of_notMem (mt (polarTarget_mem t).mp ht), polarTarget_eq]
    refine ⟨∅, fun x ↦ ?_, by simp, by simp⟩
    simp only [Finset.notMem_empty, false_iff, not_and]
    intro hx he
    apply ht
    obtain ⟨hrad,_⟩ := (radial_output_iff g (fun i ↦ (t i).2.property) _ hx).mp he
    exact fun i ↦ lt_of_eq_of_lt (hrad i).symm (hx.2 i).2

private def radiusBox : Set (Fin 6 → ℝ) := univ.pi (fun _ ↦ Ioo 0 1)

private def sourcePack (d : (Fin 6 → ℝ) × Total) := insertRadii d.1 d.2

private theorem sourcePack_measurable : Measurable sourcePack := by
  apply measurable_pi_iff.mpr
  rintro ⟨e,j⟩
  cases j using Fin.cases with
  | zero => exact (measurable_pi_apply e).comp measurable_fst
  | succ j =>
    exact (EuclideanSpace.proj (finProdFinEquiv (e,j)) : Total →L[ℝ] ℝ).continuous.measurable.comp
      measurable_snd

private theorem sourcePack_preserves : MeasurePreserving sourcePack := by
  refine ⟨sourcePack_measurable, Measure.pi_eq (fun s hs ↦ ?_) |>.symm⟩
  let tang (k : Fin 18) : Set ℝ :=
    s ((finProdFinEquiv.symm k : Tangents).1, (finProdFinEquiv.symm k : Tangents).2.succ)
  have ht (e : Fin 6) (j : Fin 3) : tang (finProdFinEquiv (e,j)) = s (e,j.succ) := by simp [tang]
  have he : sourcePack ⁻¹' univ.pi s =
      (univ.pi (fun i ↦ s (i,0))) ×ˢ ((@WithLp.ofLp 2 (Fin 18 → ℝ)) ⁻¹' univ.pi tang) := by
    ext d
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun i ↦ h (i,0), fun k ↦ ?_⟩
      obtain ⟨⟨e,j⟩,rfl⟩ := (finProdFinEquiv : Tangents ≃ Fin 18).surjective k
      exact ht e j ▸ h (e,j.succ)
    · rintro ⟨h1,h2⟩ ⟨e,j⟩
      cases j using Fin.cases with
      | zero => exact h1 e
      | succ j => exact ht e j ▸ h2 (finProdFinEquiv (e,j))
  rw [Measure.map_apply sourcePack_measurable (MeasurableSet.univ_pi hs), he, MeasureTheory.Measure.volume_eq_prod, Measure.prod_prod,
    volume_pi_pi, (PiLp.volume_preserving_ofLp (Fin 18)).measure_preimage
      ((MeasurableSet.univ_pi (fun k ↦ hs _)).nullMeasurableSet), volume_pi_pi]
  rw [← (finProdFinEquiv : Tangents ≃ Fin 18).prod_comp (fun j ↦ volume (tang j))]
  simp [Fintype.prod_prod_type, ht, Fin.prod_univ_succ, Finset.prod_mul_distrib]

private theorem sourcePack_embedding : MeasurableEmbedding sourcePack := by
  apply sourcePack_measurable.measurableEmbedding
  rintro ⟨r,z⟩ ⟨r',z'⟩ h
  exact Prod.ext (funext fun e ↦ congrFun h (e,0)) (by
    simpa only [sourcePack, source_insertRadii] using congrArg sourceCoordinates h)

private theorem preimage_radialDomain :
    sourcePack ⁻¹' radialDomain = radiusBox ×ˢ configurationInterior := by
  ext d
  change (sourceCoordinates (insertRadii d.1 d.2) ∈ configurationInterior ∧
      ∀ i, d.1 i ∈ Ioo 0 1) ↔ (d.1 ∈ radiusBox ∧ d.2 ∈ configurationInterior)
  simp [radiusBox, source_insertRadii, and_comm]

private theorem radius_weight :
    (∫ r in radiusBox, ∏ i, r i ^ 3) = (1 / 4 : ℝ) ^ 6 := by
  have hi : (∫ x : ℝ in Ioo 0 1, x ^ 3) = 1/4 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
      integral_pow]
    norm_num
  change (∫ r, ∏ i, r i ^ 3 ∂(Measure.pi fun _ : Fin 6 ↦ (volume : Measure ℝ)).restrict
    (univ.pi fun _ ↦ Ioo 0 1)) = _
  rw [Measure.restrict_pi_pi, integral_fintype_prod_eq_pow (fun x : ℝ ↦ x ^ 3), hi]
  rfl

private theorem integrable_radius_weight :
    IntegrableOn (fun r : Fin 6 → ℝ ↦ ∏ i, r i ^ 3) radiusBox := by
  have h : IntegrableOn (fun x : ℝ ↦ x^3) (Ioo 0 1) :=
    ((((continuous_id : Continuous (id : ℝ → ℝ)).pow 3).continuousOn).integrableOn_compact isCompact_Icc).mono_set
      Set.Ioo_subset_Icc_self
  change Integrable _ ((Measure.pi fun _ : Fin 6 ↦ (volume : Measure ℝ)).restrict
    (univ.pi fun _ ↦ Ioo 0 1))
  rw [Measure.restrict_pi_pi]
  exact Integrable.fintype_prod (ι := Fin 6) (f := fun (_ : Fin 6) (x : ℝ) ↦ x ^ 3)
    (μ := fun _ ↦ (volume : Measure ℝ).restrict (Ioo 0 1)) (fun _ ↦ h)

private theorem det_sourcePack {p : SmoothLoop} (g : DirectionMap p) {d : (Fin 6 → ℝ) × Total}
    (hd : d ∈ radiusBox ×ˢ configurationInterior) :
    (fderiv ℝ (radialExtension g) (sourcePack d)).det = (∏ i, d.1 i ^ 3) * jacobian g d.2 := by
  have he : sourceCoordinates (sourcePack d) = d.2 := source_insertRadii _ _
  rw [det_radialExtension g (by rw [he]; exact interior_subset hd.2), he]
  rfl

private theorem measurableSet_sourceBox : MeasurableSet (radiusBox ×ˢ configurationInterior) :=
  (MeasurableSet.univ_pi (fun _ ↦ measurableSet_Ioo)).prod open_configurationInterior.measurableSet

/-- Integrating the radial extension over its source multiplies the angular
integral by the elementary radial volume (1/4)⁶. -/
theorem radial_source_integral {p : SmoothLoop} (g : DirectionMap p) :
    (∫ x in radialDomain, (fderiv ℝ (radialExtension g) x).det) =
      (1 / 4 : ℝ) ^ 6 * ∫ z in configurationInterior, jacobian g z := by
  rw [← sourcePack_preserves.setIntegral_preimage_emb sourcePack_embedding _ radialDomain,
    preimage_radialDomain]
  calc
    _ = ∫ d in radiusBox ×ˢ configurationInterior, (∏ i, d.1 i ^ 3) * jacobian g d.2 :=
      setIntegral_congr_fun measurableSet_sourceBox (fun _ hd ↦ det_sourcePack g hd)
    _ = _ := (setIntegral_prod_mul (μ := volume) (ν := volume)
      (fun r : Fin 6 → ℝ ↦ ∏ i, r i ^ 3) (jacobian g) radiusBox configurationInterior).trans
        (by rw [radius_weight])

theorem integrableOn_radial_det {p : SmoothLoop} (g : DirectionMap p)
    (hg : IntegrableOn (jacobian g) configurationInterior) :
    IntegrableOn (fun x ↦ (fderiv ℝ (radialExtension g) x).det) radialDomain := by
  rw [← sourcePack_preserves.integrableOn_comp_preimage sourcePack_embedding, preimage_radialDomain]
  have h := integrable_radius_weight.mul_prod hg
  rw [Measure.prod_restrict] at h
  have h' : IntegrableOn (fun d : (Fin 6 → ℝ) × Total ↦ (∏ i, d.1 i ^ 3) * jacobian g d.2)
      (radiusBox ×ˢ configurationInterior) := h
  exact h'.congr_fun (fun _ hd ↦ (det_sourcePack g hd).symm) measurableSet_sourceBox

theorem target_volume : (volume : Measure ThickSpace).real targetRegion = ((2 * Real.pi ^ 2) / 4) ^ 6 := by
  have hp : flatten ⁻¹' targetRegion = univ.pi (fun _ : Fin 6 ↦ Metric.ball (0 : E) 1) := by
    ext f
    change (∀ e, ‖f e‖ < 1) ↔ _
    simp [Metric.mem_ball]
  have hV := Submission.Lib.DiskAngular.unitSphere_area
  rw [Measure.toSphere_real_apply_univ] at hV
  have hb : (volume : Measure E).real (Metric.ball 0 1) = (2 * Real.pi ^ 2) / 4 := by
    simpa using (eq_div_iff (by norm_num : (4 : ℝ) ≠ 0)).mpr (by simpa [mul_comm] using hV)
  rw [measureReal_def, ← flatten_preserves.measure_preimage measurableSet_targetRegion.nullMeasurableSet,
    hp, volume_pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
  exact congrArg (· ^ 6) hb

theorem configurations_ae_interior : configurations =ᵐ[volume] configurationInterior := by
  have h (i : Fin 18) (a : ℝ) : ∀ᵐ z : Total, z i ≠ a :=
    (PiLp.volume_preserving_ofLp (Fin 18)).quasiMeasurePreserving.ae
      (Measure.ae_eval_ne (fun _ : Fin 18 ↦ (volume : Measure ℝ)) i a)
  filter_upwards [h 0 0, h 0 1, h 1 0, h 1 1] with z h00 h01 h10 h11
  refine ⟨fun hz ↦ ?_, fun hz ↦ interior_subset hz⟩
  exact ⟨⟨⟨lt_of_le_of_ne hz.1.1.1 h00.symm, lt_of_le_of_ne hz.1.1.2 h01⟩,
    ⟨lt_of_le_of_ne hz.1.2.1 h10.symm, lt_of_le_of_ne hz.1.2.2 h11⟩⟩, hz.2⟩

private theorem target_integral (k : ℤ) :
    (∫ y : ThickSpace, ((targetRegion.indicator (fun _ ↦ k) y : ℤ) : ℝ)) =
      volume.real targetRegion * (k : ℝ) := by
  have he : (fun y : ThickSpace ↦ ((targetRegion.indicator (fun _ ↦ k) y : ℤ) : ℝ)) =
      targetRegion.indicator (fun _ ↦ (k : ℝ)) := by
    funext y
    by_cases hy : y ∈ targetRegion <;> simp [Set.indicator, hy]
  rw [he, integral_indicator measurableSet_targetRegion, setIntegral_const, smul_eq_mul]

/-- The normalized six-sphere integral is the signed regular-fiber count whenever its
Jacobian is integrable on the open configuration domain. -/
theorem signed_area_of_integrable {p : SmoothLoop} (g : DirectionMap p) (k : ℤ)
    (hc : HasSignedCount g k) (hi : IntegrableOn (jacobian g) configurationInterior) :
    pullbackIntegral g = (k : ℝ) := by
  have hs : ContDiffOn ℝ 1 (radialExtension g) radialDomain := fun x hx ↦
    ((smoothAt_radialExtension g (interior_subset hx.1)).of_le (by simp)).contDiffWithinAt
  have ha := Submission.Lib.SignedArea.signed_area_formula volume open_radialDomain hs
    (integrableOn_radial_det g hi) _ (ae_radial_signed_fiber g k hc)
  rw [radial_source_integral, target_integral, target_volume] at ha
  have hj : (∫ z in configurationInterior, jacobian g z) = (2 * Real.pi ^ 2) ^ 6 * (k : ℝ) := by
    linarith only [ha]
  rw [Submission.Lib.TetrahedronJacobian.pullbackIntegral_eq_jacobian,
    setIntegral_congr_set configurations_ae_interior, hj, ← mul_assoc, ← mul_pow,
    inv_mul_cancel₀ (by positivity : 2 * Real.pi ^ 2 ≠ 0), one_pow, one_mul]

end

end Submission.Obl.Configuration__tetrahedronSignedAreaFormula
