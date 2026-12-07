import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.RawClassMarginal
import Submission.Lib.K4ChartLifting.NormDensityFormula

/-!
# From the S1 base floor to the normalized raw class marginal

S1 (`OriginalSource.ClassSharePinning`) gives, in ORIGINAL coordinates, a base-law floor
`c • volume.restrict S ≤ (old class).map base`. The cell certificates
(`physical_cell_certificates`) read the OLD class in a normalized frame `F`, through its raw density
`f` and the marginal `rawClassMarginal 0 1 f`. Normalization moves base points by the affine map
`F.obsBase` and keeps hidden bins (`Frame.obs_normInc`). The clock length `q` divides the mass.
Hence the normalized raw marginal is at least `c |det obsMatrix|⁻¹ / q` almost everywhere on
`F.obsBaseInv ⁻¹' S`, and so along any current source it dominates that lives there. The frame
Jacobian and clock factors are kept explicit.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow

open MeasureTheory Set
open scoped ENNReal
open Submission.Lib.K4ChartLifting
open Submission.Obl.k4_horizon_light_cell_mass

noncomputable section

/-- The base point of an incidence. -/
def incBase (p : State) : Base := (pureMap 0 1 p).1

theorem measurable_incBase : Measurable incBase :=
  measurable_fst.comp (pureMap_measurable 0 1)

theorem pureMap_zero_one (p : State) : pureMap 0 1 p = (incBase p, 0) :=
  Prod.ext rfl (by simp [pureMap])

theorem incBase_normInc (F : Frame) (hq : F.q ≠ 0) (p : State) :
    incBase (F.normInc p) = F.obsBase (incBase p) := by
  have h := F.obs_normInc hq 0 1 1 one_ne_zero p
  have h1 := congrArg Prod.fst h
  simp only [Prod.map, id, zero_div, one_mul] at h1
  exact h1

/-- The base law of the normalized old class is the affine image of the original one, up to the
clock length. -/
theorem smul_map_incBase_of_norm (F : Frame) (hq : F.q ≠ 0) (μE old : Measure State)
    (hold : ENNReal.ofReal F.q • old = μE.map F.normInc) :
    ENNReal.ofReal F.q • old.map incBase = (μE.map incBase).map F.obsBase := by
  rw [← Measure.map_smul (ENNReal.ofReal F.q) measurable_incBase.aemeasurable, hold,
    Measure.map_map measurable_incBase F.measurable_normInc,
    Measure.map_map F.measurable_obsBase measurable_incBase]
  congr 1
  funext p
  exact incBase_normInc F hq p

/-- The base law of an old class with raw density `f` is the label-zero raw marginal. -/
theorem map_incBase_eq_withDensity (old : Measure State) {f : Raw → ℝ} (hf : Measurable f)
    (hfi : Integrable f volume) (hf0 : ∀ x, 0 ≤ f x)
    (hlaw : old.map rawChart = volume.withDensity (fun x => ENNReal.ofReal (f x))) :
    old.map incBase = volume.withDensity
      (fun x => ENNReal.ofReal (rawClassMarginal 0 1 f (x, 0))) := by
  have hobs := class_observation_density old 0 1 hf hfi hf0 hlaw
  ext U hU
  have hU0 : MeasurableSet (U ×ˢ ({0} : Set ℤ)) := hU.prod (measurableSet_singleton 0)
  have hpre : incBase ⁻¹' U = pureMap 0 1 ⁻¹' (U ×ˢ ({0} : Set ℤ)) := by
    ext p
    simp only [mem_preimage, mem_prod, mem_singleton_iff]
    rw [pureMap_zero_one]
    simp
  rw [Measure.map_apply measurable_incBase hU, hpre,
    ← Measure.map_apply (pureMap_measurable 0 1) hU0, hobs, withDensity_apply _ hU0,
    withDensity_apply _ hU, reference, ← Measure.prod_restrict, Measure.restrict_singleton,
    Measure.count_singleton, one_smul, Measure.prod_dirac]
  exact lintegral_map ((measurable_rawClassMarginal 0 1 hf).ennreal_ofReal) (by fun_prop)

/-- **The S1 floor in the normalized frame.** -/
theorem ae_rawClassMarginal_floor (F : Frame) (hq : 0 < F.q) (hD : IsUnit F.D.det)
    (μE old : Measure State) (hold : ENNReal.ofReal F.q • old = μE.map F.normInc)
    {f : Raw → ℝ} (hf : Measurable f) (hfi : Integrable f volume) (hf0 : ∀ x, 0 ≤ f x)
    (hlaw : old.map rawChart = volume.withDensity (fun x => ENNReal.ofReal (f x)))
    {S : Set Base} (hS : MeasurableSet S) (c : ℝ≥0∞)
    (hlow : c • volume.restrict S ≤ μE.map incBase) :
    ∀ᵐ x ∂(volume : Measure Base), x ∈ F.obsBaseInv ⁻¹' S →
      c * ENNReal.ofReal (|F.obsMatrix.det|⁻¹) / ENNReal.ofReal F.q ≤
        ENNReal.ofReal (rawClassMarginal 0 1 f (x, 0)) := by
  set S' := F.obsBaseInv ⁻¹' S with hS'
  have hS'm : MeasurableSet S' := F.measurable_obsBaseInv hS
  have hpre : F.obsBase ⁻¹' S' = S := by
    ext v; simp [hS', F.obsBaseInv_obsBase hq.ne' hD]
  -- the normalized base law dominates the transported floor
  have hmap := smul_map_incBase_of_norm F hq.ne' μE old hold
  have hlow' : (c • volume.restrict S).map F.obsBase ≤ ENNReal.ofReal F.q • old.map incBase := by
    rw [hmap]; exact Measure.map_mono hlow F.measurable_obsBase
  have himg : (c • volume.restrict S).map F.obsBase =
      (c * ENNReal.ofReal (|F.obsMatrix.det|⁻¹)) • volume.restrict S' := by
    rw [Measure.map_smul c F.measurable_obsBase.aemeasurable, ← hpre,
      ← Measure.restrict_map F.measurable_obsBase hS'm,
      F.map_obsBase_volume hq.ne' hD, Measure.restrict_smul, smul_smul]
  rw [himg] at hlow'
  have hdens := map_incBase_eq_withDensity old hf hfi hf0 hlaw
  have hq0 : ENNReal.ofReal F.q ≠ 0 := by simpa using hq
  have hqt : ENNReal.ofReal F.q ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [← ae_restrict_iff' hS'm]
  apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite measurable_const
  intro U hU _
  have hUS : MeasurableSet (U ∩ S') := hU.inter hS'm
  have h1 := hlow' (U ∩ S')
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hUS, inter_assoc, inter_self,
    Measure.smul_apply, smul_eq_mul, hdens, withDensity_apply _ hUS] at h1
  rw [setLIntegral_const, Measure.restrict_apply hU, Measure.restrict_restrict hU]
  calc c * ENNReal.ofReal (|F.obsMatrix.det|⁻¹) / ENNReal.ofReal F.q * volume (U ∩ S')
      = (c * ENNReal.ofReal (|F.obsMatrix.det|⁻¹) * volume (U ∩ S')) / ENNReal.ofReal F.q := by
        rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]; ring
    _ ≤ (ENNReal.ofReal F.q * ∫⁻ x in U ∩ S', ENNReal.ofReal (rawClassMarginal 0 1 f (x, 0))) /
          ENNReal.ofReal F.q := by gcongr
    _ = ∫⁻ x in U ∩ S', ENNReal.ofReal (rawClassMarginal 0 1 f (x, 0)) := by
        rw [mul_comm, ENNReal.mul_div_cancel_right hq0 hqt]
/-- **The floor along a current source**, in the form of `physical_cell_certificates`' source
premise. The current source is dominated by a multiple of the normalized old class, and its base
points lie (a.e.) in the image of the S1 footprint. -/
theorem current_rawClassMarginal_floor (F : Frame) (hq : 0 < F.q) (hD : IsUnit F.D.det)
    (μE old : Measure State) (hold : ENNReal.ofReal F.q • old = μE.map F.normInc)
    {f : Raw → ℝ} (hf : Measurable f) (hfi : Integrable f volume) (hf0 : ∀ x, 0 ≤ f x)
    (hlaw : old.map rawChart = volume.withDensity (fun x => ENNReal.ofReal (f x)))
    {S : Set Base} (hS : MeasurableSet S) (c : ℝ≥0∞)
    (hlow : c • volume.restrict S ≤ μE.map incBase)
    (current : Measure State) (C : ℝ≥0∞) (hcur : current ≤ C • old)
    (hcurS : ∀ᵐ p ∂current, incBase p ∈ F.obsBaseInv ⁻¹' S)
    {φ : ℝ} (hφ : ENNReal.ofReal φ ≤ c * ENNReal.ofReal (|F.obsMatrix.det|⁻¹) / ENNReal.ofReal F.q) :
    ∀ᵐ p ∂current, φ ≤ rawClassMarginal 0 1 f (pureMap 0 1 p) := by
  have hvol := ae_rawClassMarginal_floor F hq hD μE old hold hf hfi hf0 hlaw hS c hlow
  have hdens := map_incBase_eq_withDensity old hf hfi hf0 hlaw
  -- the current base law is absolutely continuous
  have hac : current.map incBase ≪ (volume : Measure Base) := by
    have hle : current.map incBase ≤ C • old.map incBase := by
      rw [← Measure.map_smul C measurable_incBase.aemeasurable]
      exact Measure.map_mono hcur measurable_incBase
    refine (Measure.absolutelyContinuous_of_le hle).trans ?_
    rw [hdens]
    exact (Measure.AbsolutelyContinuous.smul_left (withDensity_absolutelyContinuous _ _) C)
  have hmapped : ∀ᵐ x ∂(current.map incBase), x ∈ F.obsBaseInv ⁻¹' S →
      c * ENNReal.ofReal (|F.obsMatrix.det|⁻¹) / ENNReal.ofReal F.q ≤
        ENNReal.ofReal (rawClassMarginal 0 1 f (x, 0)) := hac.ae_le hvol
  have hpull := ae_of_ae_map measurable_incBase.aemeasurable hmapped
  filter_upwards [hpull, hcurS] with p hp hpS
  rw [pureMap_zero_one]
  by_cases hφ0 : φ ≤ 0
  · exact hφ0.trans (rawClassMarginal_nonneg 0 1 hf0 _)
  · have h := hφ.trans (hp hpS)
    exact (ENNReal.ofReal_le_ofReal_iff (rawClassMarginal_nonneg 0 1 hf0 _)).mp h

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
