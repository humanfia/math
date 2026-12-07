import Mathlib

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace Submission.Obl.SphereFlow__PoissonSurface__weak_solution

/-- The square of the `L²` norm, for an arbitrary normed target. -/
lemma norm_sq_toLp {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {μ : Measure X} {f : X → F} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [Lp.norm_toLp, hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  norm_num only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← Real.sqrt_eq_rpow, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))]

/-- A continuous function on a compact set is square integrable there. -/
lemma memLp_two_continuousOn_compact {X F : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup F]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {K : Set X} (hK : IsCompact K)
    {f : X → F} (hf : ContinuousOn f K) : MemLp f 2 (μ.restrict K) := by
  rw [memLp_two_iff_integrable_sq_norm (hf.aestronglyMeasurable_of_isCompact hK hK.measurableSet)]
  exact (hf.norm.pow 2).integrableOn_compact hK

/-- An integral against a dominated measure is bounded by the corresponding
multiple of the original integral, for nonnegative integrable functions. -/
lemma integral_le_of_measure_domination {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} {c : ℝ≥0} (h : μ ≤ (c : ℝ≥0∞) • ν)
    {f : X → ℝ} (hf : Integrable f ν) (hfpos : ∀ x, 0 ≤ f x) :
    ∫ x, f x ∂μ ≤ (c : ℝ) * ∫ x, f x ∂ν := by
  have hi := integral_mono_measure h (ae_of_all _ hfpos) (hf.smul_measure (by simp))
  simpa only [integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul] using hi

section ChangeMeasure

variable {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ ν : Measure X}

/-- Restriction to a measure dominated by a finite multiple of the original
measure, at the level of `L²` classes. -/
noncomputable def changeMeasureL2Linear (c : ℝ≥0) (h : μ ≤ (c : ℝ≥0∞) • ν) :
    Lp F 2 ν →ₗ[ℝ] Lp F 2 μ where
  toFun f := ((Lp.memLp f).of_measure_le_smul (by simp) h).toLp f
  map_add' f g := by
    apply Lp.ext
    have habs := Measure.absolutelyContinuous_of_le_smul h
    filter_upwards [((Lp.memLp f).of_measure_le_smul (by simp) h).coeFn_toLp,
      ((Lp.memLp g).of_measure_le_smul (by simp) h).coeFn_toLp,
      ((Lp.memLp (f + g)).of_measure_le_smul (by simp) h).coeFn_toLp,
      habs.ae_eq (Lp.coeFn_add f g),
      Lp.coeFn_add (((Lp.memLp f).of_measure_le_smul (by simp) h).toLp f)
        (((Lp.memLp g).of_measure_le_smul (by simp) h).toLp g)] with x hf hg hfg hadd hnew
    simp only [hnew, hf, hg, hfg, hadd, Pi.add_apply]
  map_smul' a f := by
    apply Lp.ext
    have habs := Measure.absolutelyContinuous_of_le_smul h
    filter_upwards [((Lp.memLp f).of_measure_le_smul (by simp) h).coeFn_toLp,
      ((Lp.memLp (a • f)).of_measure_le_smul (by simp) h).coeFn_toLp,
      habs.ae_eq (Lp.coeFn_smul a f),
      Lp.coeFn_smul a (((Lp.memLp f).of_measure_le_smul (by simp) h).toLp f)] with x hf haf hold hnew
    simp only [RingHom.id_apply, hnew, hf, haf, hold, Pi.smul_apply]

lemma changeMeasureL2Linear_coe (c : ℝ≥0) (h : μ ≤ (c : ℝ≥0∞) • ν) (f : Lp F 2 ν) :
    (changeMeasureL2Linear c h f : X → F) =ᵐ[μ] (f : X → F) :=
  ((Lp.memLp f).of_measure_le_smul (by simp) h).coeFn_toLp

/-- The same change of measure as a bounded linear map. -/
noncomputable def changeMeasureL2 (c : ℝ≥0) (h : μ ≤ (c : ℝ≥0∞) • ν) :
    Lp F 2 ν →L[ℝ] Lp F 2 μ :=
  (changeMeasureL2Linear c h).mkContinuous
    (((c : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞)).toReal).toReal) (by
      intro f
      change ‖((Lp.memLp f).of_measure_le_smul (by simp) h).toLp f‖ ≤ _
      rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_mul]
      apply ENNReal.toReal_mono
      · exact ENNReal.mul_ne_top (by simp) (Lp.memLp f).eLpNorm_ne_top
      · exact eLpNorm_le_of_measure_le_smul h)

lemma changeMeasureL2_coe (c : ℝ≥0) (h : μ ≤ (c : ℝ≥0∞) • ν) (f : Lp F 2 ν) :
    (changeMeasureL2 c h f : X → F) =ᵐ[μ] (f : X → F) :=
  changeMeasureL2Linear_coe c h f

lemma changeMeasureL2_toLp (c : ℝ≥0) (h : μ ≤ (c : ℝ≥0∞) • ν)
    {f : X → F} (hf : MemLp f 2 ν) :
    changeMeasureL2 c h (hf.toLp f) = (hf.of_measure_le_smul (by simp) h).toLp f := by
  apply Lp.ext
  exact (changeMeasureL2_coe c h _).trans
    (((Measure.absolutelyContinuous_of_le_smul h).ae_eq hf.coeFn_toLp).trans
      (hf.of_measure_le_smul (by simp) h).coeFn_toLp.symm)

/-- The restriction map between `L²` spaces for ordered measures. -/
noncomputable def restrictL2 (h : μ ≤ ν) : Lp F 2 ν →L[ℝ] Lp F 2 μ :=
  changeMeasureL2 1 (by simpa using h)

lemma restrictL2_coe (h : μ ≤ ν) (f : Lp F 2 ν) :
    (restrictL2 h f : X → F) =ᵐ[μ] (f : X → F) :=
  changeMeasureL2_coe 1 _ f

end ChangeMeasure

section Pullback

variable {X Y F : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure X} {ν : Measure Y}

/-- Pullback under a measurable map with bounded pushforward density. -/
noncomputable def pullbackL2 (φ : X → Y) (hφ : Measurable φ) (c : ℝ≥0)
    (h : Measure.map φ μ ≤ (c : ℝ≥0∞) • ν) : Lp F 2 ν →L[ℝ] Lp F 2 μ :=
  (Lp.compMeasurePreservingₗᵢ ℝ φ ⟨hφ, rfl⟩).toContinuousLinearMap.comp
    (changeMeasureL2 c h)

lemma pullbackL2_coe (φ : X → Y) (hφ : Measurable φ) (c : ℝ≥0)
    (h : Measure.map φ μ ≤ (c : ℝ≥0∞) • ν) (f : Lp F 2 ν) :
    (pullbackL2 φ hφ c h f : X → F) =ᵐ[μ] fun x => f (φ x) := by
  exact (Lp.coeFn_compMeasurePreserving _ _).trans
    (ae_of_ae_map hφ.aemeasurable (changeMeasureL2_coe c h f))

/-- The pullback construction only needs almost-everywhere measurability. -/
noncomputable def pullbackL2AE (φ : X → Y) (hφ : AEMeasurable φ μ) (c : ℝ≥0)
    (h : Measure.map φ μ ≤ (c : ℝ≥0∞) • ν) : Lp F 2 ν →L[ℝ] Lp F 2 μ :=
  pullbackL2 (hφ.mk φ) hφ.measurable_mk c
    (by rwa [← Measure.map_congr hφ.ae_eq_mk])

lemma pullbackL2AE_coe (φ : X → Y) (hφ : AEMeasurable φ μ) (c : ℝ≥0)
    (h : Measure.map φ μ ≤ (c : ℝ≥0∞) • ν) (f : Lp F 2 ν) :
    (pullbackL2AE φ hφ c h f : X → F) =ᵐ[μ] fun x => f (φ x) := by
  refine (pullbackL2_coe (hφ.mk φ) hφ.measurable_mk c _ f).trans ?_
  filter_upwards [hφ.ae_eq_mk] with x hx
  rw [hx]

end Pullback

end Submission.Obl.SphereFlow__PoissonSurface__weak_solution
