import Submission.KlainFiniteHarmonicInversion
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Pi

open LeanEval.ConvexGeometry
open MeasureTheory Set
open scoped Classical RealInnerProductSpace

namespace Submission

noncomputable section

theorem integral_radialSphere (n : ℕ)
    (function : UnitSphere (n + 1) × Ioi (0 : ℝ) → ℝ) :
    (∫ vector : ({0}ᶜ : Set (E (n + 1))),
        function ((homeomorphUnitSphereProd (E (n + 1))) vector)
      ∂((volume : Measure (E (n + 1))).comap Subtype.val)) =
      ∫ pair, function pair
        ∂(sphereSurfaceMeasure (n + 1)).prod (Measure.volumeIoiPow n) := by
  simpa [sphereSurfaceMeasure] using
    (volume.measurePreserving_homeomorphUnitSphereProd.integral_comp
      (Homeomorph.measurableEmbedding _)
      function)

theorem integral_radialSphereProduct (n : ℕ)
    (sphereFunction : UnitSphere (n + 1) → ℝ)
    (radialFunction : Ioi (0 : ℝ) → ℝ) :
    (∫ vector : ({0}ᶜ : Set (E (n + 1))),
        sphereFunction ((homeomorphUnitSphereProd (E (n + 1))) vector).1 *
          radialFunction ((homeomorphUnitSphereProd (E (n + 1))) vector).2
      ∂((volume : Measure (E (n + 1))).comap Subtype.val)) =
      (∫ direction : UnitSphere (n + 1),
          sphereFunction direction ∂sphereSurfaceMeasure (n + 1)) *
        ∫ radius : Ioi (0 : ℝ), radialFunction radius
          ∂Measure.volumeIoiPow n := by
  letI : IsFiniteMeasure (sphereSurfaceMeasure (n + 1)) := by
    unfold sphereSurfaceMeasure
    infer_instance
  calc
    (∫ vector : ({0}ᶜ : Set (E (n + 1))),
        sphereFunction ((homeomorphUnitSphereProd (E (n + 1))) vector).1 *
          radialFunction ((homeomorphUnitSphereProd (E (n + 1))) vector).2
      ∂((volume : Measure (E (n + 1))).comap Subtype.val)) =
        ∫ pair : UnitSphere (n + 1) × Ioi (0 : ℝ),
          sphereFunction pair.1 * radialFunction pair.2
            ∂(sphereSurfaceMeasure (n + 1)).prod
              (Measure.volumeIoiPow n) := by
      simpa [sphereSurfaceMeasure] using
        (volume.measurePreserving_homeomorphUnitSphereProd.integral_comp
          (Homeomorph.measurableEmbedding _)
          (fun pair : UnitSphere (n + 1) × Ioi (0 : ℝ) =>
            sphereFunction pair.1 * radialFunction pair.2))
    _ = _ := integral_prod_mul sphereFunction radialFunction

noncomputable def sphereRadialExtension (n : ℕ)
    (sphereFunction : UnitSphere (n + 1) → ℝ)
    (radialFunction : Ioi (0 : ℝ) → ℝ) (vector : E (n + 1)) : ℝ :=
  if hvector : vector = 0 then 0
  else
    sphereFunction
        ((homeomorphUnitSphereProd (E (n + 1))) ⟨vector, hvector⟩).1 *
      radialFunction
        ((homeomorphUnitSphereProd (E (n + 1))) ⟨vector, hvector⟩).2

@[simp] theorem sphereRadialExtension_zero (n : ℕ)
    (sphereFunction : UnitSphere (n + 1) → ℝ)
    (radialFunction : Ioi (0 : ℝ) → ℝ) :
    sphereRadialExtension n sphereFunction radialFunction 0 = 0 := by
  simp [sphereRadialExtension]

theorem sphereRadialExtension_of_ne_zero (n : ℕ)
    (sphereFunction : UnitSphere (n + 1) → ℝ)
    (radialFunction : Ioi (0 : ℝ) → ℝ) {vector : E (n + 1)}
    (hvector : vector ≠ 0) :
    sphereRadialExtension n sphereFunction radialFunction vector =
      sphereFunction
          ((homeomorphUnitSphereProd (E (n + 1))) ⟨vector, hvector⟩).1 *
        radialFunction
          ((homeomorphUnitSphereProd (E (n + 1))) ⟨vector, hvector⟩).2 := by
  simp [sphereRadialExtension, hvector]

theorem sphereRadialExtension_integrable (n : ℕ)
    {sphereFunction : UnitSphere (n + 1) → ℝ}
    {radialFunction : Ioi (0 : ℝ) → ℝ}
    (hsphere : Integrable sphereFunction (sphereSurfaceMeasure (n + 1)))
    (hradial : Integrable radialFunction (Measure.volumeIoiPow n)) :
    Integrable (sphereRadialExtension n sphereFunction radialFunction)
      (volume : Measure (E (n + 1))) := by
  rw [← restrict_compl_singleton (μ := volume) 0, ← IntegrableOn,
    integrableOn_iff_comap_subtypeVal (by measurability)]
  have hproduct : Integrable
      (fun pair : UnitSphere (n + 1) × Ioi (0 : ℝ) =>
        sphereFunction pair.1 * radialFunction pair.2)
      ((sphereSurfaceMeasure (n + 1)).prod (Measure.volumeIoiPow n)) :=
    hsphere.mul_prod hradial
  have htransport :=
    volume.measurePreserving_homeomorphUnitSphereProd.integrable_comp_emb
      (g := fun pair : UnitSphere (n + 1) × Ioi (0 : ℝ) =>
        sphereFunction pair.1 * radialFunction pair.2)
      (Homeomorph.measurableEmbedding (homeomorphUnitSphereProd (E (n + 1))))
  have hproduct' : Integrable
      (fun pair : UnitSphere (n + 1) × Ioi (0 : ℝ) =>
        sphereFunction pair.1 * radialFunction pair.2)
      ((volume : Measure (E (n + 1))).toSphere.prod
        (Measure.volumeIoiPow (Module.finrank ℝ (E (n + 1)) - 1))) := by
    simpa [sphereSurfaceMeasure] using hproduct
  have hsource := htransport.mpr hproduct'
  refine hsource.congr (Filter.Eventually.of_forall fun vector => ?_)
  exact (sphereRadialExtension_of_ne_zero n sphereFunction radialFunction
    vector.2).symm

theorem integral_sphereRadialExtension (n : ℕ)
    (sphereFunction : UnitSphere (n + 1) → ℝ)
    (radialFunction : Ioi (0 : ℝ) → ℝ) :
    (∫ vector : E (n + 1),
        sphereRadialExtension n sphereFunction radialFunction vector) =
      (∫ direction : UnitSphere (n + 1),
          sphereFunction direction ∂sphereSurfaceMeasure (n + 1)) *
        ∫ radius : Ioi (0 : ℝ), radialFunction radius
          ∂Measure.volumeIoiPow n := by
  letI : IsFiniteMeasure (sphereSurfaceMeasure (n + 1)) := by
    unfold sphereSurfaceMeasure
    infer_instance
  calc
    (∫ vector : E (n + 1),
        sphereRadialExtension n sphereFunction radialFunction vector) =
        ∫ vector : ({0}ᶜ : Set (E (n + 1))),
          sphereRadialExtension n sphereFunction radialFunction vector.1
            ∂((volume : Measure (E (n + 1))).comap Subtype.val) := by
      rw [integral_subtype_comap (measurableSet_singleton 0).compl,
        restrict_compl_singleton]
    _ = ∫ pair : UnitSphere (n + 1) × Ioi (0 : ℝ),
        sphereFunction pair.1 * radialFunction pair.2
          ∂(sphereSurfaceMeasure (n + 1)).prod
            (Measure.volumeIoiPow n) := by
      rw [← integral_radialSphere n]
      apply integral_congr_ae
      filter_upwards with vector
      exact sphereRadialExtension_of_ne_zero n sphereFunction radialFunction vector.2
    _ = _ := integral_prod_mul sphereFunction radialFunction

theorem integral_real_prod_radialSphere (n : ℕ)
    (function : ℝ × E (n + 1) → ℝ) :
    (∫ pair : ℝ × E (n + 1), function pair) =
      ∫ parameter : ℝ × (UnitSphere (n + 1) × Ioi (0 : ℝ)),
        function (parameter.1,
          ((homeomorphUnitSphereProd (E (n + 1))).symm parameter.2).1)
          ∂(volume : Measure ℝ).prod
            ((sphereSurfaceMeasure (n + 1)).prod
              (Measure.volumeIoiPow n)) := by
  let tailComplement : Set (E (n + 1)) := {0}ᶜ
  let sourceMeasure : Measure (ℝ × tailComplement) :=
    (volume : Measure ℝ).prod
      ((volume : Measure (E (n + 1))).comap Subtype.val)
  let targetMeasure : Measure
      (ℝ × (UnitSphere (n + 1) × Ioi (0 : ℝ))) :=
    (volume : Measure ℝ).prod
      ((sphereSurfaceMeasure (n + 1)).prod (Measure.volumeIoiPow n))
  let includeTail : ℝ × tailComplement → ℝ × E (n + 1) :=
    Prod.map id Subtype.val
  let radialTail : ℝ × tailComplement →
      ℝ × (UnitSphere (n + 1) × Ioi (0 : ℝ)) :=
    Prod.map id (homeomorphUnitSphereProd (E (n + 1)))
  letI : SigmaFinite
      ((volume : Measure (E (n + 1))).comap Subtype.val) :=
    (measurePreserving_subtype_coe (μa := (volume : Measure (E (n + 1))))
      (s := tailComplement) (by
        dsimp [tailComplement]
        measurability)).sigmaFinite
  have hinclude : MeasurePreserving includeTail sourceMeasure
      ((volume : Measure ℝ).prod (volume : Measure (E (n + 1)))) := by
    have hsubtype : MeasurePreserving Subtype.val
        ((volume : Measure (E (n + 1))).comap Subtype.val)
        ((volume : Measure (E (n + 1))).restrict tailComplement) :=
      measurePreserving_subtype_coe (by
        dsimp [tailComplement]
        measurability)
    have hproduct := MeasurePreserving.prod
      (MeasurePreserving.id (volume : Measure ℝ)) hsubtype
    simpa [includeTail, sourceMeasure, tailComplement,
      restrict_compl_singleton] using hproduct
  have hradial : MeasurePreserving radialTail sourceMeasure targetMeasure := by
    have hproduct := MeasurePreserving.prod
      (MeasurePreserving.id (volume : Measure ℝ))
      (volume.measurePreserving_homeomorphUnitSphereProd
        (E := E (n + 1)))
    simpa [radialTail, sourceMeasure, targetMeasure, tailComplement,
      sphereSurfaceMeasure] using hproduct
  have hincludeEmbedding : MeasurableEmbedding includeTail := by
    exact MeasurableEmbedding.id.prodMap
      (MeasurableEmbedding.subtype_coe (by
        dsimp [tailComplement]
        measurability))
  have hradialEmbedding : MeasurableEmbedding radialTail := by
    exact (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
      (homeomorphUnitSphereProd (E (n + 1))).toMeasurableEquiv).measurableEmbedding
  let parameterFunction
      (parameter : ℝ × (UnitSphere (n + 1) × Ioi (0 : ℝ))) : ℝ :=
    function (parameter.1,
      ((homeomorphUnitSphereProd (E (n + 1))).symm parameter.2).1)
  calc
    (∫ pair : ℝ × E (n + 1), function pair) =
        ∫ source, function (includeTail source) ∂sourceMeasure :=
      (hinclude.integral_comp hincludeEmbedding function).symm
    _ = ∫ source, parameterFunction (radialTail source) ∂sourceMeasure := by
      apply integral_congr_ae
      filter_upwards with source
      change function (source.1, source.2.1) =
        function (source.1,
          ((homeomorphUnitSphereProd (E (n + 1))).symm
            ((homeomorphUnitSphereProd (E (n + 1))) source.2)).1)
      rw [Homeomorph.symm_apply_apply]
    _ = ∫ parameter, parameterFunction parameter ∂targetMeasure :=
      hradial.integral_comp hradialEmbedding parameterFunction

theorem integrable_real_prod_radialSphere_iff (n : ℕ)
    (function : ℝ × E (n + 1) → ℝ) :
    Integrable function
        ((volume : Measure ℝ).prod (volume : Measure (E (n + 1)))) ↔
      Integrable
        (fun parameter : ℝ × (UnitSphere (n + 1) × Ioi (0 : ℝ)) =>
          function (parameter.1,
            ((homeomorphUnitSphereProd (E (n + 1))).symm parameter.2).1))
        ((volume : Measure ℝ).prod
          ((sphereSurfaceMeasure (n + 1)).prod
            (Measure.volumeIoiPow n))) := by
  let tailComplement : Set (E (n + 1)) := {0}ᶜ
  let sourceMeasure : Measure (ℝ × tailComplement) :=
    (volume : Measure ℝ).prod
      ((volume : Measure (E (n + 1))).comap Subtype.val)
  let includeTail : ℝ × tailComplement → ℝ × E (n + 1) :=
    Prod.map id Subtype.val
  let radialTail : ℝ × tailComplement →
      ℝ × (UnitSphere (n + 1) × Ioi (0 : ℝ)) :=
    Prod.map id (homeomorphUnitSphereProd (E (n + 1)))
  let parameterFunction
      (parameter : ℝ × (UnitSphere (n + 1) × Ioi (0 : ℝ))) : ℝ :=
    function (parameter.1,
      ((homeomorphUnitSphereProd (E (n + 1))).symm parameter.2).1)
  letI : SigmaFinite
      ((volume : Measure (E (n + 1))).comap Subtype.val) :=
    (measurePreserving_subtype_coe (μa := (volume : Measure (E (n + 1))))
      (s := tailComplement) (by
        dsimp [tailComplement]
        measurability)).sigmaFinite
  have hinclude : MeasurePreserving includeTail sourceMeasure
      ((volume : Measure ℝ).prod (volume : Measure (E (n + 1)))) := by
    have hsubtype : MeasurePreserving Subtype.val
        ((volume : Measure (E (n + 1))).comap Subtype.val)
        ((volume : Measure (E (n + 1))).restrict tailComplement) :=
      measurePreserving_subtype_coe (by
        dsimp [tailComplement]
        measurability)
    have hproduct := MeasurePreserving.prod
      (MeasurePreserving.id (volume : Measure ℝ)) hsubtype
    simpa [includeTail, sourceMeasure, tailComplement,
      restrict_compl_singleton] using hproduct
  have hradial : MeasurePreserving radialTail sourceMeasure
      ((volume : Measure ℝ).prod
        ((sphereSurfaceMeasure (n + 1)).prod
          (Measure.volumeIoiPow n))) := by
    have hproduct := MeasurePreserving.prod
      (MeasurePreserving.id (volume : Measure ℝ))
      (volume.measurePreserving_homeomorphUnitSphereProd
        (E := E (n + 1)))
    simpa [radialTail, sourceMeasure, tailComplement,
      sphereSurfaceMeasure] using hproduct
  have hincludeEmbedding : MeasurableEmbedding includeTail := by
    exact MeasurableEmbedding.id.prodMap
      (MeasurableEmbedding.subtype_coe (by
        dsimp [tailComplement]
        measurability))
  have hradialEmbedding : MeasurableEmbedding radialTail := by
    exact (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
      (homeomorphUnitSphereProd (E (n + 1))).toMeasurableEquiv).measurableEmbedding
  rw [← hinclude.integrable_comp_emb hincludeEmbedding,
    ← hradial.integrable_comp_emb hradialEmbedding]
  apply integrable_congr
  filter_upwards with source
  change function (source.1, source.2.1) =
    function (source.1,
      ((homeomorphUnitSphereProd (E (n + 1))).symm
        ((homeomorphUnitSphereProd (E (n + 1))) source.2)).1)
  rw [Homeomorph.symm_apply_apply]

noncomputable def swapFirstTwoMeasurableEquiv
    (first second third : Type*) [MeasurableSpace first]
    [MeasurableSpace second] [MeasurableSpace third] :
    first × (second × third) ≃ᵐ second × (first × third) :=
  MeasurableEquiv.prodAssoc.symm |>.trans
    (MeasurableEquiv.prodCongr MeasurableEquiv.prodComm
      (MeasurableEquiv.refl third)) |>.trans
        MeasurableEquiv.prodAssoc

theorem swapFirstTwoMeasurableEquiv_measurePreserving
    {first second third : Type*} [MeasurableSpace first]
    [MeasurableSpace second] [MeasurableSpace third]
    (firstMeasure : Measure first) (secondMeasure : Measure second)
    (thirdMeasure : Measure third) [SFinite firstMeasure]
    [SFinite secondMeasure] [SFinite thirdMeasure] :
    MeasurePreserving (swapFirstTwoMeasurableEquiv first second third)
      (firstMeasure.prod (secondMeasure.prod thirdMeasure))
      (secondMeasure.prod (firstMeasure.prod thirdMeasure)) := by
  have hfirst := MeasurePreserving.symm MeasurableEquiv.prodAssoc
    (measurePreserving_prodAssoc firstMeasure secondMeasure thirdMeasure)
  have hmiddle := MeasurePreserving.prod
    (Measure.measurePreserving_swap (μ := firstMeasure) (ν := secondMeasure))
    (MeasurePreserving.id thirdMeasure)
  have hmiddle' : MeasurePreserving
      (MeasurableEquiv.prodCongr MeasurableEquiv.prodComm
        (MeasurableEquiv.refl third))
      ((firstMeasure.prod secondMeasure).prod thirdMeasure)
      ((secondMeasure.prod firstMeasure).prod thirdMeasure) := by
    refine hmiddle.congr
      (MeasurableEquiv.prodCongr MeasurableEquiv.prodComm
        (MeasurableEquiv.refl third)).measurable ?_
    filter_upwards with parameter
    rfl
  have hlast :=
    measurePreserving_prodAssoc secondMeasure firstMeasure thirdMeasure
  have htransport := MeasurePreserving.trans
    (MeasurePreserving.trans hfirst hmiddle') hlast
  simpa [swapFirstTwoMeasurableEquiv] using htransport

theorem integral_swapFirstTwo
    {first second third : Type*} [MeasurableSpace first]
    [MeasurableSpace second] [MeasurableSpace third]
    (firstMeasure : Measure first) (secondMeasure : Measure second)
    (thirdMeasure : Measure third) [SFinite firstMeasure]
    [SFinite secondMeasure] [SFinite thirdMeasure]
    (function : first × (second × third) → ℝ) :
    (∫ parameter, function parameter
        ∂firstMeasure.prod (secondMeasure.prod thirdMeasure)) =
      ∫ parameter,
        function (parameter.2.1, parameter.1, parameter.2.2)
          ∂secondMeasure.prod (firstMeasure.prod thirdMeasure) := by
  let transported : second × (first × third) → ℝ := fun parameter =>
    function (parameter.2.1, parameter.1, parameter.2.2)
  have htransport :=
    (swapFirstTwoMeasurableEquiv_measurePreserving
      firstMeasure secondMeasure thirdMeasure).integral_comp
      (swapFirstTwoMeasurableEquiv first second third).measurableEmbedding
      transported
  have heq : transported ∘ swapFirstTwoMeasurableEquiv first second third =
      function := by
    funext parameter
    rfl
  change (∫ parameter,
      (transported ∘ swapFirstTwoMeasurableEquiv first second third) parameter
        ∂firstMeasure.prod (secondMeasure.prod thirdMeasure)) = _ at htransport
  rw [heq] at htransport
  exact htransport

noncomputable def positiveSecondExtension
    (function : ℝ × Ioi (0 : ℝ) → ℝ) (pair : ℝ × ℝ) : ℝ :=
  if hpositive : 0 < pair.2 then function (pair.1, ⟨pair.2, hpositive⟩)
  else 0

theorem positiveSecondExtension_of_pos
    (function : ℝ × Ioi (0 : ℝ) → ℝ) (pole : ℝ) {radius : ℝ}
    (hradius : 0 < radius) :
    positiveSecondExtension function (pole, radius) =
      function (pole, ⟨radius, hradius⟩) := by
  simp [positiveSecondExtension, hradius]

theorem positiveSecondExtension_of_nonpos
    (function : ℝ × Ioi (0 : ℝ) → ℝ) (pole : ℝ) {radius : ℝ}
    (hradius : radius ≤ 0) :
    positiveSecondExtension function (pole, radius) = 0 := by
  simp [positiveSecondExtension, not_lt.mpr hradius]

theorem integral_positiveSecondExtension
    (function : ℝ × Ioi (0 : ℝ) → ℝ) :
    (∫ pair : ℝ × ℝ, positiveSecondExtension function pair
      ∂(volume : Measure (ℝ × ℝ))) =
      ∫ pair : ℝ × Ioi (0 : ℝ), function pair
        ∂(volume : Measure ℝ).prod
          ((volume : Measure ℝ).comap Subtype.val) := by
  let positiveHalfPlane : Set (ℝ × ℝ) := univ ×ˢ Ioi 0
  let includePositive : ℝ × Ioi (0 : ℝ) → ℝ × ℝ :=
    Prod.map id Subtype.val
  have hinclude : MeasurePreserving includePositive
      ((volume : Measure ℝ).prod
        ((volume : Measure ℝ).comap Subtype.val))
      (((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
        positiveHalfPlane) := by
    have hsubtype : MeasurePreserving Subtype.val
        ((volume : Measure ℝ).comap Subtype.val)
        ((volume : Measure ℝ).restrict (Ioi 0)) :=
      measurePreserving_subtype_coe measurableSet_Ioi
    letI : SigmaFinite ((volume : Measure ℝ).comap Subtype.val) :=
      hsubtype.sigmaFinite
    have hproduct := MeasurePreserving.prod
      (MeasurePreserving.id (volume : Measure ℝ)) hsubtype
    change MeasurePreserving includePositive
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).comap Subtype.val))
      (((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
        positiveHalfPlane)
    convert hproduct using 1
    rw [← Measure.prod_restrict univ (Ioi 0)]
    simp
  have hincludeEmbedding : MeasurableEmbedding includePositive :=
    MeasurableEmbedding.id.prodMap
      (MeasurableEmbedding.subtype_coe measurableSet_Ioi)
  rw [Measure.volume_eq_prod]
  calc
    (∫ pair : ℝ × ℝ, positiveSecondExtension function pair) =
        ∫ pair : ℝ × ℝ in positiveHalfPlane,
          positiveSecondExtension function pair := by
      rw [← integral_indicator (by
        dsimp [positiveHalfPlane]
        measurability)]
      apply integral_congr_ae
      filter_upwards with pair
      by_cases hpair : pair ∈ positiveHalfPlane
      · simp [hpair]
      · have hnonpositive : pair.2 ≤ 0 := by
          simpa [positiveHalfPlane] using hpair
        simp [hpair, positiveSecondExtension_of_nonpos function pair.1
          hnonpositive]
    _ = ∫ pair : ℝ × Ioi (0 : ℝ),
        positiveSecondExtension function (includePositive pair)
          ∂(volume : Measure ℝ).prod
            ((volume : Measure ℝ).comap Subtype.val) :=
      (hinclude.integral_comp hincludeEmbedding
        (positiveSecondExtension function)).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with pair
      exact positiveSecondExtension_of_pos function pair.1 pair.2.2

theorem integral_volume_prod_volumeIoiPow (power : ℕ)
    (function : ℝ × Ioi (0 : ℝ) → ℝ) :
    (∫ pair : ℝ × Ioi (0 : ℝ), function pair
        ∂(volume : Measure ℝ).prod (Measure.volumeIoiPow power)) =
      ∫ pair : ℝ × ℝ,
        positiveSecondExtension
          (fun positivePair => positivePair.2.1 ^ power * function positivePair)
          pair := by
  letI : SigmaFinite ((volume : Measure ℝ).comap Subtype.val) :=
    (measurePreserving_subtype_coe (μa := (volume : Measure ℝ))
      (s := Ioi 0) measurableSet_Ioi).sigmaFinite
  rw [Measure.volumeIoiPow]
  simp only [ENNReal.ofReal]
  rw [prod_withDensity_right (by fun_prop),
    integral_withDensity_eq_integral_smul (by fun_prop)]
  calc
    (∫ pair : ℝ × Ioi (0 : ℝ),
        Real.toNNReal (pair.2.1 ^ power) • function pair
          ∂(volume : Measure ℝ).prod
            ((volume : Measure ℝ).comap Subtype.val)) =
        ∫ pair : ℝ × Ioi (0 : ℝ),
          pair.2.1 ^ power * function pair
            ∂(volume : Measure ℝ).prod
              ((volume : Measure ℝ).comap Subtype.val) := by
      apply integral_congr_ae
      filter_upwards with pair
      rw [NNReal.smul_def, Real.coe_toNNReal _
        (pow_nonneg pair.2.2.le power), smul_eq_mul]
    _ = _ := (integral_positiveSecondExtension
      (fun positivePair => positivePair.2.1 ^ power * function positivePair)).symm

noncomputable def poleTailMeasurableEquiv (n : ℕ) :
    E (n + 1) ≃ᵐ ℝ × E n :=
  (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm |>.trans
    ((MeasurableEquiv.piFinSuccAbove
      (fun _ : Fin (n + 1) => ℝ) 0).trans
        (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
          (MeasurableEquiv.toLp 2 (Fin n → ℝ))))

@[simp] theorem poleTailMeasurableEquiv_apply_fst (n : ℕ)
    (vector : E (n + 1)) :
    (poleTailMeasurableEquiv n vector).1 = vector 0 := by
  rfl

@[simp] theorem poleTailMeasurableEquiv_apply_snd (n : ℕ)
    (vector : E (n + 1)) (coordinate : Fin n) :
    (poleTailMeasurableEquiv n vector).2 coordinate = vector coordinate.succ := by
  rfl

theorem poleTailMeasurableEquiv_measurePreserving (n : ℕ) :
    MeasurePreserving (poleTailMeasurableEquiv n) := by
  unfold poleTailMeasurableEquiv
  apply MeasurePreserving.trans
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n + 1)))
  apply MeasurePreserving.trans
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0)
  apply MeasurePreserving.prod
  · exact MeasurePreserving.id volume
  · exact PiLp.volume_preserving_toLp (Fin n)

noncomputable def poleTailVector (n : ℕ) (pole : ℝ) (tail : E n) :
    E (n + 1) :=
  (poleTailMeasurableEquiv n).symm (pole, tail)

@[simp] theorem poleTailVector_zero (n : ℕ) (pole : ℝ) (tail : E n) :
    poleTailVector n pole tail 0 = pole := by
  rw [← poleTailMeasurableEquiv_apply_fst n]
  simp [poleTailVector]

@[simp] theorem poleTailVector_succ (n : ℕ) (pole : ℝ) (tail : E n)
    (coordinate : Fin n) :
    poleTailVector n pole tail coordinate.succ = tail coordinate := by
  rw [← poleTailMeasurableEquiv_apply_snd n]
  simp [poleTailVector]

theorem integral_poleTailRadial (n : ℕ)
    (function : E (n + 2) → ℝ) :
    (∫ vector : E (n + 2), function vector) =
      ∫ parameter : ℝ × (UnitSphere (n + 1) × Ioi (0 : ℝ)),
        function (poleTailVector (n + 1) parameter.1
          (parameter.2.2.1 • parameter.2.1.1))
          ∂(volume : Measure ℝ).prod
            ((sphereSurfaceMeasure (n + 1)).prod
              (Measure.volumeIoiPow n)) := by
  let splitFunction : ℝ × E (n + 1) → ℝ := fun pair =>
    function (poleTailVector (n + 1) pair.1 pair.2)
  have hsplit :
      (∫ vector : E (n + 2), function vector) =
        ∫ pair : ℝ × E (n + 1), splitFunction pair := by
    have htransport :=
      (poleTailMeasurableEquiv_measurePreserving (n + 1)).integral_comp
        (poleTailMeasurableEquiv (n + 1)).measurableEmbedding
        splitFunction
    simpa [splitFunction, poleTailVector] using htransport
  rw [hsplit, integral_real_prod_radialSphere n splitFunction]
  apply integral_congr_ae
  filter_upwards with parameter
  simp [splitFunction, homeomorphUnitSphereProd_symm_apply_coe]

theorem integrable_poleTailRadial_iff (n : ℕ)
    (function : E (n + 2) → ℝ) :
    Integrable function (volume : Measure (E (n + 2))) ↔
      Integrable
        (fun parameter : ℝ × (UnitSphere (n + 1) × Ioi (0 : ℝ)) =>
          function (poleTailVector (n + 1) parameter.1
            (parameter.2.2.1 • parameter.2.1.1)))
        ((volume : Measure ℝ).prod
          ((sphereSurfaceMeasure (n + 1)).prod
            (Measure.volumeIoiPow n))) := by
  let splitFunction : ℝ × E (n + 1) → ℝ := fun pair =>
    function (poleTailVector (n + 1) pair.1 pair.2)
  have hsplit : Integrable function (volume : Measure (E (n + 2))) ↔
      Integrable splitFunction (volume : Measure (ℝ × E (n + 1))) := by
    have htransport :=
      (poleTailMeasurableEquiv_measurePreserving (n + 1)).integrable_comp_emb
        (poleTailMeasurableEquiv (n + 1)).measurableEmbedding
        (g := splitFunction)
    have heq : splitFunction ∘ poleTailMeasurableEquiv (n + 1) = function := by
      funext vector
      simp [splitFunction, poleTailVector]
    rw [← heq]
    exact htransport
  rw [hsplit, Measure.volume_eq_prod,
    integrable_real_prod_radialSphere_iff n splitFunction]
  apply integrable_congr
  filter_upwards with parameter
  simp [splitFunction, homeomorphUnitSphereProd_symm_apply_coe]

noncomputable def poleAngularVector (n : ℕ) (angle : ℝ)
    (direction : UnitSphere n) : E (n + 1) :=
  WithLp.toLp 2 (Fin.cons (Real.cos angle)
    (fun coordinate => Real.sin angle * direction.1 coordinate))

theorem norm_poleAngularVector (n : ℕ) (angle : ℝ)
    (direction : UnitSphere n) :
    ‖poleAngularVector n angle direction‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    EuclideanSpace.norm_sq_eq]
  have hdirection :
      ∑ coordinate : Fin n, direction.1 coordinate ^ 2 = 1 := by
    have hnorm := EuclideanSpace.real_norm_sq_eq direction.1
    rw [mem_sphere_zero_iff_norm.mp direction.2] at hnorm
    simpa using hnorm.symm
  simp only [poleAngularVector, Fin.sum_univ_succ, PiLp.toLp_apply,
    Fin.cons_zero, Fin.cons_succ, Real.norm_eq_abs, sq_abs, mul_pow]
  rw [← Finset.mul_sum, hdirection, mul_one, Real.cos_sq_add_sin_sq]
  norm_num

noncomputable def poleAngularSpherePoint (n : ℕ) (angle : ℝ)
    (direction : UnitSphere n) : UnitSphere (n + 1) :=
  ⟨poleAngularVector n angle direction,
    mem_sphere_zero_iff_norm.mpr (norm_poleAngularVector n angle direction)⟩

theorem continuous_poleAngularVector (n : ℕ) :
    Continuous (fun pair : ℝ × UnitSphere n =>
      poleAngularVector n pair.1 pair.2) := by
  unfold poleAngularVector
  fun_prop

theorem continuous_poleAngularSpherePoint (n : ℕ) :
    Continuous (fun pair : ℝ × UnitSphere n =>
      poleAngularSpherePoint n pair.1 pair.2) := by
  apply continuous_induced_rng.mpr
  exact continuous_poleAngularVector n

noncomputable def polePolarVector (n : ℕ) (radius angle : ℝ)
    (direction : UnitSphere n) : E (n + 1) :=
  poleTailVector n (radius * Real.cos angle)
    ((radius * Real.sin angle) • direction.1)

theorem polePolarVector_eq_smul (n : ℕ) (radius angle : ℝ)
    (direction : UnitSphere n) :
    polePolarVector n radius angle direction =
      radius • poleAngularVector n angle direction := by
  ext coordinate
  refine Fin.cases ?_ (fun tailCoordinate => ?_) coordinate
  · simp [polePolarVector, poleAngularVector]
  · simp [polePolarVector, poleAngularVector, mul_assoc]

theorem norm_polePolarVector_of_nonneg (n : ℕ) {radius : ℝ}
    (hradius : 0 ≤ radius) (angle : ℝ) (direction : UnitSphere n) :
    ‖polePolarVector n radius angle direction‖ = radius := by
  rw [polePolarVector_eq_smul, norm_smul, norm_poleAngularVector,
    mul_one, Real.norm_eq_abs, abs_of_nonneg hradius]

theorem polePolarVector_ne_zero (n : ℕ) {radius : ℝ}
    (hradius : 0 < radius) (angle : ℝ) (direction : UnitSphere n) :
    polePolarVector n radius angle direction ≠ 0 := by
  intro hzero
  have hnorm := congrArg norm hzero
  rw [norm_polePolarVector_of_nonneg n hradius.le, norm_zero] at hnorm
  exact hradius.ne' hnorm

theorem homeomorphUnitSphereProd_polePolarVector_fst (n : ℕ)
    {radius : ℝ} (hradius : 0 < radius) (angle : ℝ)
    (direction : UnitSphere n) :
    ((homeomorphUnitSphereProd (E (n + 1)))
      ⟨polePolarVector n radius angle direction,
        polePolarVector_ne_zero n hradius angle direction⟩).1 =
      poleAngularSpherePoint n angle direction := by
  apply Subtype.ext
  simp only [homeomorphUnitSphereProd_apply_fst_coe]
  rw [norm_polePolarVector_of_nonneg n hradius.le,
    polePolarVector_eq_smul, inv_smul_smul₀ hradius.ne']
  rfl

theorem homeomorphUnitSphereProd_polePolarVector_snd (n : ℕ)
    {radius : ℝ} (hradius : 0 < radius) (angle : ℝ)
    (direction : UnitSphere n) :
    ((homeomorphUnitSphereProd (E (n + 1)))
      ⟨polePolarVector n radius angle direction,
        polePolarVector_ne_zero n hradius angle direction⟩).2.1 = radius := by
  simp [norm_polePolarVector_of_nonneg n hradius.le]

theorem sphereRadialExtension_polePolarVector (n : ℕ)
    (sphereFunction : UnitSphere (n + 1) → ℝ)
    (radialFunction : Ioi (0 : ℝ) → ℝ) {radius : ℝ}
    (hradius : 0 < radius) (angle : ℝ) (direction : UnitSphere n) :
    sphereRadialExtension n sphereFunction radialFunction
        (polePolarVector n radius angle direction) =
      sphereFunction (poleAngularSpherePoint n angle direction) *
        radialFunction ⟨radius, hradius⟩ := by
  rw [sphereRadialExtension_of_ne_zero n sphereFunction radialFunction
      (polePolarVector_ne_zero n hradius angle direction),
    homeomorphUnitSphereProd_polePolarVector_fst n hradius]
  congr 1
  apply congrArg radialFunction
  apply Subtype.ext
  exact homeomorphUnitSphereProd_polePolarVector_snd n hradius angle direction

noncomputable def unitRadialCutoff (radius : Ioi (0 : ℝ)) : ℝ :=
  (Iio (⟨1, by simp⟩ : Ioi (0 : ℝ))).indicator
    (1 : Ioi (0 : ℝ) → ℝ) radius

theorem unitRadialCutoff_integrable (power : ℕ) :
    Integrable unitRadialCutoff (Measure.volumeIoiPow power) := by
  unfold unitRadialCutoff
  apply IntegrableOn.integrable_indicator
  · exact integrableOn_const (C := (1 : ℝ)) (by
    rw [Measure.volumeIoiPow_apply_Iio]
    finiteness)
  · exact measurableSet_Iio

theorem integral_unitRadialCutoff (power : ℕ) :
    (∫ radius : Ioi (0 : ℝ), unitRadialCutoff radius
        ∂Measure.volumeIoiPow power) = 1 / (power + 1 : ℝ) := by
  unfold unitRadialCutoff
  rw [integral_indicator_one measurableSet_Iio,
    Measure.real, Measure.volumeIoiPow_apply_Iio]
  rw [ENNReal.toReal_ofReal (by positivity)]
  norm_num

noncomputable def radialPowerCutoff (power : ℕ) (radius : ℝ) : ℝ :=
  if hradius : 0 < radius then
    radius ^ power * unitRadialCutoff ⟨radius, hradius⟩
  else 0

theorem radialPowerCutoff_of_pos (power : ℕ) {radius : ℝ}
    (hradius : 0 < radius) :
    radialPowerCutoff power radius =
      radius ^ power * unitRadialCutoff ⟨radius, hradius⟩ := by
  simp [radialPowerCutoff, hradius]

theorem integral_radialPowerCutoff (power : ℕ) :
    (∫ radius : ℝ in Ioi 0, radialPowerCutoff power radius) =
      ∫ radius : Ioi (0 : ℝ), unitRadialCutoff radius
        ∂Measure.volumeIoiPow power := by
  letI : SigmaFinite ((volume : Measure ℝ).comap Subtype.val) :=
    (measurePreserving_subtype_coe (μa := (volume : Measure ℝ))
      (s := Ioi 0) measurableSet_Ioi).sigmaFinite
  rw [Measure.volumeIoiPow]
  simp only [ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul (by fun_prop)]
  rw [← integral_subtype_comap measurableSet_Ioi (radialPowerCutoff power)]
  apply integral_congr_ae
  filter_upwards with radius
  rw [radialPowerCutoff_of_pos power radius.2,
    NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg radius.2.le power),
    smul_eq_mul]

noncomputable def positivePoleAngularIntegrand (n : ℕ)
    (sphereFunction : UnitSphere (n + 1) → ℝ)
    (direction : UnitSphere n) (angle : ℝ) : ℝ :=
  if 0 < Real.sin angle then
    Real.sin angle ^ (n - 1) *
      sphereFunction (poleAngularSpherePoint n angle direction)
  else 0

theorem positivePoleAngularIntegrand_of_mem (n : ℕ)
    (sphereFunction : UnitSphere (n + 1) → ℝ)
    (direction : UnitSphere n) {angle : ℝ} (hangle : angle ∈ Ioo 0 Real.pi) :
    positivePoleAngularIntegrand n sphereFunction direction angle =
      Real.sin angle ^ (n - 1) *
        sphereFunction (poleAngularSpherePoint n angle direction) := by
  simp [positivePoleAngularIntegrand, Real.sin_pos_of_mem_Ioo hangle]

theorem integral_positivePoleAngularIntegrand (n : ℕ)
    (sphereFunction : UnitSphere (n + 1) → ℝ)
    (direction : UnitSphere n) :
    (∫ angle : ℝ in Ioo (-Real.pi) Real.pi,
        positivePoleAngularIntegrand n sphereFunction direction angle) =
      ∫ angle : ℝ in Ioo 0 Real.pi,
        Real.sin angle ^ (n - 1) *
          sphereFunction (poleAngularSpherePoint n angle direction) := by
  rw [← integral_indicator (measurableSet_Ioo : MeasurableSet (Ioo (-Real.pi) Real.pi)),
    ← integral_indicator (measurableSet_Ioo : MeasurableSet (Ioo 0 Real.pi))]
  apply integral_congr_ae
  filter_upwards with angle
  by_cases hpositive : angle ∈ Ioo 0 Real.pi
  · have htarget : angle ∈ Ioo (-Real.pi) Real.pi := by
      exact ⟨lt_trans (neg_lt_zero.mpr Real.pi_pos) hpositive.1, hpositive.2⟩
    simp [htarget, hpositive,
      positivePoleAngularIntegrand_of_mem n sphereFunction direction hpositive]
  · by_cases htarget : angle ∈ Ioo (-Real.pi) Real.pi
    · have hnonpositive : angle ≤ 0 := by
        by_contra hnot
        exact hpositive ⟨lt_of_not_ge hnot, htarget.2⟩
      have hsine : Real.sin angle ≤ 0 :=
        Real.sin_nonpos_of_nonpos_of_neg_pi_le hnonpositive htarget.1.le
      simp [htarget, hpositive, positivePoleAngularIntegrand,
        not_lt.mpr hsine]
    · have hnotpositive : angle ∉ Ioo 0 Real.pi := hpositive
      simp [htarget, hnotpositive]

theorem integral_poleRadialSlice (n : ℕ)
    (sphereFunction : UnitSphere (n + 2) → ℝ)
    (direction : UnitSphere (n + 1)) :
    (∫ pair : ℝ × Ioi (0 : ℝ),
        sphereRadialExtension (n + 1) sphereFunction unitRadialCutoff
          (poleTailVector (n + 1) pair.1 (pair.2.1 • direction.1))
          ∂(volume : Measure ℝ).prod (Measure.volumeIoiPow n)) =
      (1 / (n + 2 : ℝ)) *
        ∫ angle : ℝ in Ioo 0 Real.pi,
          Real.sin angle ^ n *
            sphereFunction
              (poleAngularSpherePoint (n + 1) angle direction) := by
  let sliceFunction : ℝ × Ioi (0 : ℝ) → ℝ := fun pair =>
    sphereRadialExtension (n + 1) sphereFunction unitRadialCutoff
      (poleTailVector (n + 1) pair.1 (pair.2.1 • direction.1))
  rw [show (∫ pair : ℝ × Ioi (0 : ℝ),
      sphereRadialExtension (n + 1) sphereFunction unitRadialCutoff
        (poleTailVector (n + 1) pair.1 (pair.2.1 • direction.1))
        ∂(volume : Measure ℝ).prod (Measure.volumeIoiPow n)) =
      ∫ pair : ℝ × Ioi (0 : ℝ), sliceFunction pair
        ∂(volume : Measure ℝ).prod (Measure.volumeIoiPow n) by rfl]
  rw [integral_volume_prod_volumeIoiPow n sliceFunction]
  rw [← integral_comp_polarCoord_symm
    (positiveSecondExtension
      (fun positivePair => positivePair.2.1 ^ n * sliceFunction positivePair))]
  rw [polarCoord_target]
  calc
    (∫ parameter : ℝ × ℝ in Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi,
        parameter.1 •
          positiveSecondExtension
            (fun positivePair =>
              positivePair.2.1 ^ n * sliceFunction positivePair)
            (polarCoord.symm parameter)) =
        ∫ parameter : ℝ × ℝ in Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi,
          radialPowerCutoff (n + 1) parameter.1 *
            positivePoleAngularIntegrand (n + 1)
              sphereFunction direction parameter.2 := by
      apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      intro parameter hparameter
      change parameter.1 *
          positiveSecondExtension
            (fun positivePair =>
              positivePair.2.1 ^ n * sliceFunction positivePair)
            (parameter.1 * Real.cos parameter.2,
              parameter.1 * Real.sin parameter.2) =
        radialPowerCutoff (n + 1) parameter.1 *
          positivePoleAngularIntegrand (n + 1)
            sphereFunction direction parameter.2
      by_cases hsine : 0 < Real.sin parameter.2
      · have htailRadius : 0 < parameter.1 * Real.sin parameter.2 :=
          mul_pos hparameter.1 hsine
        rw [positiveSecondExtension_of_pos _ _ htailRadius,
          show radialPowerCutoff (n + 1) parameter.1 =
            parameter.1 ^ (n + 1) *
              unitRadialCutoff ⟨parameter.1, hparameter.1⟩ from
            radialPowerCutoff_of_pos (n + 1) hparameter.1]
        simp only [sliceFunction]
        rw [show poleTailVector (n + 1)
              (parameter.1 * Real.cos parameter.2)
              ((parameter.1 * Real.sin parameter.2) • direction.1) =
            polePolarVector (n + 1) parameter.1 parameter.2 direction by rfl,
          sphereRadialExtension_polePolarVector (n + 1) sphereFunction
            unitRadialCutoff hparameter.1 parameter.2 direction]
        simp only [positivePoleAngularIntegrand, if_pos hsine,
          Nat.add_sub_cancel]
        ring
      · have htailRadius : parameter.1 * Real.sin parameter.2 ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hparameter.1.le (not_lt.mp hsine)
        rw [positiveSecondExtension_of_nonpos _ _ htailRadius]
        simp [positivePoleAngularIntegrand, hsine]
    _ = (∫ radius : ℝ in Ioi 0,
          radialPowerCutoff (n + 1) radius) *
        ∫ angle : ℝ in Ioo (-Real.pi) Real.pi,
          positivePoleAngularIntegrand (n + 1)
            sphereFunction direction angle := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact integral_prod_mul (radialPowerCutoff (n + 1))
        (positivePoleAngularIntegrand (n + 1) sphereFunction direction)
    _ = _ := by
      rw [integral_radialPowerCutoff, integral_unitRadialCutoff,
        integral_positivePoleAngularIntegrand]
      congr 1
      push_cast
      ring

theorem integral_sphereSurfaceMeasure_pole (n : ℕ)
    (sphereFunction : C(UnitSphere (n + 2), ℝ)) :
    (∫ direction : UnitSphere (n + 2), sphereFunction direction
        ∂sphereSurfaceMeasure (n + 2)) =
      ∫ angle : ℝ in Ioo 0 Real.pi,
        Real.sin angle ^ n *
          ∫ equatorialDirection : UnitSphere (n + 1),
            sphereFunction
              (poleAngularSpherePoint (n + 1) angle equatorialDirection)
              ∂sphereSurfaceMeasure (n + 1) := by
  letI : IsFiniteMeasure (sphereSurfaceMeasure (n + 2)) := by
    unfold sphereSurfaceMeasure
    infer_instance
  letI : IsFiniteMeasure (sphereSurfaceMeasure (n + 1)) := by
    unfold sphereSurfaceMeasure
    infer_instance
  letI : SigmaFinite (sphereSurfaceMeasure (n + 1)) :=
    IsFiniteMeasure.toSigmaFinite _
  let ambientFunction : E (n + 2) → ℝ :=
    sphereRadialExtension (n + 1) sphereFunction unitRadialCutoff
  let parameterFunction : ℝ ×
      (UnitSphere (n + 1) × Ioi (0 : ℝ)) → ℝ := fun parameter =>
    ambientFunction (poleTailVector (n + 1) parameter.1
      (parameter.2.2.1 • parameter.2.1.1))
  let reorderedFunction : UnitSphere (n + 1) ×
      (ℝ × Ioi (0 : ℝ)) → ℝ := fun parameter =>
    ambientFunction (poleTailVector (n + 1) parameter.2.1
      (parameter.2.2.1 • parameter.1.1))
  have hsphereIntegrable :
      Integrable sphereFunction (sphereSurfaceMeasure (n + 2)) :=
    integrableOn_univ.mp
      (sphereFunction.continuous.continuousOn.integrableOn_compact
        (μ := sphereSurfaceMeasure (n + 2)) isCompact_univ)
  have hambientIntegrable :
      Integrable ambientFunction (volume : Measure (E (n + 2))) := by
    exact sphereRadialExtension_integrable (n + 1)
      hsphereIntegrable (unitRadialCutoff_integrable (n + 1))
  have hparameterIntegrable : Integrable parameterFunction
      ((volume : Measure ℝ).prod
        ((sphereSurfaceMeasure (n + 1)).prod
          (Measure.volumeIoiPow n))) := by
    exact (integrable_poleTailRadial_iff n ambientFunction).mp
      hambientIntegrable
  have hreorderedIntegrable : Integrable reorderedFunction
      ((sphereSurfaceMeasure (n + 1)).prod
        ((volume : Measure ℝ).prod (Measure.volumeIoiPow n))) := by
    have htransport :=
      (swapFirstTwoMeasurableEquiv_measurePreserving
        (volume : Measure ℝ) (sphereSurfaceMeasure (n + 1))
        (Measure.volumeIoiPow n)).integrable_comp_emb
        (swapFirstTwoMeasurableEquiv ℝ (UnitSphere (n + 1))
          (Ioi (0 : ℝ))).measurableEmbedding
        (g := reorderedFunction)
    have heq : reorderedFunction ∘
        swapFirstTwoMeasurableEquiv ℝ (UnitSphere (n + 1))
          (Ioi (0 : ℝ)) = parameterFunction := by
      funext parameter
      rfl
    rw [heq] at htransport
    exact htransport.mp hparameterIntegrable
  have hambientPole :
      (∫ vector : E (n + 2), ambientFunction vector) =
        (1 / (n + 2 : ℝ)) *
          ∫ equatorialDirection : UnitSphere (n + 1),
            (∫ angle : ℝ in Ioo 0 Real.pi,
              Real.sin angle ^ n *
                sphereFunction
                  (poleAngularSpherePoint (n + 1) angle
                    equatorialDirection))
              ∂sphereSurfaceMeasure (n + 1) := by
    calc
      (∫ vector : E (n + 2), ambientFunction vector) =
          ∫ parameter : ℝ ×
              (UnitSphere (n + 1) × Ioi (0 : ℝ)),
            parameterFunction parameter
              ∂(volume : Measure ℝ).prod
                ((sphereSurfaceMeasure (n + 1)).prod
                  (Measure.volumeIoiPow n)) := by
        exact integral_poleTailRadial n ambientFunction
      _ = ∫ parameter : UnitSphere (n + 1) ×
              (ℝ × Ioi (0 : ℝ)),
            reorderedFunction parameter
              ∂(sphereSurfaceMeasure (n + 1)).prod
                ((volume : Measure ℝ).prod
                  (Measure.volumeIoiPow n)) := by
        exact integral_swapFirstTwo (volume : Measure ℝ)
          (sphereSurfaceMeasure (n + 1)) (Measure.volumeIoiPow n)
          parameterFunction
      _ = ∫ equatorialDirection : UnitSphere (n + 1),
            ∫ pair : ℝ × Ioi (0 : ℝ),
              reorderedFunction (equatorialDirection, pair)
                ∂(volume : Measure ℝ).prod (Measure.volumeIoiPow n)
              ∂sphereSurfaceMeasure (n + 1) :=
        integral_prod reorderedFunction hreorderedIntegrable
      _ = ∫ equatorialDirection : UnitSphere (n + 1),
            (1 / (n + 2 : ℝ)) *
              (∫ angle : ℝ in Ioo 0 Real.pi,
                Real.sin angle ^ n *
                  sphereFunction
                    (poleAngularSpherePoint (n + 1) angle
                      equatorialDirection))
              ∂sphereSurfaceMeasure (n + 1) := by
        apply integral_congr_ae
        filter_upwards with equatorialDirection
        exact integral_poleRadialSlice n sphereFunction equatorialDirection
      _ = _ := by rw [integral_const_mul]
  let angularFunction : UnitSphere (n + 1) × ℝ → ℝ := fun parameter =>
    Real.sin parameter.2 ^ n *
      sphereFunction
        (poleAngularSpherePoint (n + 1) parameter.2 parameter.1)
  have hangularContinuous : Continuous angularFunction := by
    have hpole : Continuous (fun parameter : UnitSphere (n + 1) × ℝ =>
        poleAngularSpherePoint (n + 1) parameter.2 parameter.1) :=
      by
        have hswap : Continuous (fun parameter : UnitSphere (n + 1) × ℝ =>
            (parameter.2, parameter.1)) := continuous_swap
        exact Continuous.comp
          (g := fun pair : ℝ × UnitSphere (n + 1) =>
            poleAngularSpherePoint (n + 1) pair.1 pair.2)
          (f := fun parameter : UnitSphere (n + 1) × ℝ => (parameter.2, parameter.1))
          (continuous_poleAngularSpherePoint (n + 1)) hswap
    exact (Real.continuous_sin.comp continuous_snd).pow n |>.mul
      (sphereFunction.continuous.comp hpole)
  have hangularCompact : IntegrableOn angularFunction
      (univ ×ˢ Icc (0 : ℝ) Real.pi)
      ((sphereSurfaceMeasure (n + 1)).prod (volume : Measure ℝ)) :=
    hangularContinuous.continuousOn.integrableOn_compact
      (μ := (sphereSurfaceMeasure (n + 1)).prod (volume : Measure ℝ))
      (isCompact_univ.prod isCompact_Icc)
  have hangularSmall : IntegrableOn angularFunction
      (univ ×ˢ Ioo (0 : ℝ) Real.pi)
      ((sphereSurfaceMeasure (n + 1)).prod (volume : Measure ℝ)) :=
    hangularCompact.mono_set
      (Set.prod_mono_right Ioo_subset_Icc_self)
  have hangularIntegrable : Integrable angularFunction
      ((sphereSurfaceMeasure (n + 1)).prod
        ((volume : Measure ℝ).restrict (Ioo 0 Real.pi))) := by
    rw [← Measure.restrict_univ
      (μ := sphereSurfaceMeasure (n + 1)), Measure.prod_restrict]
    exact hangularSmall
  have hangularSwap :
      (∫ equatorialDirection : UnitSphere (n + 1),
          (∫ angle : ℝ in Ioo 0 Real.pi,
            angularFunction (equatorialDirection, angle))
          ∂sphereSurfaceMeasure (n + 1)) =
        ∫ angle : ℝ in Ioo 0 Real.pi,
          (∫ equatorialDirection : UnitSphere (n + 1),
            angularFunction (equatorialDirection, angle)
            ∂sphereSurfaceMeasure (n + 1)) := by
    have hintegrable : Integrable
        (Function.uncurry fun equatorialDirection angle =>
          angularFunction (equatorialDirection, angle))
        ((sphereSurfaceMeasure (n + 1)).prod
          ((volume : Measure ℝ).restrict (Ioo 0 Real.pi))) := by
      change Integrable angularFunction
        ((sphereSurfaceMeasure (n + 1)).prod
          ((volume : Measure ℝ).restrict (Ioo 0 Real.pi)))
      exact hangularIntegrable
    exact integral_integral_swap hintegrable
  have hradialSphere :
      (∫ vector : E (n + 2), ambientFunction vector) =
        (∫ direction : UnitSphere (n + 2), sphereFunction direction
          ∂sphereSurfaceMeasure (n + 2)) * (1 / (n + 2 : ℝ)) := by
    rw [show (∫ vector : E (n + 2), ambientFunction vector) =
      (∫ direction : UnitSphere (n + 2), sphereFunction direction
        ∂sphereSurfaceMeasure (n + 2)) *
          ∫ radius : Ioi (0 : ℝ), unitRadialCutoff radius
            ∂Measure.volumeIoiPow (n + 1) from
      integral_sphereRadialExtension (n + 1) sphereFunction
        unitRadialCutoff,
      integral_unitRadialCutoff]
    congr 1
    push_cast
    ring
  have hconstant : (1 / (n + 2 : ℝ)) ≠ 0 := by positivity
  apply mul_left_cancel₀ hconstant
  calc
    (1 / (n + 2 : ℝ)) *
        ∫ direction : UnitSphere (n + 2), sphereFunction direction
          ∂sphereSurfaceMeasure (n + 2) =
        ∫ vector : E (n + 2), ambientFunction vector := by
      rw [hradialSphere, mul_comm]
    _ = (1 / (n + 2 : ℝ)) *
          ∫ equatorialDirection : UnitSphere (n + 1),
            (∫ angle : ℝ in Ioo 0 Real.pi,
              angularFunction (equatorialDirection, angle))
              ∂sphereSurfaceMeasure (n + 1) := hambientPole
    _ = (1 / (n + 2 : ℝ)) *
          ∫ angle : ℝ in Ioo 0 Real.pi,
            (∫ equatorialDirection : UnitSphere (n + 1),
              angularFunction (equatorialDirection, angle)
              ∂sphereSurfaceMeasure (n + 1)) := by rw [hangularSwap]
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards with angle
      change (∫ equatorialDirection : UnitSphere (n + 1),
          Real.sin angle ^ n *
            sphereFunction
              (poleAngularSpherePoint (n + 1) angle equatorialDirection)
            ∂sphereSurfaceMeasure (n + 1)) = _
      rw [integral_const_mul]

@[simp] theorem poleAngularSpherePoint_zero (n : ℕ) (angle : ℝ)
    (direction : UnitSphere n) :
    (poleAngularSpherePoint n angle direction : E (n + 1)) 0 =
      Real.cos angle :=
  rfl

@[simp] theorem poleAngularSpherePoint_succ (n : ℕ) (angle : ℝ)
    (direction : UnitSphere n) (coordinate : Fin n) :
    (poleAngularSpherePoint n angle direction : E (n + 1)) coordinate.succ =
      Real.sin angle * direction.1 coordinate :=
  rfl

end

end Submission
