import Submission.SphereScaledChart
import Submission.SphereStraighteningData

open scoped unitInterval

noncomputable section

namespace Submission.SphereRegularSingleton

open Submission.SphereRegularApprox

variable {m : ℕ}
variable
  {p : GenLoop (Fin (m + 1)) (UnitSphere m)
    (SphereGenerator.canonicalBasepoint m)}
  {t : Fin (m + 1) → I}
  {model : SphereRegularLocal.LocalModel p t}

def chartScale (D : SphereStraighteningData.Datum p t model) : ℝ :=
  D.matrixScale / D.localDatum.scale

theorem localDatum_scale_le_one
    (D : SphereStraighteningData.Datum p t model) :
    D.localDatum.scale ≤ 1 := by
  let i : Fin (m + 1) := 0
  exact (D.localDatum.scale_le_left i).trans
    (D.localDatum.center i).property.2

theorem chartScale_one_le
    (D : SphereStraighteningData.Datum p t model) :
    1 ≤ chartScale D := by
  apply (le_div_iff₀ D.localDatum.scale_pos).2
  simpa only [one_mul] using
    (localDatum_scale_le_one D).trans D.matrixScale_one_le

theorem chartScale_pos
    (D : SphereStraighteningData.Datum p t model) :
    0 < chartScale D :=
  zero_lt_one.trans_le (chartScale_one_le D)

theorem one_le_chartScale_mul_farLower
    (D : SphereStraighteningData.Datum p t model) :
    1 ≤ chartScale D * D.farLower := by
  rw [chartScale, div_mul_eq_mul_div]
  apply (le_div_iff₀ D.localDatum.scale_pos).2
  have hfar :
      D.localDatum.scale ≤ D.matrixScale * D.farLower :=
    (div_le_iff₀ D.farLower_pos).1 D.far_requirement
  simpa only [one_mul] using hfar

theorem one_le_chartScale_mul_transition
    (D : SphereStraighteningData.Datum p t model) :
    1 ≤ chartScale D *
      ((D.lower / 2) * D.localDatum.scale) := by
  have hLc : 2 ≤ D.matrixScale * D.lower :=
    (div_le_iff₀ D.lower_pos).1 D.transition_requirement
  have hhalf : 1 ≤ D.matrixScale * D.lower / 2 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    simpa only [one_mul] using hLc
  calc
    1 ≤ D.matrixScale * D.lower / 2 := hhalf
    _ = chartScale D *
        ((D.lower / 2) * D.localDatum.scale) := by
      rw [chartScale]
      field_simp [ne_of_gt D.localDatum.scale_pos]

def blendCoefficient
    (D : SphereStraighteningData.Datum p t model)
    (z : I × (Fin (m + 1) → I)) : ℝ :=
  (z.1 : ℝ) * SphereSingletonGeometry.cutoff D.localDatum z.2

theorem blendCoefficient_nonneg
    (D : SphereStraighteningData.Datum p t model)
    (z : I × (Fin (m + 1) → I)) :
    0 ≤ blendCoefficient D z :=
  mul_nonneg z.1.property.1
    (SphereSingletonGeometry.cutoff_nonneg D.localDatum z.2)

theorem blendCoefficient_le_one
    (D : SphereStraighteningData.Datum p t model)
    (z : I × (Fin (m + 1) → I)) :
    blendCoefficient D z ≤ 1 :=
  mul_le_one₀ z.1.property.2
    (SphereSingletonGeometry.cutoff_nonneg D.localDatum z.2)
    (SphereSingletonGeometry.cutoff_le_one D.localDatum z.2)

def blendedVector
    (D : SphereStraighteningData.Datum p t model)
    (z : I × (Fin (m + 1) → I)) : Domain m :=
  let a := blendCoefficient D z
  (1 - a) • horizontal m (p z.2 : Target m) +
    a • model.derivative.toEuclideanLin
      (cubeDomain m z.2 - cubeDomain m t)

theorem continuous_blendedVector
    (D : SphereStraighteningData.Datum p t model) :
    Continuous (blendedVector D) := by
  have hcoefficient : Continuous (blendCoefficient D) := by
    unfold blendCoefficient
    exact
      (continuous_subtype_val.comp continuous_fst).mul <|
        (SphereSingletonGeometry.continuous_cutoff
          D.localDatum).comp continuous_snd
  have hp :
      Continuous
        (fun z : I × (Fin (m + 1) → I) =>
          (p z.2 : Target m)) :=
    continuous_subtype_val.comp
      (p.1.continuous.comp continuous_snd)
  have hhorizontal :
      Continuous
        (fun z : I × (Fin (m + 1) → I) =>
          horizontal m (p z.2 : Target m)) :=
    (contDiff_horizontal m).continuous.comp hp
  have hinput :
      Continuous
        (fun z : I × (Fin (m + 1) → I) =>
          cubeDomain m z.2 - cubeDomain m t) :=
    ((continuous_cubeDomain m).comp continuous_snd).sub
      continuous_const
  have hlinear :
      Continuous
        (fun z : I × (Fin (m + 1) → I) =>
          model.derivative.toEuclideanLin
            (cubeDomain m z.2 - cubeDomain m t)) := by
    change Continuous
      (fun z : I × (Fin (m + 1) → I) =>
        (Matrix.toEuclideanCLM (n := Fin (m + 1)) (𝕜 := ℝ)
          model.derivative)
            (cubeDomain m z.2 - cubeDomain m t))
    exact
      (Matrix.toEuclideanCLM (n := Fin (m + 1)) (𝕜 := ℝ)
        model.derivative).continuous.comp hinput
  unfold blendedVector blendCoefficient
  exact
    ((continuous_const.sub hcoefficient).smul hhorizontal).add
      (hcoefficient.smul hlinear)

def straighteningMap
    (D : SphereStraighteningData.Datum p t model)
    (z : I × (Fin (m + 1) → I)) : UnitSphere m :=
  if 0 ≤ vertical m (p z.2) then
    SphereBubble.map m (chartScale D • blendedVector D z)
  else
    SphereGenerator.canonicalBasepoint m

theorem cutoff_eq_zero_of_vertical_eq_zero
    (D : SphereStraighteningData.Datum p t model)
    (u : Fin (m + 1) → I)
    (hu : vertical m (p u) = 0) :
    SphereSingletonGeometry.cutoff D.localDatum u = 0 := by
  apply SphereSingletonGeometry.cutoff_eq_zero_of_two_scale_le_norm
  rw [D.center_eq]
  by_contra hnot
  have hlt :
      ‖cubeDomain m u - cubeDomain m t‖ <
        2 * D.localDatum.scale :=
    lt_of_not_ge hnot
  have hpos := D.local_vertical u hlt
  linarith

theorem continuous_straighteningMap
    (D : SphereStraighteningData.Datum p t model) :
    Continuous (straighteningMap D) := by
  let k : I × (Fin (m + 1) → I) → ℝ :=
    fun z => vertical m (p z.2)
  have hk : Continuous k := by
    dsimp only [k]
    fun_prop
  have hupper :
      Continuous
        (fun z : I × (Fin (m + 1) → I) =>
          SphereBubble.map m
            (chartScale D • blendedVector D z)) :=
    (SphereBubble.continuous_map m).comp <|
      (continuous_const_smul (chartScale D)).comp
        (continuous_blendedVector D)
  change Continuous
    (fun z : I × (Fin (m + 1) → I) =>
      if (fun _ => (0 : ℝ)) z ≤ k z then
        SphereBubble.map m
          (chartScale D • blendedVector D z)
      else SphereGenerator.canonicalBasepoint m)
  exact Continuous.if_le hupper continuous_const continuous_const hk
    fun z hz => SphereBubble.map_eq_canonicalBasepoint_of_one_le_norm m <| by
      have hcutoff :
          SphereSingletonGeometry.cutoff D.localDatum z.2 = 0 :=
        cutoff_eq_zero_of_vertical_eq_zero D z.2 hz.symm
      have hblend :
          blendedVector D z =
            horizontal m (p z.2 : Target m) := by
        simp [blendedVector, blendCoefficient, hcutoff]
      rw [hblend, norm_smul, Real.norm_eq_abs,
        abs_of_pos (chartScale_pos D),
        SphereUpperChart.norm_horizontal_eq_one_of_vertical_eq_zero
          (p z.2) hz.symm, mul_one]
      exact chartScale_one_le D

@[simp]
theorem straighteningMap_zero
    (D : SphereStraighteningData.Datum p t model)
    (u : Fin (m + 1) → I) :
    straighteningMap D (0, u) =
      SphereScaledChart.map (chartScale D) (p u) := by
  simp [straighteningMap, SphereScaledChart.map,
    blendedVector, blendCoefficient] <;> congr

theorem linearInput_eq
    (D : SphereStraighteningData.Datum p t model)
    (u : Fin (m + 1) → I) :
    D.matrixScale • model.derivative.toEuclideanLin
        (SphereBubble.localCoordinates D.localDatum u) =
      chartScale D • model.derivative.toEuclideanLin
        (cubeDomain m u - cubeDomain m t) := by
  rw [SphereBubble.localCoordinates, D.center_eq]
  simp only [map_smul, smul_smul, chartScale, div_eq_mul_inv]

theorem lower_norm_blend
    {c r a : ℝ} {F A : Domain m}
    (hc : 0 ≤ c) (hr : 0 ≤ r)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hA : c * r ≤ ‖A‖)
    (herror : ‖F - A‖ ≤ (c / 2) * r) :
    (c / 2) * r ≤ ‖(1 - a) • F + a • A‖ := by
  let B : Domain m := (1 - a) • F + a • A
  have hidentity :
      A = B - (1 - a) • (F - A) := by
    dsimp only [B]
    module
  have htri :
      ‖A‖ ≤ ‖B‖ + ‖(1 - a) • (F - A)‖ := by
    calc
      ‖A‖ = ‖B - (1 - a) • (F - A)‖ :=
        congrArg norm hidentity
      _ ≤ ‖B‖ + ‖(1 - a) • (F - A)‖ :=
        norm_sub_le (B : Domain m) ((1 - a) • (F - A))
  have hscaleError :
      ‖(1 - a) • (F - A)‖ ≤ (c / 2) * r := by
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ha1)]
    calc
      (1 - a) * ‖F - A‖ ≤
          (1 - a) * ((c / 2) * r) :=
        mul_le_mul_of_nonneg_left herror
          (sub_nonneg.mpr ha1)
      _ ≤ (c / 2) * r := by
        have hcr : 0 ≤ (c / 2) * r :=
          mul_nonneg (div_nonneg hc (by norm_num)) hr
        nlinarith
  linarith

theorem one_le_norm_scaled_blended_of_transition
    (D : SphereStraighteningData.Datum p t model)
    (s : I) (u : Fin (m + 1) → I)
    (hscale :
      D.localDatum.scale <
        ‖cubeDomain m u - cubeDomain m t‖)
    (hlocal :
      ‖cubeDomain m u - cubeDomain m t‖ <
        2 * D.localDatum.scale) :
    1 ≤
      ‖chartScale D • blendedVector D (s, u)‖ := by
  let r := ‖cubeDomain m u - cubeDomain m t‖
  let F := horizontal m (p u : Target m)
  let A := model.derivative.toEuclideanLin
    (cubeDomain m u - cubeDomain m t)
  let a := blendCoefficient D (s, u)
  have hF :
      F = model.coordinate (cubeDomain m u) :=
    D.local_horizontal u hlocal
  have hA :
      D.lower * r ≤ ‖A‖ :=
    D.matrix_lower _
  have herror :
      ‖F - A‖ ≤ (D.lower / 2) * r := by
    rw [hF]
    exact D.taylor u hlocal
  have hlower :
      (D.lower / 2) * r ≤
        ‖(1 - a) • F + a • A‖ :=
    lower_norm_blend D.lower_pos.le (norm_nonneg _)
      (blendCoefficient_nonneg D (s, u))
      (blendCoefficient_le_one D (s, u)) hA herror
  have htransition :
      (D.lower / 2) * D.localDatum.scale ≤
        ‖blendedVector D (s, u)‖ := by
    change
      (D.lower / 2) * D.localDatum.scale ≤
        ‖(1 - a) • F + a • A‖
    exact
      (mul_le_mul_of_nonneg_left hscale.le
        (div_pos D.lower_pos (by norm_num)).le).trans hlower
  rw [norm_smul, Real.norm_eq_abs,
    abs_of_pos (chartScale_pos D)]
  exact (one_le_chartScale_mul_transition D).trans <|
    mul_le_mul_of_nonneg_left htransition
      (chartScale_pos D).le

theorem one_le_norm_scaled_horizontal_of_far
    (D : SphereStraighteningData.Datum p t model)
    (u : Fin (m + 1) → I)
    (hfar :
      2 * D.localDatum.scale ≤
        ‖cubeDomain m u - cubeDomain m t‖)
    (hupper : 0 ≤ vertical m (p u)) :
    1 ≤
      ‖chartScale D • horizontal m (p u : Target m)‖ := by
  rw [norm_smul, Real.norm_eq_abs,
    abs_of_pos (chartScale_pos D)]
  exact (one_le_chartScale_mul_farLower D).trans <|
    mul_le_mul_of_nonneg_left (D.far_horizontal u hfar hupper)
      (chartScale_pos D).le

theorem one_le_norm_matrixInput_of_scale_lt
    (D : SphereStraighteningData.Datum p t model)
    (u : Fin (m + 1) → I)
    (hscale :
      D.localDatum.scale <
        ‖cubeDomain m u - cubeDomain m t‖) :
    1 ≤
      ‖D.matrixScale • model.derivative.toEuclideanLin
        (SphereBubble.localCoordinates D.localDatum u)‖ := by
  apply D.matrixBoundary
  have hnorm :=
    SphereSingletonGeometry.norm_sub_eq_scale_mul_norm_localCoordinates
      D.localDatum u
  rw [D.center_eq] at hnorm
  have hcoordinates :
      ‖SphereBubble.localCoordinates D.localDatum u‖ =
        ‖cubeDomain m u - cubeDomain m t‖ /
          D.localDatum.scale := by
    apply (eq_div_iff (ne_of_gt D.localDatum.scale_pos)).2
    rw [hnorm]
    exact mul_comm _ _
  rw [hcoordinates]
  apply (le_div_iff₀ D.localDatum.scale_pos).2
  simpa only [one_mul] using hscale.le

@[simp]
theorem straighteningMap_one
    (D : SphereStraighteningData.Datum p t model)
    (u : Fin (m + 1) → I) :
    straighteningMap D (1, u) =
      SphereLinearBubble.scaledMatrixLocalGenLoop
        D.localDatum model.derivative D.matrixScale
        D.matrixBoundary u := by
  by_cases hinside :
      ‖cubeDomain m u - cubeDomain m t‖ ≤
        D.localDatum.scale
  · have hcutoff :=
      SphereSingletonGeometry.cutoff_eq_one_of_norm_le
        D.localDatum u <| by simpa [D.center_eq] using hinside
    have hlocal :
        ‖cubeDomain m u - cubeDomain m t‖ <
          2 * D.localDatum.scale :=
      hinside.trans_lt <| by linarith [D.localDatum.scale_pos]
    have hupper : 0 ≤ vertical m (p u) :=
      (D.local_vertical u hlocal).le
    rw [straighteningMap, if_pos hupper]
    change
      SphereBubble.map m
          (chartScale D • blendedVector D (1, u)) =
        SphereBubble.map m
          (D.matrixScale • model.derivative.toEuclideanLin
            (SphereBubble.localCoordinates D.localDatum u))
    rw [linearInput_eq D u]
    congr 2
    simp [blendedVector, blendCoefficient, hcutoff]
  · have hscale :
        D.localDatum.scale <
          ‖cubeDomain m u - cubeDomain m t‖ :=
      lt_of_not_ge hinside
    have hmatrix :
        1 ≤
          ‖D.matrixScale • model.derivative.toEuclideanLin
            (SphereBubble.localCoordinates D.localDatum u)‖ :=
      one_le_norm_matrixInput_of_scale_lt D u hscale
    have hright :
        SphereLinearBubble.scaledMatrixLocalGenLoop
            D.localDatum model.derivative D.matrixScale
            D.matrixBoundary u =
          SphereGenerator.canonicalBasepoint m :=
      SphereBubble.map_eq_canonicalBasepoint_of_one_le_norm m hmatrix
    rw [hright]
    by_cases hupper : 0 ≤ vertical m (p u)
    · rw [straighteningMap, if_pos hupper]
      apply SphereBubble.map_eq_canonicalBasepoint_of_one_le_norm
      by_cases hfar :
          2 * D.localDatum.scale ≤
            ‖cubeDomain m u - cubeDomain m t‖
      · have hcutoff :=
          SphereSingletonGeometry.cutoff_eq_zero_of_two_scale_le_norm
            D.localDatum u <| by simpa [D.center_eq] using hfar
        have hblend :
            blendedVector D (1, u) =
              horizontal m (p u : Target m) := by
          simp [blendedVector, blendCoefficient, hcutoff]
        rw [hblend]
        exact
          one_le_norm_scaled_horizontal_of_far D u hfar hupper
      · exact one_le_norm_scaled_blended_of_transition
          D 1 u hscale (lt_of_not_ge hfar)
    · rw [straighteningMap, if_neg hupper]

/-- The scaled upper-chart representative straightens to the local matrix
bubble through a homotopy relative to the cubical boundary. -/
def straighteningHomotopyRel
    (D : SphereStraighteningData.Datum p t model) :
    (SphereScaledChart.genLoop (chartScale D)
      (chartScale_one_le D) p).1.HomotopyRel
      (SphereLinearBubble.scaledMatrixLocalGenLoop
        D.localDatum model.derivative D.matrixScale
        D.matrixBoundary).1
      (Cube.boundary (Fin (m + 1))) where
  toFun := straighteningMap D
  continuous_toFun := continuous_straighteningMap D
  map_zero_left := straighteningMap_zero D
  map_one_left := straighteningMap_one D
  prop' s u hu := by
    change
      straighteningMap D (s, u) =
        SphereScaledChart.genLoop (chartScale D)
          (chartScale_one_le D) p u
    have hpbase : p u = SphereGenerator.canonicalBasepoint m :=
      p.property u hu
    rw [show
      SphereScaledChart.genLoop (chartScale D)
          (chartScale_one_le D) p u =
        SphereGenerator.canonicalBasepoint m by
      change SphereScaledChart.map (chartScale D) (p u) =
        SphereGenerator.canonicalBasepoint m
      rw [hpbase]
      exact SphereScaledChart.map_basepoint (chartScale D)]
    rw [straighteningMap, hpbase]
    simp [vertical, coe_canonicalBasepoint]

theorem singleton_regular_class_eq_or_inverse
    (p : GenLoop (Fin (m + 1)) (UnitSphere m)
      (SphereGenerator.canonicalBasepoint m))
    (hfinite :
      {t | p t =
        -(SphereGenerator.canonicalBasepoint m)}.Finite)
    (hcard : hfinite.toFinset.card = 1)
    (hregular : SphereRegularLocal.HasRegularAntipode p) :
    (Quotient.mk' p :
        HomotopyGroup.Pi (m + 1) (UnitSphere m)
          (SphereGenerator.canonicalBasepoint m)) =
        SphereGenerator.canonicalGeneratorClass m ∨
      (Quotient.mk' p :
        HomotopyGroup.Pi (m + 1) (UnitSphere m)
          (SphereGenerator.canonicalBasepoint m)) =
        (SphereGenerator.canonicalGeneratorClass m)⁻¹ := by
  obtain ⟨t, ht, hunique⟩ :=
    SphereSingletonGeometry.exists_unique_root_of_card_eq_one
      p hfinite hcard
  obtain ⟨model⟩ := hregular t ht
  obtain ⟨D⟩ :=
    SphereStraighteningData.exists_datum p t ht hunique model
  have hchart :
      GenLoop.Homotopic p
        (SphereScaledChart.genLoop (chartScale D)
          (chartScale_one_le D) p) :=
    SphereScaledChart.genLoop_homotopic
      (chartScale D) (chartScale_one_le D) p
  have hstraight :
      GenLoop.Homotopic
        (SphereScaledChart.genLoop (chartScale D)
          (chartScale_one_le D) p)
        (SphereLinearBubble.scaledMatrixLocalGenLoop
          D.localDatum model.derivative D.matrixScale
          D.matrixBoundary) :=
    ⟨straighteningHomotopyRel D⟩
  rcases D.matrixClass with hclass | hclass
  · exact Or.inl <|
      (Quotient.sound (hchart.trans hstraight)).trans hclass
  · exact Or.inr <|
      (Quotient.sound (hchart.trans hstraight)).trans hclass

theorem singleton_regular_exists_zpow
    (p : GenLoop (Fin (m + 1)) (UnitSphere m)
      (SphereGenerator.canonicalBasepoint m))
    (hfinite :
      {t | p t =
        -(SphereGenerator.canonicalBasepoint m)}.Finite)
    (hcard : hfinite.toFinset.card = 1)
    (hregular : SphereRegularLocal.HasRegularAntipode p) :
    ∃ z : ℤ,
      (Quotient.mk' p :
        HomotopyGroup.Pi (m + 1) (UnitSphere m)
          (SphereGenerator.canonicalBasepoint m)) =
        SphereGenerator.canonicalGeneratorClass m ^ z := by
  rcases singleton_regular_class_eq_or_inverse
      p hfinite hcard hregular with h | h
  · exact ⟨1, by simpa using h⟩
  · exact ⟨-1, by simpa using h⟩

end Submission.SphereRegularSingleton
