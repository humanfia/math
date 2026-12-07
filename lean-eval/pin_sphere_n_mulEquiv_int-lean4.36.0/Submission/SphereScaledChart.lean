import Submission.SphereUpperChart

open scoped unitInterval

noncomputable section

namespace Submission.SphereScaledChart

open Submission.SphereRegularApprox

variable {m : ℕ}

/-- Collapse the lower hemisphere and use an arbitrary radial scale on the
upper stereographic coordinate. -/
def map (K : ℝ) (y : UnitSphere m) : UnitSphere m :=
  if 0 ≤ vertical m y then
    SphereBubble.map m (K • horizontal m y)
  else
    SphereGenerator.canonicalBasepoint m

theorem continuous_map (K : ℝ) (hK : 1 ≤ K) :
    Continuous (map (m := m) K) := by
  let k : UnitSphere m → ℝ := fun y => vertical m y
  have hk : Continuous k :=
    (contDiff_vertical m).continuous.comp continuous_subtype_val
  have hupper :
      Continuous
        (fun y : UnitSphere m =>
          SphereBubble.map m (K • horizontal m y)) :=
    (SphereBubble.continuous_map m).comp <|
      (continuous_const_smul K).comp <|
        (contDiff_horizontal m).continuous.comp continuous_subtype_val
  change Continuous
    (fun y : UnitSphere m =>
      if (fun _ => (0 : ℝ)) y ≤ k y then
        SphereBubble.map m (K • horizontal m y)
      else SphereGenerator.canonicalBasepoint m)
  exact Continuous.if_le hupper continuous_const continuous_const hk
    fun y hy => SphereBubble.map_eq_canonicalBasepoint_of_one_le_norm m <| by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hK),
        SphereUpperChart.norm_horizontal_eq_one_of_vertical_eq_zero y hy.symm,
        mul_one]
      exact hK

@[simp]
theorem map_basepoint (K : ℝ) :
    map K (SphereGenerator.canonicalBasepoint m) =
      SphereGenerator.canonicalBasepoint m := by
  rw [map, if_neg]
  simp [vertical, SphereRegularApprox.coe_canonicalBasepoint]

@[simp]
theorem map_antipode (K : ℝ) :
    map K (-(SphereGenerator.canonicalBasepoint m)) =
      -(SphereGenerator.canonicalBasepoint m) := by
  have hvertical :
      vertical m
          (-(SphereGenerator.canonicalBasepoint m) : UnitSphere m) = 1 := by
    simp [vertical, SphereRegularApprox.coe_canonicalBasepoint]
  rw [map, if_pos (by rw [hvertical]; norm_num),
    SphereUpperChart.horizontal_antipode, smul_zero,
    SphereBubble.map_zero]

/-- Linear interpolation between two scales, applied in the upper chart. -/
def scaleHomotopyMap (K L : ℝ)
    (z : I × UnitSphere m) : UnitSphere m :=
  let c : ℝ := (1 - (z.1 : ℝ)) * K + (z.1 : ℝ) * L
  if 0 ≤ vertical m z.2 then
    SphereBubble.map m (c • horizontal m z.2)
  else
    SphereGenerator.canonicalBasepoint m

theorem coefficient_one_le
    (K L : ℝ) (hK : 1 ≤ K) (hL : 1 ≤ L) (s : I) :
    1 ≤ (1 - (s : ℝ)) * K + (s : ℝ) * L := by
  calc
    1 = (1 - (s : ℝ)) * 1 + (s : ℝ) * 1 := by ring
    _ ≤ (1 - (s : ℝ)) * K + (s : ℝ) * L :=
      add_le_add
        (mul_le_mul_of_nonneg_left hK
          (sub_nonneg.mpr s.property.2))
        (mul_le_mul_of_nonneg_left hL s.property.1)

theorem continuous_scaleHomotopyMap
    (K L : ℝ) (hK : 1 ≤ K) (hL : 1 ≤ L) :
    Continuous (scaleHomotopyMap (m := m) K L) := by
  let c : I × UnitSphere m → ℝ :=
    fun z => (1 - (z.1 : ℝ)) * K + (z.1 : ℝ) * L
  let k : I × UnitSphere m → ℝ := fun z => vertical m z.2
  have hc : Continuous c := by
    dsimp only [c]
    fun_prop
  have hk : Continuous k := by
    dsimp only [k]
    fun_prop
  have hhorizontal :
      Continuous
        (fun z : I × UnitSphere m => horizontal m z.2) := by
    fun_prop
  have hupper :
      Continuous
        (fun z : I × UnitSphere m =>
          SphereBubble.map m (c z • horizontal m z.2)) :=
    (SphereBubble.continuous_map m).comp (hc.smul hhorizontal)
  change Continuous
    (fun z : I × UnitSphere m =>
      if (fun _ => (0 : ℝ)) z ≤ k z then
        SphereBubble.map m (c z • horizontal m z.2)
      else SphereGenerator.canonicalBasepoint m)
  exact Continuous.if_le hupper continuous_const continuous_const hk
    fun z hz => SphereBubble.map_eq_canonicalBasepoint_of_one_le_norm m <| by
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (zero_le_one.trans
          (coefficient_one_le K L hK hL z.1)),
        SphereUpperChart.norm_horizontal_eq_one_of_vertical_eq_zero
          z.2 hz.symm, mul_one]
      exact coefficient_one_le K L hK hL z.1

@[simp]
theorem scaleHomotopyMap_zero
    (K L : ℝ) (y : UnitSphere m) :
    scaleHomotopyMap K L (0, y) = map K y := by
  simp [scaleHomotopyMap, map] <;> congr

@[simp]
theorem scaleHomotopyMap_one
    (K L : ℝ) (y : UnitSphere m) :
    scaleHomotopyMap K L (1, y) = map L y := by
  simp [scaleHomotopyMap, map] <;> congr

/-- Changing an upper-chart scale through values at least one is a homotopy
relative to the canonical basepoint. -/
def scaleHomotopyRel
    (K L : ℝ) (hK : 1 ≤ K) (hL : 1 ≤ L) :
    (⟨map K, continuous_map K hK⟩ :
      C(UnitSphere m, UnitSphere m)).HomotopyRel
      (⟨map L, continuous_map L hL⟩ :
        C(UnitSphere m, UnitSphere m))
      {SphereGenerator.canonicalBasepoint m} where
  toFun := scaleHomotopyMap K L
  continuous_toFun := continuous_scaleHomotopyMap K L hK hL
  map_zero_left := scaleHomotopyMap_zero K L
  map_one_left := scaleHomotopyMap_one K L
  prop' s y hy := by
    rw [Set.mem_singleton_iff] at hy
    subst y
    change
      scaleHomotopyMap K L
          (s, SphereGenerator.canonicalBasepoint m) =
        map K (SphereGenerator.canonicalBasepoint m)
    rw [map_basepoint]
    simp [scaleHomotopyMap, vertical,
      SphereRegularApprox.coe_canonicalBasepoint]

/-- Postcompose a generalized loop by the arbitrarily scaled upper chart. -/
def genLoop (K : ℝ) (hK : 1 ≤ K)
    (q : GenLoop (Fin (m + 1)) (UnitSphere m)
      (SphereGenerator.canonicalBasepoint m)) :
    GenLoop (Fin (m + 1)) (UnitSphere m)
      (SphereGenerator.canonicalBasepoint m) :=
  ⟨⟨fun t => map K (q t),
      (continuous_map K hK).comp q.1.continuous⟩,
    fun t ht => (congrArg (map K) (q.property t ht)).trans
      (map_basepoint K)⟩

theorem genLoop_scale_homotopic
    (K L : ℝ) (hK : 1 ≤ K) (hL : 1 ≤ L)
    (q : GenLoop (Fin (m + 1)) (UnitSphere m)
      (SphereGenerator.canonicalBasepoint m)) :
    GenLoop.Homotopic (genLoop K hK q) (genLoop L hL q) := by
  refine ⟨{
    toHomotopy :=
      (scaleHomotopyRel K L hK hL).toHomotopy.compContinuousMap q.1
    prop' := ?_
  }⟩
  intro s t ht
  change scaleHomotopyRel K L hK hL (s, q t) = map K (q t)
  exact (scaleHomotopyRel K L hK hL).prop' s _
    (Set.mem_singleton_iff.mpr (q.property t ht))

/-- A fixed upper cap whose chart scale is positive. -/
def referenceDatum : SphereCap.Datum where
  cutoff := 1 / 2
  neg_one_lt := by norm_num
  lt_one := by norm_num

theorem referenceDatum_cutoff_pos :
    0 < referenceDatum.cutoff := by
  norm_num [referenceDatum]

/-- Every scale at least the fixed chart scale is homotopic to the identity
on based cubical loops. -/
theorem genLoop_homotopic
    (K : ℝ)
    (hKone : 1 ≤ K)
    (q : GenLoop (Fin (m + 1)) (UnitSphere m)
      (SphereGenerator.canonicalBasepoint m)) :
    GenLoop.Homotopic q
      (genLoop K hKone q) := by
  have hscalePos : 0 < SphereUpperChart.scale referenceDatum :=
    SphereUpperChart.scale_pos referenceDatum
      referenceDatum_cutoff_pos
  have hscaleOne : 1 ≤ (SphereUpperChart.scale referenceDatum)⁻¹ :=
    (one_le_inv₀ hscalePos).2
      (SphereUpperChart.scale_le_one referenceDatum)
  have heq :
      SphereUpperChart.genLoop referenceDatum
          referenceDatum_cutoff_pos q =
        genLoop (SphereUpperChart.scale referenceDatum)⁻¹
          hscaleOne q := by
    apply GenLoop.ext
    intro t
    rfl
  exact
    (SphereUpperChart.genLoop_homotopic referenceDatum
      referenceDatum_cutoff_pos q).trans <| by
    rw [heq]
    exact genLoop_scale_homotopic
      (SphereUpperChart.scale referenceDatum)⁻¹ K
      hscaleOne hKone q

end Submission.SphereScaledChart
