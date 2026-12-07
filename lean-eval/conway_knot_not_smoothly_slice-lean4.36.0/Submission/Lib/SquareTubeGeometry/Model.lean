import Submission.Lib.PolyhedralTorus

/-! Polar coordinates for both square factors of the model solid torus. -/

noncomputable section

namespace Submission.Lib.SquareTubeGeometry

open LeanEval.KnotTheory Submission.Lib.PolyhedralTorus Set Metric Topology Filter

abbrev Plane := ℝ × ℝ
abbrev Square := sphere (0 : Plane) 1

/-- The horizontal plane and vertical coordinate in the ambient three-space. -/
def horizontalHeight : R3 ≃ₜ Plane × ℝ where
  toFun x := ((x 0, x 1), x 2)
  invFun p := WithLp.toLp 2 ![p.1.1, p.1.2, p.2]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst.fst
    · exact continuous_fst.snd
    · exact continuous_snd

private def direction (v : Plane) : Square :=
  if h : v = 0 then ⟨(1, 0), by simp [Prod.norm_def]⟩
  else ((homeomorphUnitSphereProd Plane) ⟨v, h⟩).1

private theorem direction_eq {v : Plane} (h : v ≠ 0) :
    (direction v).1 = ‖v‖⁻¹ • v := by
  simp [direction, h]

private theorem direction_continuousOn : ContinuousOn direction ({0}ᶜ : Set Plane) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact ((homeomorphUnitSphereProd Plane).continuous.fst).congr (fun x => by
    have hx : x.val ≠ 0 := x.property
    simp [direction, hx])

/-- The first coordinate goes around the core. The other two are signed
displacement of the square radius from two and signed vertical height. -/
def squareChart : OpenPartialHomeomorph (Square × Plane) R3 where
  toFun p := horizontalHeight.symm ((2 + p.2.1) • p.1.val, p.2.2)
  invFun x := let p := horizontalHeight x
              (direction p.1, ‖p.1‖ - 2, p.2)
  source := {p | 0 < 2 + p.2.1}
  target := {x | (horizontalHeight x).1 ≠ 0}
  map_source' := by
    intro p hp
    change (horizontalHeight (horizontalHeight.symm _)).1 ≠ 0
    rw [horizontalHeight.apply_symm_apply]
    exact smul_ne_zero (ne_of_gt hp) (ne_of_mem_sphere p.1.2 one_ne_zero)
  map_target' := by
    intro x hx
    change 0 < 2 + (‖(horizontalHeight x).1‖ - 2)
    simpa using norm_pos_iff.mpr hx
  left_inv' := by
    rintro ⟨s,v,z⟩ hp
    change 0 < 2 + v at hp
    simp only [horizontalHeight.apply_symm_apply]
    have hs := mem_sphere_zero_iff_norm.mp s.property
    have hn := smul_ne_zero hp.ne' (ne_of_mem_sphere s.2 one_ne_zero)
    apply Prod.ext
    · apply Subtype.ext
      rw [direction_eq hn, norm_smul, Real.norm_eq_abs, abs_of_pos hp, hs,
        mul_one, smul_smul, inv_mul_cancel₀ hp.ne', one_smul]
    · simp [norm_smul, Real.norm_eq_abs, abs_of_pos hp, hs]
  right_inv' := by
    intro x hx
    apply horizontalHeight.injective
    rw [horizontalHeight.apply_symm_apply, direction_eq hx, smul_smul]
    simp [(norm_ne_zero_iff.mpr hx)]
  open_source := isOpen_lt continuous_const (continuous_const.add continuous_snd.fst)
  open_target := isOpen_ne_fun horizontalHeight.continuous.fst continuous_const
  continuousOn_toFun := horizontalHeight.symm.continuous.continuousOn.comp
    (((continuous_const.add continuous_snd.fst).smul (continuous_subtype_val.comp
      continuous_fst)).prodMk continuous_snd.snd).continuousOn (mapsTo_univ _ _)
  continuousOn_invFun := by
    refine (direction_continuousOn.comp horizontalHeight.continuous.fst.continuousOn
      (fun _ hx => hx)).prodMk ?_
    exact ((horizontalHeight.continuous.fst.norm.sub continuous_const).prodMk
      horizontalHeight.continuous.snd).continuousOn

theorem squareChart_depth {p : Square × Plane} (hp : p ∈ squareChart.source) :
    depth (squareChart p) = ‖p.2‖ := by
  have hs := mem_sphere_zero_iff_norm.mp p.1.property
  change 0 < 2 + p.2.1 at hp
  have he : ∀ x : R3, depth x = max |‖(horizontalHeight x).1‖ - 2| |(horizontalHeight x).2| :=
    fun _ => rfl
  rw [he]
  change max |‖(horizontalHeight (horizontalHeight.symm _)).1‖ - 2|
    |(horizontalHeight (horizontalHeight.symm _)).2| = _
  simp [norm_smul, abs_of_pos hp, hs, Prod.norm_def, Real.norm_eq_abs]

def sublevel (r : ℝ) : Set R3 := {x | depth x ≤ r}

theorem depth_nonneg (x : R3) : 0 ≤ depth x :=
  (abs_nonneg _).trans (le_max_right _ _)

theorem continuous_depth : Continuous depth := by delta depth; fun_prop

theorem sublevel_one : sublevel 1 = tube := rfl

theorem sublevel_zero : sublevel 0 = core :=
  Set.ext fun x => (le_antisymm_iff.trans (and_iff_left (depth_nonneg x))).symm

theorem sublevel_mono {r s : ℝ} (h : r ≤ s) : sublevel r ⊆ sublevel s :=
  fun _ hx => le_trans hx h

def productDisk (r : ℝ) : Set (Square × Plane) := univ ×ˢ closedBall 0 r

theorem productDisk_compact (r : ℝ) : IsCompact (productDisk r) :=
  isCompact_univ.prod (isCompact_closedBall _ _)

theorem productDisk_source {r : ℝ} (hr : r < 2) : productDisk r ⊆ squareChart.source := by
  rintro ⟨s,v,z⟩ ⟨_,hv⟩
  change 0 < 2 + v
  have hv' : |v| ≤ r := (le_max_left _ _).trans (mem_closedBall_zero_iff.mp hv)
  linarith [abs_le.mp hv']

theorem sublevel_target {r : ℝ} (hr : r < 2) : sublevel r ⊆ squareChart.target := by
  intro x hx
  change (horizontalHeight x).1 ≠ 0
  change max |‖(horizontalHeight x).1‖ - 2| |(horizontalHeight x).2| ≤ r at hx
  intro hz
  rw [hz, norm_zero] at hx
  have hb := (le_max_left _ _).trans hx
  norm_num at hb
  linarith

theorem squareChart_image_disk {r : ℝ} (hr : r < 2) :
    squareChart '' productDisk r = sublevel r := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (squareChart_depth (productDisk_source hr hp)).le.trans (mem_closedBall_zero_iff.mp hp.2)
  · intro hx
    have ht := sublevel_target hr hx
    refine ⟨squareChart.symm x, ⟨trivial, mem_closedBall_zero_iff.mpr ?_⟩, squareChart.right_inv ht⟩
    rwa [← squareChart_depth (squareChart.map_target ht), squareChart.right_inv ht]

theorem sublevel_compact {r : ℝ} (hr : r < 2) : IsCompact (sublevel r) := by
  rw [← squareChart_image_disk hr]
  exact (productDisk_compact r).image_of_continuousOn
    (squareChart.continuousOn.mono (productDisk_source hr))

/-- Every open neighborhood of one sublevel contains a larger closed sublevel. -/
theorem exists_thicker_sublevel {r : ℝ} (hr : r < 2) {U : Set R3} (hU : IsOpen U)
    (hsub : sublevel r ⊆ U) : ∃ s : ℝ, r < s ∧ s < 2 ∧ sublevel s ⊆ U := by
  obtain ⟨t, hrt, ht⟩ := exists_between hr
  let K := sublevel t \ U
  have hK : IsCompact K := (sublevel_compact ht).diff hU
  by_cases hne : K.Nonempty
  · obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hne continuous_depth.continuousOn
    have hxr : r < depth x := lt_of_not_ge (fun h => hx.2 (hsub h))
    obtain ⟨s, hrs, hsx⟩ := exists_between hxr
    have hst := hsx.le.trans hx.1
    refine ⟨s, hrs, hst.trans_lt ht, ?_⟩
    intro y hy
    by_contra hn
    have hm := hmin (show y ∈ K from ⟨sublevel_mono hst hy, hn⟩)
    exact hsx.not_ge (hm.trans hy)
  · exact ⟨t, hrt, ht, fun x hx => by_contra fun hn => hne ⟨x, hx, hn⟩⟩

end Submission.Lib.SquareTubeGeometry
