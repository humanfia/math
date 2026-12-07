import Submission.Lib.PolyhedralTorus

/-! Square polar coordinates on the fixed solid torus. -/

open Set Metric LeanEval.KnotTheory Submission.Lib.PolyhedralTorus Filter Topology

noncomputable section
namespace Submission.Obl.Piccirillo__fillModelSolidTorusBoundary

abbrev Plane := ℝ × ℝ
abbrev Square := sphere (0 : Plane) 1
abbrev Disk := closedBall (0 : Plane) 1
abbrev Rim := Square × Square

def horizontal (x : R3) : Plane := (x 0, x 1)

def fiber (x : R3) : Plane := (‖horizontal x‖ - 2, x 2)

theorem depth_eq (x : R3) : depth x = ‖fiber x‖ := rfl

theorem continuous_horizontal : Continuous horizontal := by
  unfold horizontal
  fun_prop

theorem continuous_fiber : Continuous fiber :=
  (continuous_horizontal.norm.sub continuous_const).prodMk (by fun_prop)

theorem continuous_depth : Continuous depth := continuous_fiber.norm

theorem closed_tube : IsClosed tube := isClosed_le continuous_depth continuous_const

theorem horizontal_pos (x : tube) : 0 < ‖horizontal x.val‖ := by
  have h : depth x.val ≤ 1 := x.property
  have h' : |‖horizontal x.val‖ - 2| ≤ 1 := (le_max_left _ _).trans h
  linarith [(abs_le.mp h').1]

def point (a : Square) (w : Plane) : R3 :=
  WithLp.toLp 2 ![(2 + w.1) * a.val.1, (2 + w.1) * a.val.2, w.2]

theorem horizontal_point (a : Square) (w : Plane) :
    horizontal (point a w) = (2 + w.1) • a.val := rfl

theorem fiber_point (a : Square) (w : Plane) (hw : 0 ≤ 2 + w.1) :
    fiber (point a w) = w := by
  have ha := mem_sphere_zero_iff_norm.mp a.property
  apply Prod.ext
  · change ‖horizontal (point a w)‖ - 2 = w.1
    rw [horizontal_point, norm_smul, Real.norm_eq_abs, abs_of_nonneg hw, ha]
    ring
  · rfl

theorem continuous_point : Continuous (fun p : Square × Plane => point p.1 p.2) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  fin_cases i <;> dsimp <;> fun_prop

def longitude (x : tube) : Square :=
  ⟨‖horizontal x.val‖⁻¹ • horizontal x.val, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (horizontal_pos x)),
      inv_mul_cancel₀ (horizontal_pos x).ne'])⟩

theorem continuous_longitude : Continuous longitude := by
  apply Continuous.subtype_mk
  exact ((continuous_horizontal.comp continuous_subtype_val).norm.inv₀
    fun x => (horizontal_pos x).ne').smul (continuous_horizontal.comp continuous_subtype_val)

theorem point_longitude (x : tube) : point (longitude x) (fiber x.val) = x.val := by
  have h : 2 + (fiber x.val).1 = ‖horizontal x.val‖ := by simp [fiber]
  have hh : horizontal (point (longitude x) (fiber x.val)) = horizontal x.val := by
    rw [horizontal_point, h]
    exact smul_inv_smul₀ (horizontal_pos x).ne' _
  ext i
  fin_cases i
  · exact congrArg Prod.fst hh
  · exact congrArg Prod.snd hh
  · rfl

theorem disk_radius_pos (w : Disk) : 0 < 2 + w.val.1 := by
  have h := mem_closedBall_zero_iff.mp w.property
  have h' : |w.val.1| ≤ 1 := (le_max_left _ _).trans h
  linarith [(abs_le.mp h').1]

/-- The angular square and the closed square normal fiber. -/
def coordinates : tube ≃ₜ Square × Disk where
  toFun x := (longitude x, ⟨fiber x.val, mem_closedBall_zero_iff.mpr x.property⟩)
  invFun p := ⟨point p.1 p.2.val, by
    change ‖fiber (point p.1 p.2.val)‖ ≤ 1
    rw [fiber_point _ _ (disk_radius_pos p.2).le]
    exact mem_closedBall_zero_iff.mp p.2.property⟩
  left_inv x := Subtype.ext (point_longitude _)
  right_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      change ‖horizontal (point p.1 p.2.val)‖⁻¹ • horizontal (point p.1 p.2.val) = p.1.val
      rw [horizontal_point, norm_smul, Real.norm_eq_abs, abs_of_pos (disk_radius_pos p.2),
        mem_sphere_zero_iff_norm.mp p.1.property, mul_one, inv_smul_smul₀ (disk_radius_pos p.2).ne']
    · exact Subtype.ext (fiber_point _ _ (disk_radius_pos p.2).le)
  continuous_toFun := continuous_longitude.prodMk
    ((continuous_fiber.comp continuous_subtype_val).subtype_mk _)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_point.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

theorem coordinates_depth (x : tube) : ‖(coordinates x).2.val‖ = depth x.val := rfl

theorem frontier_tube : frontier tube = {x | depth x = 1} := by
  ext x
  rw [closed_tube.frontier_eq]
  change (depth x ≤ 1 ∧ x ∉ interior tube) ↔ depth x = 1
  constructor
  · rintro ⟨hle, h⟩
    exact hle.eq_of_not_lt fun hlt => h (interior_maximal
      (show {x | depth x < 1} ⊆ tube from fun _ hx => (show _ < (1 : ℝ) from hx).le)
      (isOpen_lt continuous_depth continuous_const) hlt)
  · intro hx
    refine ⟨hx.le, ?_⟩
    intro hi
    let X : tube := ⟨x, hx.le⟩
    let a := longitude X
    let w := fiber x
    have hw : ‖w‖ = 1 := hx
    have hfun : Continuous (fun t : ℝ => point a (t • w)) :=
      continuous_point.comp (continuous_const.prodMk (continuous_id.smul continuous_const))
    have h1 : point a ((1 : ℝ) • w) = x := by simpa [a, w] using point_longitude X
    have hpos : 0 < 2 + w.1 := disk_radius_pos (coordinates X).2
    have hn : ∀ᶠ t : ℝ in 𝓝 1, point a (t • w) ∈ tube :=
      (hfun.tendsto 1).eventually (h1 ▸ mem_interior_iff_mem_nhds.mp hi)
    have hc : Continuous (fun t : ℝ => 2 + t * w.1) := by fun_prop
    have hp : ∀ᶠ t : ℝ in 𝓝 1, 0 < 2 + t * w.1 :=
      (hc.tendsto 1).eventually_const_lt (by simpa only [one_mul] using hpos)
    have hgt : ∀ᶠ t : ℝ in 𝓝[>] 1, 1 < t := self_mem_nhdsWithin
    have he : ∀ᶠ t : ℝ in 𝓝[>] 1, 1 < t ∧ point a (t • w) ∈ tube ∧ 0 < 2 + t * w.1 :=
      hgt.and ((hn.and hp).filter_mono nhdsWithin_le_nhds)
    obtain ⟨t, ht, htube, htpos⟩ := he.exists
    have h : ‖fiber (point a (t • w))‖ ≤ 1 := htube
    rw [fiber_point a (t • w) htpos.le, norm_smul, Real.norm_eq_abs,
      abs_of_pos (zero_lt_one.trans ht), hw, mul_one] at h
    exact ht.not_ge h

end Submission.Obl.Piccirillo__fillModelSolidTorusBoundary
