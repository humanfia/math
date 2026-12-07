import Submission.Lib.MarkedHandles

/-! Smooth polar coordinates, the metric radius, and a product chart for the round solid torus. -/

namespace Submission.Lib.RoundTubeGeometry

open LeanEval.KnotTheory Set Metric Function Filter
open Submission.Lib.MarkedHandles (redCircle floorPoint)
open scoped Topology ContDiff

noncomputable section

/-- Horizontal complex coordinate in three-space. -/
def base : R3 →L[ℝ] ℂ := Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
  ((EuclideanSpace.proj 0).prod (EuclideanSpace.proj 1))

/-- Assemble a horizontal complex coordinate and height. -/
def point : (ℂ × ℝ) →L[ℝ] R3 :=
  let pack : ((ℝ × ℝ) × ℝ) →L[ℝ] R3 := LinearMap.toContinuousLinearMap
    { toFun := fun p => !₂[p.1.1,p.1.2,p.2]
      map_add' := by intro a b; ext i; fin_cases i <;> rfl
      map_smul' := by intro a b; ext i; fin_cases i <;> rfl }
  pack.comp (Complex.equivRealProdCLM.toContinuousLinearMap.prodMap (ContinuousLinearMap.id ℝ ℝ))

theorem base_point (q : ℂ × ℝ) : base (point q) = q.1 := rfl
theorem height_point (q : ℂ × ℝ) : point q 2 = q.2 := rfl
theorem point_base (x : R3) : point (base x, x 2) = x := by ext i; fin_cases i <;> rfl

/-- Signed radial displacement and height of the normal disk. -/
def normal (x : R3) : ℂ := ⟨‖base x‖-1,x 2⟩

theorem normal_smooth {x : R3} (hx : base x ≠ 0) : ContDiffAt ℝ ∞ normal x :=
  Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp x
    (((base.contDiff.contDiffAt.norm ℝ hx).sub contDiffAt_const).prodMk
      (by fun_prop : ContDiffAt ℝ ∞ (fun q : R3 => q 2) x))

theorem normal_cont : Continuous normal :=
  Complex.equivRealProdCLM.symm.continuous.comp
    ((base.continuous.norm.sub continuous_const).prodMk (by fun_prop : Continuous (fun q : R3 => q 2)))

def place (u v : ℂ) : R3 := point ((1+v.re) • u, v.im)

theorem place_smooth : ContDiff ℝ ∞ (fun q : ℂ × ℂ => place q.1 q.2) :=
  point.contDiff.comp (((contDiff_const.add (Complex.reCLM.contDiff.comp contDiff_snd)).smul
    contDiff_fst).prodMk (Complex.imCLM.contDiff.comp contDiff_snd))

theorem red_iff (x : R3) : x ∈ redCircle ↔ ‖base x‖ = 1 ∧ x 2 = 0 := by
  constructor
  · rintro ⟨u,hu,rfl⟩
    refine ⟨?_,rfl⟩
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [one_pow,Complex.sq_norm,Complex.normSq_apply]
    change u.1*u.1 + u.2*u.2 = 1
    change u.1^2 + u.2^2 = 1 at hu
    simpa only [pow_two] using hu
  · rintro ⟨hn,hz⟩
    refine ⟨(x 0,x 1),?_,?_⟩
    · change (x 0)^2+(x 1)^2=1
      have h := Complex.sq_norm (base x)
      rw [hn,one_pow,Complex.normSq_apply] at h
      change 1 = x 0 * x 0 + x 1 * x 1 at h
      simpa only [pow_two] using (h.symm : x 0*x 0 + x 1*x 1 = 1)
    · ext i
      fin_cases i
      · rfl
      · rfl
      · exact hz.symm

theorem dist_sq (x y : R3) : dist x y ^ 2 = ‖base x - base y‖^2 + (x 2 - y 2)^2 := by
  rw [dist_eq_norm,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,Complex.sq_norm,Complex.normSq_apply]
  change (x 0 - y 0)^2 + (x 1-y 1)^2 + (x 2-y 2)^2 =
    (x 0-y 0)*(x 0-y 0)+(x 1-y 1)*(x 1-y 1)+(x 2-y 2)^2
  ring

theorem normal_sq (x : R3) : ‖normal x‖^2 = (‖base x‖-1)^2+(x 2)^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]; simp only [sq]; rfl

/-- Normalize a complex direction. A point on the vertical axis has every
point of the circle equally close, and we use direction one there. -/
def phase (z : ℂ) : Circle := Circle.exp z.arg

theorem norm_smul_phase (z : ℂ) : ‖z‖ • (phase z : ℂ) = z :=
  Complex.norm_mul_exp_arg_mul_I z

theorem phase_eq {z : ℂ} (hz : z ≠ 0) : (phase z : ℂ) = ‖z‖⁻¹ • z := by
  calc
    _ = ‖z‖⁻¹ • (‖z‖ • (phase z : ℂ)) := (inv_smul_smul₀ (norm_ne_zero_iff.mpr hz) _).symm
    _ = _ := congrArg (fun w : ℂ => ‖z‖⁻¹ • w) (norm_smul_phase z)

theorem phase_smooth {z : ℂ} (h : z ≠ 0) :
    ContDiffAt ℝ ∞ (fun w => (phase w : ℂ)) z := by
  apply (((contDiffAt_id.norm ℝ h).inv (norm_ne_zero_iff.mpr h)).smul contDiffAt_id).congr_of_eventuallyEq
  filter_upwards [isOpen_ne.mem_nhds h] with w hw using phase_eq hw

theorem normal_place (u : Circle) {v : ℂ} (hv : 0 ≤ 1+v.re) :
    normal (place u v) = v := by
  apply Complex.ext
  · change ‖(1+v.re) • (u : ℂ)‖ - 1 = v.re
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hv,Circle.norm_coe,mul_one]; ring
  · rfl

theorem phase_place (u : Circle) {v : ℂ} (hv : 0 < 1+v.re) : phase (base (place u v)) = u := by
  apply Subtype.ext
  change (phase ((1+v.re) • (u : ℂ)) : ℂ) = _
  have hu : (u : ℂ) ≠ 0 := u.coe_ne_zero
  rw [phase_eq (smul_ne_zero hv.ne' hu)]
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hv,Circle.norm_coe,mul_one,inv_smul_smul₀ hv.ne']

theorem place_phase_normal (x : R3) : place (phase (base x)) (normal x) = x := by
  change point ((1+(‖base x‖-1)) • (phase (base x) : ℂ), x 2) = x
  rw [add_sub_cancel, norm_smul_phase, point_base]

/-- The usual Euclidean distance to the flat red circle is precisely the
norm in the meridian disk, including on the vertical axis. -/
theorem infDist_red (x : R3) : infDist x redCircle = ‖normal x‖ := by
  let u := phase (base x)
  let y := point ((u : ℂ), 0)
  have hy : y ∈ redCircle := (red_iff y).mpr ⟨Circle.norm_coe u,rfl⟩
  have hnear : ‖base x - base y‖ = |‖base x‖-1| := by
    have hs : base x - (u : ℂ) = (‖base x‖-1) • (u : ℂ) := by
      rw [sub_smul,one_smul,norm_smul_phase]
    change ‖base x - (u : ℂ)‖ = _
    rw [hs,norm_smul,Real.norm_eq_abs,Circle.norm_coe,mul_one]
  apply le_antisymm
  · apply (infDist_le_dist_of_mem hy).trans
    apply (sq_le_sq₀ dist_nonneg (norm_nonneg _)).mp
    rw [dist_sq,normal_sq,hnear,sq_abs,show y 2 = 0 from rfl,sub_zero]
  · apply (le_infDist ⟨y,hy⟩).mpr
    intro z hz
    obtain ⟨hn,he⟩ := (red_iff z).mp hz
    have h := abs_norm_sub_norm_le (base x) (base z)
    rw [hn] at h
    apply (sq_le_sq₀ (norm_nonneg _) dist_nonneg).mp
    rw [dist_sq,normal_sq,he,sub_zero]
    exact add_le_add_left (by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr h) _

theorem mem_tube {x : R3} {r : ℝ} (hr : 0 ≤ r) :
    x ∈ cthickening r redCircle ↔ ‖normal x‖ ≤ r := by
  have hn : redCircle.Nonempty := ⟨point (1,0), (red_iff _).mpr ⟨norm_one,rfl⟩⟩
  rw [← infDist_red,mem_cthickening_iff,infDist,← ENNReal.ofReal_le_ofReal_iff hr,ENNReal.ofReal_toReal (infEDist_ne_top hn)]

abbrev Tube (r : ℝ) := cthickening r redCircle
abbrev Disk := closedBall (0 : ℂ) 1

theorem positive_base {x : R3} {r : ℝ} (hx : ‖normal x‖ ≤ r) (hr : r < 1) : base x ≠ 0 := by
  intro h
  have hle := Complex.abs_re_le_norm (normal x)
  change |‖base x‖-1| ≤ _ at hle
  simp [h] at hle
  linarith

private theorem positive_radius {v : ℂ} {r : ℝ} (h : ‖v‖ ≤ r) (hr : r < 1) : 0 < 1+v.re := by
  have := neg_abs_le v.re
  have := Complex.abs_re_le_norm v
  linarith

theorem place_mem {r : ℝ} (hr : 0 < r) (hr' : r < 1) (u : Circle) {v : ℂ} (hv : ‖v‖ ≤ r) :
    place u v ∈ Tube r := by
  rw [mem_tube hr.le,normal_place u (positive_radius hv hr').le]
  exact hv

private theorem scale_le {r : ℝ} (hr : 0 < r) (w : Disk) : ‖r • (w : ℂ)‖ ≤ r := by
  rw [norm_smul,Real.norm_of_nonneg hr.le]
  exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp w.property) hr.le).trans_eq (mul_one _)

private theorem unscale_mem {r : ℝ} (hr : 0 < r) (x : Tube r) : r⁻¹ • normal x.val ∈ Disk := by
  rw [mem_closedBall_zero_iff,norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),inv_mul_le_iff₀ hr,mul_one]
  exact (mem_tube hr.le).mp x.property

/-- Round product coordinates on the closed metric tube. The second factor
uses the unit disk, independently of the radius of the tube. -/
def productChart {r : ℝ} (hr : 0 < r) (hr' : r < 1) : Circle × Disk ≃ₜ Tube r where
  toFun q := ⟨place q.1 (r • (q.2 : ℂ)), place_mem hr hr' q.1 (scale_le hr q.2)⟩
  invFun x := (phase (base x.val), ⟨r⁻¹ • normal x.val,unscale_mem hr x⟩)
  left_inv := by
    intro ⟨u,w⟩
    have hv := positive_radius (scale_le hr w) hr'
    refine Prod.ext (phase_place u hv) (Subtype.ext ?_)
    change r⁻¹ • normal (place u (r • (w : ℂ))) = w.val
    rw [normal_place u hv.le,inv_smul_smul₀ hr.ne']
  right_inv := by
    intro x
    apply Subtype.ext
    change place (phase (base x.val)) (r • (r⁻¹ • normal x.val)) = _
    rw [smul_inv_smul₀ hr.ne',place_phase_normal]
  continuous_toFun := by
    suffices Continuous (fun p : Circle × Disk => place p.1 (r • (p.2 : ℂ))) from this.subtype_mk _
    have cu : Continuous (fun p : Circle × Disk => (p.1 : ℂ)) := continuous_subtype_val.comp continuous_fst
    have cw : Continuous (fun p : Circle × Disk => (p.2 : ℂ)) := continuous_subtype_val.comp continuous_snd
    have pair : Continuous (fun p : Circle × Disk => ((p.1 : ℂ),r • (p.2 : ℂ))) :=
      cu.prodMk (cw.const_smul r)
    exact place_smooth.continuous.comp (f := fun p : Circle × Disk => ((p.1 : ℂ),r • (p.2 : ℂ))) pair
  continuous_invFun := by
    have cu : Continuous (fun x : Tube r => (phase (base x.val) : ℂ)) := by
      apply continuous_iff_continuousAt.mpr
      intro x
      exact ((phase_smooth (positive_base ((mem_tube hr.le).mp x.property) hr')).continuousAt.comp
        (f := fun x : Tube r => base x.val) (base.continuous.comp continuous_subtype_val).continuousAt)
    have cu' : Continuous (fun x : Tube r => phase (base x.val)) :=
      cu.subtype_mk (fun x => (phase (base x.val)).property)
    have cw : Continuous (fun x : Tube r => r⁻¹ • normal x.val) :=
      (normal_cont.comp (f := fun x : Tube r => x.val) continuous_subtype_val).const_smul r⁻¹
    exact cu'.prodMk (cw.subtype_mk _)

theorem frontier_eq_radius {x : R3} {r : ℝ} (hr : 0 < r) (hx : x ∈ frontier (Tube r)) :
    ‖normal x‖ = r := by
  have hcl : IsClosed (Tube r) := isClosed_cthickening
  have h₁ : x ∈ Tube r := hcl.closure_eq ▸ hx.1
  apply le_antisymm ((mem_tube hr.le).mp h₁)
  by_contra! hlt
  have hopen : IsOpen {y : R3 | ‖normal y‖ < r} := isOpen_lt normal_cont.norm continuous_const
  exact hx.2 (mem_interior_iff_mem_nhds.mpr (mem_of_superset (hopen.mem_nhds hlt)
    (fun z hz => (mem_tube hr.le).mpr hz.le)))

/-- The zero normal coordinate characterizes the core exactly. -/
theorem normal_zero {x : R3} : normal x = 0 ↔ x ∈ redCircle := by
  rw [red_iff]
  constructor
  · intro h
    have e := congrArg Complex.re h
    exact ⟨sub_eq_zero.mp e,congrArg Complex.im h⟩
  · rintro ⟨h,h'⟩
    exact Complex.ext (sub_eq_zero.mpr h) h'

end
end Submission.Lib.RoundTubeGeometry
