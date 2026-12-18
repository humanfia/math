import Submission.Obl.Clifford__closedOfPhysicalEstimates.Descent

/-! # A quantitative neighborhood of an arbitrary signed graph -/

open Set Filter
open scoped ContDiff Topology
open Submission.Lib.CliffordGraph
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__closedOfPhysicalEstimates.Stability

open Peak (triangle triangle_compact)
variable {a g : Scalar} {η δ : ℝ}

theorem origin {a : Scalar} (ha : SmoothOdd a) : a (0,0) = 0 := by
  have h : a (0,0) = -a (0,0) := by simpa [turn] using ha.2 (0,0)
  linarith

theorem pole_margin (ha : Shape a) :
    ∃ m : ℝ, 0 < m ∧ ∀ t : ℝ, t^2 ≤ 1 → m * |t| ≤ |a (0,t)| := by
  let f := fun t : ℝ => a (0,t)
  have hf : ContDiff ℝ ∞ f := ha.smooth.comp₂ contDiff_const contDiff_id
  have h0 : f 0 = 0 := origin ⟨ha.smooth,ha.odd⟩
  have hder : HasDerivAt f (fderiv ℝ a (0,0) (0,1)) 0 :=
    (ha.smooth.differentiable (by simp) (0,0)).hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_const _ (0:ℝ)).prodMk (hasDerivAt_id' _))
  have hc : Continuous (dslope f 0) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    rcases eq_or_ne t 0 with rfl | h
    · exact continuousAt_dslope_same.mpr hder.differentiableAt
    · exact (continuousAt_dslope_of_ne h).mpr hf.continuous.continuousAt
  have he (t : ℝ) : |dslope f 0 t| * |t| = |a (0,t)| := by
    rw [mul_comm,← abs_mul]
    have h := sub_smul_dslope f 0 t
    simpa only [smul_eq_mul,h0,sub_zero] using congrArg (fun x : ℝ => |x|) h
  obtain ⟨u,hu,hm⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_isMinOn
    (nonempty_Icc.mpr (by norm_num)) hc.abs.continuousOn
  refine ⟨|dslope f 0 u|,?_,?_⟩
  · apply abs_pos.mpr
    rcases eq_or_ne u 0 with rfl | h
    · rw [dslope_same,hder.deriv]
      exact ha.center
    intro hh
    have hu₂ : u^2 ≤ 1 := by nlinarith [hu.1,hu.2]
    have he' := he u
    rw [hh,abs_zero,zero_mul,eq_comm,abs_eq_zero] at he'
    exact ha.pole u hu₂ h he'
  · intro t ht
    rw [← he]
    exact mul_le_mul_of_nonneg_right (hm (show t ∈ Icc (-1:ℝ) 1 from
      ⟨by nlinarith,by nlinarith⟩)) (abs_nonneg _)

def angle (a : Scalar) (σ : ℝ) (z : Base) :=
  2*z.2*σ + fderiv ℝ a z (-2*z.2,1)

theorem side_factor (a : Scalar) (σ : ℝ) (z : Base) (he : a z = σ * z.1) :
    2*z.2*a z + fderiv ℝ a z (-2*z.2*z.1,z.1) = angle a σ z * z.1 := by
  have hv : (-2*z.2*z.1,z.1) = z.1 • ((-2*z.2,1) : Base) := by
    ext <;> simp [mul_comm]
  rw [hv,map_smul,smul_eq_mul,he,angle]
  ring

theorem side_margin (ha : Shape a) (σ : ℝ) (hσ : |σ| = 1) :
    ∃ m : ℝ, 0 < m ∧ ∀ z ∈ triangle, m ≤ |a z - σ * z.1| + |angle a σ z| := by
  let κ := fun z : Base => |a z - σ * z.1| + |angle a σ z|
  have hκ : Continuous κ := by
    have hc := ha.smooth.continuous
    have hd := ha.smooth.continuous_fderiv (by simp)
    dsimp only [κ, angle]
    exact (hc.sub (continuous_const.mul continuous_fst)).abs.add
      (((continuous_const.mul continuous_snd).mul continuous_const).add
        (hd.clm_apply ((continuous_const.mul continuous_snd).prodMk continuous_const))).abs
  obtain ⟨z,hz,hm⟩ := triangle_compact.exists_isMinOn
    (show triangle.Nonempty from ⟨(0,0),le_rfl,by norm_num⟩) hκ.continuousOn
  refine ⟨κ z,?_,fun _ h => hm h⟩
  by_cases he : a z = σ * z.1
  · apply add_pos_of_nonneg_of_pos (abs_nonneg _)
    apply abs_pos.mpr
    have he' : |a z| = z.1 := by rw [he,abs_mul,hσ,one_mul,abs_of_nonneg hz.1]
    rcases hz.1.eq_or_lt with h | h
    · have ht : z.2 = 0 := by
        by_contra hn
        have hne := ha.pole z.2 (by linarith [hz.2]) hn
        exact hne (by rw [h]; exact (abs_eq_zero.mp (he'.trans h.symm)).trans h)
      have h0 : z = (0,0) := Prod.ext h.symm ht
      simpa [angle,h0] using ha.center
    · have hs := ha.side z ⟨he'.le,hz.2⟩ h he'
      rw [side_factor a σ z he] at hs
      exact left_ne_zero_of_mul hs
  · exact add_pos_of_pos_of_nonneg (abs_pos.mpr (sub_ne_zero.mpr he)) (abs_nonneg _)

theorem triangle_bounds {z : Base} (hz : z ∈ triangle) : ‖z‖ ≤ 2 ∧ ‖((-2*z.2,1) : Base)‖ ≤ 2 := by
  have ht : |z.2| ≤ 1 := abs_le.mpr ⟨by nlinarith [hz.1,hz.2],by nlinarith [hz.1,hz.2]⟩
  simp only [Prod.norm_def,Real.norm_eq_abs,abs_mul,abs_neg,abs_one,abs_of_nonneg hz.1,
    max_le_iff]
  norm_num
  refine ⟨⟨?_,?_⟩,ht⟩
  all_goals nlinarith [hz.2,sq_nonneg z.2]

theorem near_value (h : Near a η g) {z : Base} (hz : ‖z‖ ≤ 2) :
    |g z - a z| ≤ η := by
  simpa only [norm_iteratedFDeriv_zero,Pi.sub_apply,Real.norm_eq_abs] using
    h.2 0 (by norm_num) z hz

theorem near_deriv (h : Near a η g) {z : Base} (hz : ‖z‖ ≤ 2) :
    ‖fderiv ℝ (g - a) z‖ ≤ η := by
  simpa only [norm_iteratedFDeriv_one] using h.2 1 (by norm_num) z hz

structure Close (a : Scalar) (η : ℝ) (g : Scalar) : Prop where
  odd : SmoothOdd g
  value : ∀ {z : Base}, ‖z‖ ≤ 2 → |g z - a z| ≤ η
  slope : ∀ {z : Base}, ‖z‖ ≤ 2 → ‖fderiv ℝ (g-a) z‖ ≤ η

theorem pole_near (ha : Shape a) (h : Close a η g) {y : ℝ} (hy : y^2 ≤ 1) :
    |g (0,y) - a (0,y)| ≤ η * |y| := by
  let U := Metric.closedBall (0 : Base) 2
  have hU : Convex ℝ U := convex_closedBall _ _
  have h₁ : ((0,y) : Base) ∈ U := by
    rw [show U = Metric.closedBall (0 : Base) 2 from rfl, Metric.mem_closedBall, dist_zero_right]
    exact (triangle_bounds (z := (0,y)) ⟨le_rfl,by simpa using hy⟩).1
  have hd := (h.odd.1.sub ha.smooth).differentiable (by simp)
  have he := hU.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hd z)
    (C := η) (fun z hz => h.slope (by simpa [U,Metric.mem_closedBall] using hz))
    (Metric.mem_closedBall_self (by norm_num)) h₁
  have h₀ : g 0 - a 0 = 0 :=
    sub_eq_zero.mpr ((origin h.odd).trans (origin ⟨ha.smooth,ha.odd⟩).symm)
  rw [h₀,sub_zero,sub_zero,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _),
    Real.norm_eq_abs,Real.norm_eq_abs] at he
  exact he

theorem angle_near (ha : Shape a) (h : Close a η g) {z : Base} (hz : z ∈ triangle)
    (σ : ℝ) : |angle g σ z - angle a σ z| ≤ 2*η := by
  obtain ⟨h₁,h₂⟩ := triangle_bounds hz
  have hF := h.slope h₁
  have hB := (fderiv ℝ (g-a) z).le_of_opNorm_le hF ((-2*z.2,1) : Base)
  rw [fderiv_sub (h.odd.1.differentiable (by simp) z)
    (ha.smooth.differentiable (by simp) z),sub_apply, Real.norm_eq_abs] at hB
  rw [angle,angle,add_sub_add_left_eq_sub,mul_comm 2 η]
  exact hB.trans (mul_le_mul_of_nonneg_left h₂ ((norm_nonneg _).trans hF))

/-- Both signs are retained even when the first squared radius goes to zero. -/
theorem stable_first (ha : Shape a) :
    ∃ r : ℝ, 0 < r ∧ ∀ η ≤ r, ∀ g, Close a η g → Margins g r := by
  obtain ⟨m,hm,hp⟩ := pole_margin ha
  obtain ⟨u,hu,h₁⟩ := side_margin ha 1 abs_one
  obtain ⟨v,hv,h₂⟩ := side_margin ha (-1) (by norm_num)
  let r := min m (min u v) / 4
  have hr : 0 < r := by unfold r; positivity
  have hm' : 4*r ≤ m := by unfold r; linarith [min_le_left m (min u v)]
  have hu' : 4*r ≤ u := by
    unfold r
    linarith [min_le_right m (min u v),min_le_left u v]
  have hv' : 4*r ≤ v := by
    unfold r
    linarith [min_le_right m (min u v),min_le_right u v]
  refine ⟨r,hr,?_⟩
  intro η hη g h
  have hs (z : Base) (hz : z ∈ triangle) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
      (he : g z = σ * z.1) : r ≤ |angle g σ z| := by
    have hm'' : 4*r ≤ |a z - σ * z.1| + |angle a σ z| := by
      rcases hσ with rfl | rfl
      · exact hu'.trans (h₁ z hz)
      · exact hv'.trans (h₂ z hz)
    rw [← he,abs_sub_comm] at hm''
    have hb := h.value (triangle_bounds hz).1
    have hd := angle_near ha h hz σ
    rw [abs_sub_comm] at hd
    linarith [abs_sub_abs_le_abs_sub (angle a σ z) (angle g σ z)]
  constructor
  · simpa [angle] using hs (0,0) ⟨le_rfl,by norm_num⟩ 1 (Or.inl rfl)
      (by simp [origin h.odd])
  · intro y hy
    have he := pole_near ha h hy
    rw [abs_sub_comm] at he
    linarith [abs_sub_abs_le_abs_sub (a (0,y)) (g (0,y)),hp y hy,
      mul_le_mul_of_nonneg_right (show r + η ≤ m by linarith) (abs_nonneg y)]
  · intro z hz he
    have ht : z ∈ triangle := ⟨(abs_nonneg _).trans hz.1,hz.2⟩
    obtain ⟨σ,hσ,hg⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ g z = σ * z.1 := by
      rcases le_total 0 (g z) with hp | hn
      · exact ⟨1,Or.inl rfl,by rw [one_mul,← he,abs_of_nonneg hp]⟩
      · exact ⟨-1,Or.inr rfl,by rw [← he,abs_of_nonpos hn]; ring⟩
    rw [side_factor g σ z hg,abs_mul,abs_of_nonneg ht.1]
    exact mul_le_mul_of_nonneg_right (hs z ht σ hσ hg) ht.1

theorem stable (ha : Shape a) :
    ∃ r : ℝ, 0 < r ∧ ∀ η ≤ r, ∀ g, Near a η g → Margins g r := by
  obtain ⟨r,hr,h⟩ := stable_first ha
  exact ⟨r,hr,fun η hη g hg =>
    h η hη g ⟨hg.1,fun hz => near_value hg hz,fun hz => near_deriv hg hz⟩⟩

end Submission.Obl.Clifford__closedOfPhysicalEstimates.Stability
