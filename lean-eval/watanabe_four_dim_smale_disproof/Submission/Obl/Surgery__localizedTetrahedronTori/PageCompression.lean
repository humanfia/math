import Submission.Obl.Surgery__localizedTetrahedronTori.LocalMotion
import Submission.Lib.SmoothPerturbations
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Simultaneous radial compression about several holes of one drilled page.
Adding a positive multiple of the identity to a sum of monotone radial maps
gives one smooth open embedding of the entire filled page. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori
namespace PageCompression

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private def radial (x : V) : V := OpenPartialHomeomorph.univUnitBall x

private theorem radius_mono {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    r / Real.sqrt (1+r^2) ≤ s / Real.sqrt (1+s^2) := by
  have hs := hr.trans hrs
  have ha : 0 < Real.sqrt (1+r^2) := Real.sqrt_pos.mpr (by positivity)
  have hb : 0 < Real.sqrt (1+s^2) := Real.sqrt_pos.mpr (by positivity)
  rw [div_le_div_iff₀ ha hb, ← sq_le_sq₀ (mul_nonneg hr hb.le) (mul_nonneg hs ha.le)]
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  nlinarith [(sq_le_sq₀ hr hs).mpr hrs]

theorem radial_monotone (x y : V) : 0 ≤ ⟪radial x - radial y,x-y⟫ := by
  let c (r : ℝ) := (Real.sqrt (1+r^2))⁻¹
  have hp (r : ℝ) : 0 ≤ c r := by dsimp [c]; positivity
  have hr (r s : ℝ) (h : r ≤ s) (h₀ : 0 ≤ r) : c r*r ≤ c s*s := by
    simpa [c,div_eq_inv_mul] using radius_mono h₀ h
  have hm : 0 ≤ (c ‖x‖*‖x‖-c ‖y‖*‖y‖)*(‖x‖-‖y‖) := by
    rcases le_total ‖x‖ ‖y‖ with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hr _ _ h (norm_nonneg x))) (sub_nonpos.mpr h)
    · exact mul_nonneg (sub_nonneg.mpr (hr _ _ h (norm_nonneg y))) (sub_nonneg.mpr h)
  change 0 ≤ ⟪c ‖x‖ • x - c ‖y‖ • y,x-y⟫
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_self_eq_norm_sq,
    real_inner_comm y x]
  nlinarith [mul_nonneg (add_nonneg (hp ‖x‖) (hp ‖y‖)) (sub_nonneg.mpr (real_inner_le_norm y x))]

private theorem derivative_monotone {f : V → V} (hf : ContDiff ℝ ∞ f)
    (h : ∀ x y, 0 ≤ ⟪f x - f y,x-y⟫) (x v : V) : 0 ≤ ⟪fderiv ℝ f x v,v⟫ := by
  let p (t : ℝ) := x+t • v
  have H : Monotone (fun t ↦ ⟪f (p t),v⟫) := by
    intro s t hst
    rcases hst.eq_or_lt with rfl | hst
    · rfl
    have H := h (p t) (p s)
    rw [show p t-p s = (t-s) • v by dsimp [p]; rw [sub_smul]; abel,
      real_inner_smul_right,inner_sub_left] at H
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right H (sub_pos.mpr hst))
  have hd : HasDerivAt p v 0 := by simpa [p] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
  have dp := (hf.differentiable (by simp) (p 0)).hasFDerivAt.comp_hasDerivAt (0:ℝ) hd
  have dh := dp.inner ℝ (hasDerivAt_const (0:ℝ) v)
  have he := H.deriv_nonneg (x := 0)
  change 0 ≤ deriv (fun t : ℝ ↦ ⟪(f ∘ p) t, (fun _ : ℝ ↦ v) t⟫) 0 at he
  rw [dh.deriv] at he
  simpa [p] using he

/-- A smooth monotone perturbation of a positive scalar linear map has a
smooth inverse on its open image. -/
def monotonePlacement [FiniteDimensional ℝ V] [CompleteSpace V] (ε : ℝ) (hε : 0 < ε)
    (f : V → V) (hf : ContDiff ℝ ∞ f) (hm : ∀ x y, 0 ≤ ⟪f x - f y,x-y⟫) : SmoothPlacement V V := by
  let F (x : V) := ε • x+f x
  have hF : ContDiff ℝ ∞ F := (contDiff_id.const_smul ε).add hf
  have hinj : Function.Injective F := by
    intro x y he
    have h : F x-F y = ε • (x-y)+(f x-f y) := by dsimp [F]; rw [smul_sub]; abel
    rw [he,sub_self] at h
    have H := congrArg (fun w : V ↦ ⟪w,x-y⟫) h
    simp only [inner_zero_left,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq] at H
    by_contra hn
    nlinarith [mul_pos hε (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn))),hm x y]
  have hd (x : V) : Function.Injective (fderiv ℝ F x) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    have d : fderiv ℝ F x = ε • ContinuousLinearMap.id ℝ V + fderiv ℝ f x :=
      (((hasFDerivAt_id x).const_smul ε).add (hf.differentiable (by simp) x).hasFDerivAt).fderiv
    change fderiv ℝ F x v = 0 at hv
    rw [d] at hv
    have hh := congrArg (fun w : V ↦ ⟪w,v⟫) hv
    simp only [add_apply,smul_apply,ContinuousLinearMap.id_apply,
      inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,inner_zero_left] at hh
    by_contra hn
    linarith [mul_pos hε (sq_pos_of_pos (norm_pos_iff.mpr hn)),derivative_monotone hf hm x v]
  let D (x : V) := (LinearEquiv.ofInjectiveEndo (fderiv ℝ F x).toLinearMap (hd x)).toContinuousLinearEquiv
  have hs : IsOpenMap F := isOpenMap_of_hasStrictFDerivAt_equiv (f' := D)
    (fun _ ↦ hF.hasStrictFDerivAt (by simp))
  let e := (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hF.continuous hinj hs).toOpenPartialHomeomorph F
  refine ⟨e,rfl,hF,?_⟩
  apply Submission.Lib.SmoothPerturbations.contDiffOn_rightInverse (f := F)
    uniqueDiffOn_univ e.open_target.uniqueDiffOn hF.contDiffOn e.continuousOn_symm (fun _ _ ↦ trivial)
      (fun _ hy ↦ e.right_inv hy)
  intro x _
  rw [fderivWithin_univ]
  exact ⟨D x,rfl⟩

theorem monotonePlacement_apply [FiniteDimensional ℝ V] [CompleteSpace V] (ε : ℝ) (hε : 0 < ε)
    (f : V → V) (hf : ContDiff ℝ ∞ f) (hm : ∀ x y, 0 ≤ ⟪f x - f y,x-y⟫) (x : V) :
    (monotonePlacement ε hε f hf hm).chart x = ε • x+f x := rfl

variable [CompleteSpace V] [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι]

/-- Project onto each hole's normal coordinates, smooth radially there and
pull back by the adjoint. The centers and radii of the holes can differ. -/
def spread (p : ι → V →L[ℝ] V) (c : ι → V) (w : ι → ℝ) (k : ℝ) (x : V) : V :=
  ∑ i, w i • (p i).adjoint (radial (k • (p i x - c i)))

omit [FiniteDimensional ℝ V] in
private theorem smooth_spread (p : ι → V →L[ℝ] V) (c : ι → V) (w : ι → ℝ) (k : ℝ) :
    ContDiff ℝ ∞ (spread p c w k) := by
  apply ContDiff.sum
  intro i _
  exact ((p i).adjoint.contDiff.comp
    (OpenPartialHomeomorph.contDiff_univUnitBall.comp (((p i).contDiff.sub contDiff_const).const_smul k))).const_smul _

omit [FiniteDimensional ℝ V] in
private theorem monotone_spread (p : ι → V →L[ℝ] V) (c : ι → V) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    {k : ℝ} (hk : 0 < k) (x y : V) : 0 ≤ ⟪spread p c w k x - spread p c w k y,x-y⟫ := by
  simp only [spread,← Finset.sum_sub_distrib,sum_inner,← smul_sub,real_inner_smul_left,
    ← map_sub,ContinuousLinearMap.adjoint_inner_left]
  apply Finset.sum_nonneg
  intro i _
  apply mul_nonneg (hw i)
  have he := radial_monotone (k • (p i x-c i)) (k • (p i y-c i))
  rw [← smul_sub,sub_sub_sub_cancel_right, ← map_sub,real_inner_smul_right] at he
  exact nonneg_of_mul_nonneg_right he hk

def embedding (p : ι → V →L[ℝ] V) (c : ι → V) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    {ε k : ℝ} (hε : 0 < ε) (hk : 0 < k) : SmoothPlacement V V :=
  monotonePlacement ε hε (spread p c w k) (smooth_spread p c w k) (monotone_spread p c w hw hk)

theorem embedding_apply (p : ι → V →L[ℝ] V) (c : ι → V) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    {ε k : ℝ} (hε : 0 < ε) (hk : 0 < k) (x : V) :
    (embedding p c w hw hε hk).chart x = ε • x + spread p c w k x := rfl


/-- A longitudinal drift positions the individual spheres and the intervals
between them. Its monotonicity preserves invertibility in every direction. -/
def withDrift (p : ι → V →L[ℝ] V) (c : ι → V) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (v : V) (d : ℝ → ℝ) (hd : ContDiff ℝ ∞ d) (hm : Monotone d)
    {ε k : ℝ} (hε : 0 < ε) (hk : 0 < k) : SmoothPlacement V V := by
  let f (x : V) := d ⟪v,x⟫ • v + spread p c w k x
  have H : ContDiff ℝ ∞ f := ((hd.comp (innerSL ℝ v).contDiff).smul contDiff_const).add (smooth_spread ..)
  apply monotonePlacement ε hε f H
  intro x y
  have h : 0 ≤ (d ⟪v,x⟫-d ⟪v,y⟫)*(⟪v,x⟫-⟪v,y⟫) := by
    rcases le_total ⟪v,x⟫ ⟪v,y⟫ with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hm h)) (sub_nonpos.mpr h)
    · exact mul_nonneg (sub_nonneg.mpr (hm h)) (sub_nonneg.mpr h)
  have e : f x - f y = (d ⟪v,x⟫-d ⟪v,y⟫) • v + (spread p c w k x - spread p c w k y) := by
    rw [sub_smul]; dsimp [f]; abel
  rw [e,inner_add_left,real_inner_smul_left,inner_sub_right]
  exact add_nonneg h (monotone_spread p c w hw hk x y)

theorem withDrift_apply (p : ι → V →L[ℝ] V) (c : ι → V) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (v : V) (d : ℝ → ℝ) (hd : ContDiff ℝ ∞ d) (hm : Monotone d)
    {ε k : ℝ} (hε : 0 < ε) (hk : 0 < k) (x : V) :
    (withDrift p c w hw v d hd hm hε hk).chart x =
      ε • x + (d ⟪v,x⟫ • v + spread p c w k x) := rfl

end
end PageCompression
end Submission.Obl.Surgery__localizedTetrahedronTori
