import Submission.Obl.Surgery__stationaryMeridianMoment.Box
import Submission.Obl.Surgery__stationaryMeridianMoment.Cap

namespace Submission.Obl.Surgery__stationaryMeridianMoment.Coordinates

open Submission.Lib.SurgeryVertex Filter Set MeasureTheory
open Metric (closedBall isClosed_closedBall)
open scoped ContDiff Topology

noncomputable section

abbrev projection {n : ℕ} (i : Fin n) :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i

def complexL {n : ℕ} (i j : Fin n) : Local n →L[ℝ] ℂ :=
  (Complex.ofRealCLM.comp (projection i)) + Complex.I • (Complex.ofRealCLM.comp (projection j))

theorem complexL_apply {n : ℕ} (i j : Fin n) (x : Local n) :
    complexL i j x = ⟨x i,x j⟩ := by
  apply Complex.ext <;> simp [complexL, Complex.mul_re, Complex.mul_im, projection]

def spaceL : Local 4 →L[ℝ] V :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℝ).symm.toContinuousLinearMap.comp
    ((complexL 0 1).prod (projection 2))

def pageL : Local 4 →L[ℝ] Page := (projection 3).prod spaceL

theorem pageL_apply (x : Local 4) : pageL x = pagePoint x := by
  apply Prod.ext
  · rfl
  · change WithLp.toLp 2 (complexL 0 1 x,x 2) = _
    rw [complexL_apply]
    rfl

theorem smooth_page : ContDiff ℝ ∞ pagePoint := (funext pageL_apply) ▸ pageL.contDiff

def vec2 : ℂ →L[ℝ] Plane :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![Complex.reCLM,Complex.imCLM])

def vec3 : V →L[ℝ] Space :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![Complex.reCLM.comp (WithLp.fstL 2 ℝ ℂ ℝ),
      Complex.imCLM.comp (WithLp.fstL 2 ℝ ℂ ℝ), WithLp.sndL 2 ℝ ℂ ℝ])

theorem vec3_norm (v : V) : ‖vec3 v‖ = ‖v‖ := by
  have h₁ := EuclideanSpace.real_norm_sq_eq (vec3 v)
  have h₂ := WithLp.prod_norm_sq_eq_of_L2 v
  rw [Fin.sum_univ_three] at h₁
  change ‖vec3 v‖^2 = v.fst.re^2 + v.fst.im^2 + v.snd^2 at h₁
  rw [Complex.sq_norm,Complex.normSq_apply,Real.norm_eq_abs,sq_abs] at h₂
  nlinarith [norm_nonneg (vec3 v), norm_nonneg v]

theorem vec2_ne {z : ℂ} (h : z ≠ 0) : vec2 z ≠ 0 := by
  intro e
  exact h (Complex.ext (congrArg (fun p : Plane ↦ p 0) e) (congrArg (fun p : Plane ↦ p 1) e))

theorem vec3_ne {v : V} (h : v ≠ 0) : vec3 v ≠ 0 :=
  norm_ne_zero_iff.mp ((vec3_norm v).trans_ne (norm_ne_zero_iff.mpr h))

theorem smooth_normalize {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : E} (h : v ≠ 0) : ContDiffAt ℝ ∞ NormedSpace.normalize v :=
  ((contDiffAt_norm ℝ h).inv (norm_ne_zero_iff.mpr h)).smul contDiffAt_id

theorem circle_eq : circle = NormedSpace.normalize ∘ vec2 := by
  funext z
  apply congrArg NormedSpace.normalize
  ext i
  fin_cases i <;> rfl

theorem sphere_eq : sphere = NormedSpace.normalize ∘ vec3 := by
  funext v
  apply congrArg NormedSpace.normalize
  ext i
  fin_cases i <;> rfl

theorem smooth_circle {z : ℂ} (h : z ≠ 0) : ContDiffAt ℝ ∞ circle z := circle_eq ▸
  (smooth_normalize (vec2_ne h)).comp z vec2.contDiff.contDiffAt

theorem smooth_sphere {v : V} (h : v ≠ 0) : ContDiffAt ℝ ∞ sphere v := sphere_eq ▸
  (smooth_normalize (vec3_ne h)).comp v vec3.contDiff.contDiffAt

theorem circle_unit {z : ℂ} (h : z ≠ 0) : ‖circle z‖ = 1 := circle_eq ▸
  NormedSpace.norm_normalize (vec2_ne h)

theorem sphere_unit {v : V} (h : v ≠ 0) : ‖sphere v‖ = 1 := sphere_eq ▸
  NormedSpace.norm_normalize (vec3_ne h)

theorem sphere_eq_vec {v : V} (hv : ‖v‖ = 1) : sphere v = vec3 v := sphere_eq ▸
  NormedSpace.normalize_eq_self_of_norm_eq_one ((vec3_norm v).trans hv)

theorem dimV : Module.finrank ℝ V = 3 := by
  rw [(WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℝ).toLinearEquiv.finrank_eq, Module.finrank_prod]
  norm_num

theorem dimPage : Module.finrank ℝ Page = 4 := by
  rw [Module.finrank_prod,dimV,Module.finrank_self]

/-- Cartesian coordinates are ordered as the two horizontal variables, the
vertical variable, then the page height. -/
theorem coord_bound (x : Local 4) (j : Fin 3) : |x j.castSucc| ≤ ‖(pagePoint x).2‖ := by
  have hf := WithLp.norm_fst_le ℂ (pagePoint x).2
  have hs := WithLp.norm_snd_le ℂ (pagePoint x).2
  fin_cases j
  · exact (Complex.abs_re_le_norm _).trans hf
  · exact (Complex.abs_im_le_norm _).trans hf
  · exact hs

def low (R : ℝ) : Local 5 := ![0,-R,-R,-R,0]
def high (R t : ℝ) : Local 5 := ![1,R,R,R,t]

theorem ordered {R t : ℝ} (hR : 0 ≤ R) (ht : 0 ≤ t) : low R ≤ high R t := by
  intro i
  fin_cases i <;> simp [low,high, hR, ht]

def bound (S : Stationary) := S.push.R + 1

theorem radius_pos (S : Stationary) : 0 < S.push.R := by linarith [S.push.positive,S.push.room]
theorem bound_pos (S : Stationary) : 0 < bound S := by unfold bound; linarith [radius_pos S]

def domain (S : Stationary) := pagePoint ⁻¹' body false S.push.r S.push.R

theorem clearance_cont (c : Leaf) : Continuous (clearance false c) := by
  cases c
  · exact continuous_norm
  · exact ((WithLp.continuous_fst 2 ℂ ℝ).sub continuous_const).norm
  · exact ((WithLp.continuous_fst 2 ℂ ℝ).sub continuous_const).norm

theorem closed_body (S : Stationary) : IsClosed (body false S.push.r S.push.R) := by
  have he : body false S.push.r S.push.R = slab S.push.R ∩
      ⋂ c, {p : Page | radius S.push.r c ≤ clearance false c p.2} := by
    ext p
    simp [body]
  rw [he]
  exact (isClosed_Icc.prod isClosed_closedBall).inter (isClosed_iInter fun c ↦
    isClosed_le continuous_const ((clearance_cont c).comp continuous_snd))

theorem compact_body (S : Stationary) : IsCompact (body false S.push.r S.push.R) :=
  (isCompact_Icc.prod (isCompact_closedBall _ _)).of_isClosed_subset (closed_body S) fun _ h ↦ h.1

theorem measurable_domain (S : Stationary) : MeasurableSet (domain S) :=
  ((closed_body S).preimage smooth_page.continuous).measurableSet

theorem domain_subset (S : Stationary) {h : ℝ} (h₁ : 1 ≤ h) :
    domain S ⊆ Icc (Fin.tail (low (bound S))) (Fin.tail (high (bound S) h)) := by
  intro x hx
  change pagePoint x ∈ body false S.push.r S.push.R at hx
  have hn : ‖(pagePoint x).2‖ ≤ S.push.R := mem_closedBall_zero_iff.mp hx.1.2
  have hh : 0 ≤ x 3 ∧ x 3 ≤ 1 := hx.1.1
  have hc (j : Fin 3) := abs_le.mp ((coord_bound x j).trans hn)
  have h₀ : -S.push.R ≤ x 0 ∧ x 0 ≤ S.push.R := hc 0
  have h₁' : -S.push.R ≤ x 1 ∧ x 1 ≤ S.push.R := hc 1
  have h₂ : -S.push.R ≤ x 2 ∧ x 2 ≤ S.push.R := hc 2
  constructor <;> intro i <;> fin_cases i
  all_goals dsimp [low,high,Fin.tail,bound] <;> linarith

end
end Submission.Obl.Surgery__stationaryMeridianMoment.Coordinates
