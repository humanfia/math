import Submission.Lib.CliffordProfile
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # From a weighted profile to a signed Gaussian disk -/
open CliffordGaussianReturn Filter Set
open scoped ContDiff Topology ENNReal

set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordLift
open Submission.Lib.CliffordProfile

variable {H : Profile} {J : Param}

theorem away {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f : U → V}
    (hf : ContDiffOn ℝ ∞ f {0}ᶜ) {x : U} (hx : x ≠ 0) : ContDiffAt ℝ ∞ f x :=
  hf.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hx)

theorem one_ne {U : Type} [Zero U] (x : U) : (x,(1 : ℝ)) ≠ 0 :=
  fun h => one_ne_zero (congrArg Prod.snd h : (1 : ℝ) = 0)

theorem smooth_slice_one {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f : U × ℝ → V}
    (hf : ContDiffOn ℝ ∞ f {0}ᶜ) : ContDiff ℝ ∞ (fun x => f (x,1)) := by
  rw [contDiff_iff_contDiffAt]
  exact fun x => (away hf (one_ne x)).comp (f := fun y => (y,1)) x (by fun_prop)

theorem slice_smooth (h : Admissible H) : ContDiff ℝ ∞ (slice H) :=
  smooth_slice_one h.smooth

theorem norm_toLp_sq {n : ℕ} (v : E (Fin n)) :
    ‖WithLp.toLp 2 v‖ ^ 2 = dot v v := by
  rw [EuclideanSpace.norm_sq_eq, dot_def]
  simp only [Real.norm_eq_abs, sq_abs, ← sq]

/-- A continuous injective parametrization preserving Euclidean radii is a closed embedding,
even though the norm on the coordinate spaces is the supremum norm. -/
theorem closed_embedding {m n : ℕ} {f : E (Fin m) → E (Fin n)}
    (hc : Continuous f) (hi : Function.Injective f) (hr : ∀ v, dot (f v) (f v) = dot v v) :
    Topology.IsClosedEmbedding f := by
  have hd : IsProperMap ((fun x : E (Fin n) => ‖WithLp.toLp 2 x‖) ∘ f) := by
    let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm.toHomeomorph
    have he : (fun x : E (Fin n) => ‖WithLp.toLp 2 x‖) ∘ f = dist 0 ∘ e := by
      funext v
      change ‖WithLp.toLp 2 (f v)‖ = dist 0 (WithLp.toLp 2 v)
      rw [dist_zero_left]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        ((norm_toLp_sq _).trans ((hr v).trans (norm_toLp_sq v).symm))
    rw [he]
    exact (isProperMap_dist 0).comp e.isProperMap
  exact .of_continuous_injective_isClosedMap hc hi
    (isProperMap_of_comp_of_t2 hc (PiLp.continuous_toLp 2 _).norm hd).isClosedMap

theorem cutoff_exists (h : Admissible H) :
    ∃ c : ℝ × X → ℝ, ContDiff ℝ ∞ c ∧
      ∀ y : X, dot y y = 1 → ∀ᶠ x in 𝓝 y, ∀ s : ℝ, c (s,x) = H (x,s) := by
  let b : ContDiffBump (1 : ℝ) := ⟨1/4, 1/2, by norm_num, by norm_num⟩
  have hd : ContDiff ℝ ∞ (fun y : X => dot y y) := by delta dot; fun_prop
  refine ⟨fun p => b (dot p.2 p.2) * H (p.2, p.1), ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : p.2 = 0
    · have hn : ∀ᶠ x : ℝ × X in 𝓝 p, dot x.2 x.2 < 1/2 := by
        apply (hd.continuous.comp continuous_snd).continuousAt.eventually
          (gt_mem_nhds _)
        simp [hp, dot_def]
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hn] with x hx
      have hm : b.rOut ≤ dist (dot x.2 x.2) 1 := by
        rw [Real.dist_eq]
        change 1 / 2 ≤ _
        exact le_trans (by linarith : 1/2 ≤ -(dot x.2 x.2 - 1)) (neg_le_abs _)
      rw [b.zero_of_le_dist hm, zero_mul]
    · have hne : (p.2,p.1) ≠ 0 := fun he => hp (congrArg Prod.fst he)
      exact ((b.contDiff.comp (hd.comp contDiff_snd)).contDiffAt).mul
        ((away h.smooth hne).comp (f := fun x : ℝ × X => (x.2,x.1)) p (by fun_prop))
  · intro y hy
    have ht := hd.continuous.tendsto y
    rw [hy] at ht
    filter_upwards [ht.eventually b.eventuallyEq_one] with x hx s
    change b (dot x x) = 1 at hx
    rw [hx, one_mul]


theorem collar_of_profile (h : Admissible H) (j : Parametrizes H J) :
    collar (slice H) := by
  obtain ⟨c,hc,he⟩ := cutoff_exists h
  refine ⟨1, c, zero_lt_one, hc, ?_, ?_, ?_⟩
  · let v : Y := axis 0
    have hv : dot v v = 1 := by
      rw [show v = axis 0 from rfl, dot_of_axis]
      exact Pi.single_eq_same _ _
    have hy := (j.radius v 0 le_rfl).trans hv
    refine ⟨J (v,0), hy, ?_⟩
    rw [(he _ hy).self_of_nhds]
    change J (v,0) ∈ {x | H (x,0) = 0}
    rw [← j.image 0 le_rfl]
    exact ⟨v,rfl⟩
  · intro y hy hz
    have hn : (y,(0 : ℝ)) ≠ 0 := by
      intro e
      have : y = 0 := congrArg Prod.fst e
      exact zero_ne_one (((dot_eq_zero y).mpr this).symm.trans hy)
    have h0 : H (y,0) = 0 := ((he y hy).self_of_nhds 0).symm.trans hz
    have hd := (away h.smooth hn).differentiableAt (by simp)
    refine ⟨gx H (y,0), ?_, ?_⟩
    · simpa only [mul_zero, zero_mul, add_zero, h0] using euler h.homog le_rfl hd
    · have hev : (fun u => c (0,u)) =ᶠ[𝓝 y] H ∘ (fun u => (id u,(0 : ℝ))) :=
        (he _ hy).mono fun _ hh => hh 0
      have hd' := (hasFDerivAt_id (𝕜 := ℝ) y).prodMk (hasFDerivAt_const (0 : ℝ) y)
      rw [hev.fderiv_eq, (hd.hasFDerivAt.comp y hd').fderiv]
      change fderiv ℝ H (y,0) (gx H (y,0),0) ≠ 0
      rw [fderiv_dot]
      exact (h.regular _ le_rfl hn h0).ne'
  · intro r hr _ y hy
    rw [(he _ hy).self_of_nhds]
    have ha := h.homog y (r⁻¹ ^ 2) (sq_nonneg _) r hr
    rw [← mul_pow, mul_inv_cancel₀ hr.ne', one_pow] at ha
    change H (y,r⁻¹ ^ 2) = 0 ↔ H (r • y,1) = 0
    rw [ha, mul_eq_zero, or_iff_right hr.ne']

/-- A profile at zero parameter gives every clause of the signed Gaussian disk. -/
theorem disk_of_profile (h : Admissible H) (j : Parametrizes H J) (sol : Solves 0 H) :
    disk (slice H) := by
  refine ⟨slice_smooth h, fun x y => h.blocks x y 1 zero_le_one,
    fun x => h.odd x 1 zero_le_one, h.nonflat, ?_, ?_, collar_of_profile h j⟩
  · intro x hx
    have hd := away h.smooth (one_ne x)
    have he := sol (x,1) zero_le_one (one_ne x) hx
    rw [gaussian_curvature h.homog hd hx] at he
    refine ⟨?_, sub_eq_zero.mp he⟩
    rw [slice_grad (hd.differentiableAt (by simp))]
    exact h.regular _ zero_le_one (one_ne x) hx
  · have hc := smooth_slice_one j.smooth
    exact ⟨fun v => J (v,1), hc,
      (closed_embedding hc.continuous (j.inj 1 zero_le_one)
        (fun v => j.radius v 1 zero_le_one)).isEmbedding,
      fun v => j.rank v 1 zero_le_one (one_ne v), j.image 1 zero_le_one⟩

end Submission.Lib.CliffordLift

