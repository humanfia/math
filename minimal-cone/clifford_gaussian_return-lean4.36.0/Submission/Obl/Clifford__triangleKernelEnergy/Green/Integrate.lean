import Submission.Lib.CliffordAngularCenter

/-! # Integrating a divergence over an open bounded region

Use a barrier b positive inside and zero at the boundary. The flux in
its gradient direction should be b times an integrable function. This
allows b to be a product of defining functions at corners. -/

open Submission.Lib.CliffordAngular.Angular
open Filter MeasureTheory Set Real
open scoped Topology ContDiff
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__triangleKernelEnergy.Green

namespace Barrier

def cutoff (S : Set (ℝ × ℝ)) (b F : Function2) (n : ℕ) : Function2 :=
  S.indicator fun z => smoothTransition (n*b z-1)*F z

variable {K S : Set (ℝ × ℝ)} {b F H J V : Function2}

structure Region (K S : Set (ℝ × ℝ)) (b : Function2) : Prop where
  compact : IsCompact K
  openSet : IsOpen S
  sub : S ⊆ K
  smooth : ContDiff ℝ 1 b
  pos : ∀ z ∈ S, 0 < b z
  bdry : ∀ z ∈ K, z ∉ S → b z = 0

variable (hs : Region K S b)
include hs

theorem off (n : ℕ) (F : Function2) {z : (ℝ × ℝ)} (hz : z ∉ S) :
    cutoff S b F n =ᶠ[𝓝 z] fun _ => (0:ℝ) := by
  by_cases hk : z ∈ K
  · have h : (n:ℝ)*b z < 1 := by rw [hs.bdry z hk hz,mul_zero]; norm_num
    filter_upwards [(continuous_const.mul hs.smooth.continuous).continuousAt.eventually
      (gt_mem_nhds h)] with x hx
    change (n:ℝ)*b x < 1 at hx
    by_cases h' : x ∈ S
    · rw [cutoff,indicator_of_mem h',smoothTransition.zero_of_nonpos
        (sub_nonpos.mpr (le_of_lt hx)),zero_mul]
    · exact indicator_of_notMem h' _
  · filter_upwards [hs.compact.isClosed.isOpen_compl.eventually_mem hk] with x hx
    exact indicator_of_notMem (fun h => hx (hs.sub h)) _

theorem integral_partial (n : ℕ) (e : (ℝ × ℝ))
    (hf : ∀ z ∈ S, ContDiffAt ℝ 1 F z) :
    let g := fun z => fderiv ℝ (cutoff S b F n) z e
    IntegrableOn g S ∧ (∫ z in S, g z) = 0 := by
  let c := cutoff S b F n
  have hc : ContDiff ℝ 1 c := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ S
    · have h : ContDiff ℝ 1 (fun y => smoothTransition (n*b y-1)) :=
        (smoothTransition.contDiff (n := 1)).comp
          ((contDiff_const.mul hs.smooth).sub contDiff_const)
      apply (h.contDiffAt.mul (hf z hz)).congr_of_eventuallyEq
      filter_upwards [hs.openSet.eventually_mem hz] with y hy
      exact indicator_of_mem hy _
    · exact contDiffAt_const.congr_of_eventuallyEq (off hs n F hz)
  have hK : HasCompactSupport c :=
    HasCompactSupport.intro hs.compact fun z hz => (off hs n F (mt (@hs.sub z) hz)).self_of_nhds
  have h : Integrable (fun z => fderiv ℝ c z e) :=
    ((hc.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      ((hK.fderiv ℝ).comp_left (g := fun l : (ℝ × ℝ) →L[ℝ] ℝ => l e) rfl)
  refine ⟨h.integrableOn,?_⟩
  dsimp only
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
    rw [(off hs n F hz).fderiv_eq]; simp)]
  have hi := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : (ℝ × ℝ) => (1:ℝ)) (g := c) (v := e)
    (by simp) (by simpa using h)
    (by simpa using hc.continuous.integrable_of_hasCompactSupport (μ := volume) hK)
    (fun _ _ => differentiableAt_const _) (fun z _ => hc.differentiable one_ne_zero z)
  simpa using hi

theorem inside {z : (ℝ × ℝ)} (hz : z ∈ S) (hf : ContDiffAt ℝ 1 F z) (n : ℕ) (e : (ℝ × ℝ)) :
    fderiv ℝ (cutoff S b F n) z e =
    smoothTransition (n*b z-1)*fderiv ℝ F z e +
      deriv smoothTransition (n*b z-1)*n*fderiv ℝ b z e*F z := by
  have he : cutoff S b F n =ᶠ[𝓝 z] fun x => smoothTransition (n*b x-1)*F x := by
    filter_upwards [hs.openSet.eventually_mem hz] with x hx using indicator_of_mem hx _
  have hd := (((hs.smooth.differentiable one_ne_zero z).hasFDerivAt.const_mul
    (n:ℝ)).sub_const (1:ℝ))
  have hc := ((smoothTransition.contDiff (n := 1)).differentiable
    (by simp) (n*b z-1)).hasDerivAt.comp_hasFDerivAt z hd
  simp only [Function.comp_def] at hc
  rw [he.fderiv_eq, (hc.fun_mul (hf.differentiableAt one_ne_zero).hasFDerivAt).fderiv]
  simp only [add_apply,smul_apply,
    smul_eq_mul]
  ring

omit hs in
theorem tail {x : ℝ} (h : 2 < x) :
    smoothTransition (x-1) = 1 ∧ deriv smoothTransition (x-1) = 0 := by
  have he : smoothTransition =ᶠ[𝓝 (x-1)] fun _ => (1:ℝ) := by
    filter_upwards [lt_mem_nhds (by linarith : 1 < x-1)] with y hy
    exact smoothTransition.one_of_one_le (le_of_lt hy)
  exact ⟨he.self_of_nhds,by rw [he.deriv_eq]; simp⟩

omit hs in
theorem bound : ∃ C, ∀ x : ℝ, 0 ≤ x → ‖deriv smoothTransition (x-1)*x‖ ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 2)).exists_bound_of_continuousOn
    (show Continuous (fun x => deriv smoothTransition (x-1)*x) from
      ((((smoothTransition.contDiff (n := 1)).continuous_deriv (by simp)).comp
        (continuous_id.sub continuous_const)).mul continuous_id)).continuousOn
  refine ⟨max C 0, fun x hx => ?_⟩
  rcases le_or_gt x 2 with h | h
  · exact (hC x ⟨hx,h⟩).trans (le_max_left _ _)
  · rw [(tail h).2, zero_mul,norm_zero]
    exact le_max_right _ _

theorem integral_div (hf : ∀ z ∈ S, ContDiffAt ℝ 1 F z)
    (hv : ∀ z ∈ S, ContDiffAt ℝ 1 V z)
    (he : ∀ z ∈ S, dr F z + dt V z = H z)
    (hc : ∀ z ∈ S, dr b z*F z + dt b z*V z = b z*J z)
    (hh : IntegrableOn H S) (hj : IntegrableOn J S) : (∫ z in S, H z) = 0 := by
  let W : ℕ → Function2 := fun n z => dr (cutoff S b F n) z + dt (cutoff S b V n) z
  have hi (n : ℕ) : IntegrableOn (W n) S ∧ (∫ z in S, W n z) = 0 := by
    obtain ⟨h1,h2⟩ := integral_partial hs n (1,0) hf
    obtain ⟨h3,h4⟩ := integral_partial hs n (0,1) hv
    refine ⟨h1.add h3,?_⟩
    dsimp only [W,dr,dt]
    rw [integral_add h1 h3,h2,h4,zero_add]
  have formula (n : ℕ) (z : (ℝ × ℝ)) (hz : z ∈ S) :
      W n z = smoothTransition (n*b z-1)*H z +
        deriv smoothTransition (n*b z-1)*(n*b z)*J z := by
    rw [← he z hz]
    dsimp only [W,dr,dt]
    rw [inside hs hz (hf z hz),inside hs hz (hv z hz)]
    have h := hc z hz
    dsimp only [dr,dt] at h
    linear_combination deriv smoothTransition (n*b z-1)*n*h
  obtain ⟨C,hC⟩ := bound
  have ht : Tendsto (fun n => ∫ z in S, W n z) atTop (𝓝 (∫ z in S, H z)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => ‖H z‖ + C*‖J z‖)
      (fun n => (hi n).1.aestronglyMeasurable)
      (hh.norm.add (hj.norm.const_mul C)) ?_ ?_
    · intro n
      filter_upwards [ae_restrict_mem hs.openSet.measurableSet] with z hz
      rw [formula n z hz]
      apply (norm_add_le _ _).trans
      rw [norm_mul,norm_mul,Real.norm_eq_abs,
        abs_of_nonneg (smoothTransition.nonneg _)]
      exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (smoothTransition.le_one _))
        (mul_le_mul_of_nonneg_right (hC _ (mul_nonneg (Nat.cast_nonneg _) (hs.pos z hz).le))
          (norm_nonneg _))
    · filter_upwards [ae_restrict_mem hs.openSet.measurableSet] with z hz
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const (hs.pos z hz)).eventually
        (eventually_gt_atTop 2)] with n hn
      rw [formula n z hz,(tail hn).1,(tail hn).2]
      ring
  exact tendsto_nhds_unique ht (by simp_rw [fun n => (hi n).2]; exact tendsto_const_nhds)

end Barrier
end Submission.Obl.Clifford__triangleKernelEnergy.Green
