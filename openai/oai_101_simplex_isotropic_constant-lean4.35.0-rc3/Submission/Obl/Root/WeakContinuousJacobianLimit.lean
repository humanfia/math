import Submission.Obl.Root.LipschitzMollifier
import Submission.Obl.Root.LipschitzVectorPoincare
import Submission.Obl.Entropy__linear_transport_limit.L2Limit

/-! A continuous limit of weak Jacobians has a classical C1 primitive. -/

open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped Topology Convolution

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.WeakContinuousJacobianLimit

open Submission.Obl.Entropy__continuous_jacobian_of_l2_limit
open Submission.Obl.Entropy__linear_transport_limit

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "γ" => stdGaussian E

set_option synthInstance.maxHeartbeats 200000 in
/-- Local L1 limits commute with mollified weak derivatives of Lipschitz maps. -/
theorem mollify_limit_hasFDerivAt (φ : ContDiffBump (0 : E))
    {u : ℕ → E → E} {f : E → E} {j : E → E →L[ℝ] E} {K : ℕ → NNReal}
    (hu : ∀ n, LipschitzWith (K n) (u n))
    (hf : LocallyIntegrable f volume) (hj : Continuous j)
    (hlim : ∀ S : Set E, IsCompact S →
      Tendsto (fun n => ∫ x in S, ‖u n x-f x‖) atTop (𝓝 0))
    (hdlim : ∀ S : Set E, IsCompact S →
      Tendsto (fun n => ∫ x in S, ‖fderiv ℝ (u n) x-j x‖) atTop (𝓝 0))
    (x : E) : HasFDerivAt (mollify φ f) (mollify φ j x) x := by
  have hv := mollify_tendsto_of_localL1 φ (fun n => (hu n).continuous.locallyIntegrable) hf hlim
  have hd := mollify_tendsto_of_localL1 φ
    (fun n => locallyIntegrable_of_integrable_gaussian
      ((LipschitzVectorPoincare.memLp_fderiv (hu n)).integrable (by norm_num)))
    hj.locallyIntegrable hdlim
  exact hasFDerivAt_of_tendstoLocallyUniformlyOn isOpen_univ
    hd.tendstoLocallyUniformlyOn (fun n y _ => LipschitzMollifier.hasFDerivAt_mollify φ (hu n) y)
    (fun y _ => hv.tendstoLocallyUniformlyOn.tendsto_at (mem_univ y)) (mem_univ x)

set_option synthInstance.maxHeartbeats 200000 in
/-- The approximating maps need only be Lipschitz; no continuity of their
Jacobians is assumed. -/
theorem continuous_jacobian_of_L2_limit {u : ℕ → E → E} {f : E → E}
    {j : E → E →L[ℝ] E} {K : ℕ → NNReal}
    (hu : ∀ n, LipschitzWith (K n) (u n)) (hf : MemLp f 2 γ)
    (hj : MemLp j 2 γ) (hjc : Continuous j)
    (hlim : Tendsto (fun n => ∫ x, ‖u n x-f x‖^2 ∂γ) atTop (𝓝 0))
    (hdlim : Tendsto (fun n => ∫ x, ‖fderiv ℝ (u n) x-j x‖^2 ∂γ) atTop (𝓝 0)) :
    ∃ g : E → E, ContDiff ℝ 1 g ∧ g=ᵐ[γ] f ∧ ∀ x, fderiv ℝ g x=j x := by
  have hfloc := locallyIntegrable_of_integrable_gaussian (hf.integrable (by norm_num))
  let φ : ℕ → ContDiffBump (0 : E) := fun n =>
    { rIn := (1/((n:ℝ)+1))/2
      rOut := 1/((n:ℝ)+1)
      rIn_pos := by positivity
      rIn_lt_rOut := half_lt_self (by positivity) }
  have hφ : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hratio : ∀ᶠ n in atTop, (φ n).rOut≤2*(φ n).rIn := by
    filter_upwards with n
    dsimp [φ]
    linarith
  have hae : ∀ᵐ x ∂volume, Tendsto (fun n => mollify (φ n) f x) atTop (𝓝 (f x)) :=
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hφ hratio hfloc
  have hd (n : ℕ) (x : E) : HasFDerivAt (mollify (φ n) f) (mollify (φ n) j x) x :=
    mollify_limit_hasFDerivAt (φ n) hu hfloc hjc
      (localL1_of_gaussianL2 (fun n => GaussianL2MapLimit.memLp_of_lipschitz (hu n)) hf hlim)
      (localL1_of_gaussianL2 (fun n => LipschitzVectorPoincare.memLp_fderiv (hu n)) hj hdlim) x
  obtain ⟨g,hgc,hgf,hgd⟩ := representative_of_locally_uniform_derivatives hd hjc
    (mollify_tendstoLocallyUniformly hφ hjc) hae
  exact ⟨g,hgc,gaussian_absolutelyContinuous_volume.ae_eq hgf,hgd⟩

/-- Centering and convergence of the weak derivatives suffice to produce a
centered C1 limit in Gaussian L2. -/
theorem centered_C1_limit {u : ℕ → E → E} {j : E → E →L[ℝ] E} {K : ℕ → NNReal}
    (hu : ∀ n, LipschitzWith (K n) (u n)) (hmean : ∀ n, (∫ x, u n x ∂γ)=0)
    (hj : MemLp j 2 γ) (hjc : Continuous j)
    (hdlim : Tendsto (fun n => ∫ x, ‖fderiv ℝ (u n) x-j x‖^2 ∂γ) atTop (𝓝 0)) :
    ∃ g : E → E, ContDiff ℝ 1 g ∧ MemLp g 2 γ ∧ (∫ x, g x ∂γ)=0 ∧
      (∀ x, fderiv ℝ g x=j x) ∧
      Tendsto (fun n => ∫ x, ‖u n x-g x‖^2 ∂γ) atTop (𝓝 0) := by
  have hmem (n : ℕ) := GaussianL2MapLimit.memLp_of_lipschitz (hu n)
  have hDmem (n : ℕ) := LipschitzVectorPoincare.memLp_fderiv (hu n)
  have hbound (n k : ℕ) : (∫ x, ‖u n x-u k x‖^2 ∂γ) ≤
      ((m:ℝ)^2+1)*∫ x, ‖fderiv ℝ (u n) x-fderiv ℝ (u k) x‖^2 ∂γ := by
    have hm : (∫ x, u n x-u k x ∂γ)=0 := by
      rw [integral_sub ((hmem n).integrable (by norm_num))
        ((hmem k).integrable (by norm_num)),hmean n,hmean k,sub_self]
    have he : ∀ᵐ x ∂γ, fderiv ℝ (fun y => u n y-u k y) x =
        fderiv ℝ (u n) x-fderiv ℝ (u k) x := by
      filter_upwards [gaussian_absolutelyContinuous_volume.ae_le (hu n).ae_differentiableAt,
        gaussian_absolutelyContinuous_volume.ae_le (hu k).ae_differentiableAt] with x hn hk
      exact (hn.hasFDerivAt.sub hk.hasFDerivAt).fderiv
    have hh := LipschitzVectorPoincare.centered_poincare ((hu n).sub (hu k)) hm
    have hei : (∫ x, ‖fderiv ℝ (fun y => u n y-u k y) x‖^2 ∂γ)=
        ∫ x, ‖fderiv ℝ (u n) x-fderiv ℝ (u k) x‖^2 ∂γ :=
      integral_congr_ae (he.mono fun x hx => congrArg (fun L => ‖L‖^2) hx)
    simpa only [Pi.sub_apply,hei] using hh
  obtain ⟨f,hf,hfmean,hlim⟩ := exists_centered_L2_limit_of_difference_bound hmem hmean hDmem hj
    hdlim (by positivity : 0<(m:ℝ)^2+1) hbound
  obtain ⟨g,hgc,hgf,hgd⟩ := continuous_jacobian_of_L2_limit hu hf hj hjc hlim hdlim
  refine ⟨g,hgc,(memLp_congr_ae hgf).mpr hf,(integral_congr_ae hgf).trans hfmean,hgd,?_⟩
  have he (n : ℕ) : (∫ x, ‖u n x-g x‖^2 ∂γ)=∫ x, ‖u n x-f x‖^2 ∂γ :=
    integral_congr_ae (hgf.mono fun x hx => by dsimp only; rw [hx])
  simpa only [he] using hlim

end Submission.Obl.Root.WeakContinuousJacobianLimit
