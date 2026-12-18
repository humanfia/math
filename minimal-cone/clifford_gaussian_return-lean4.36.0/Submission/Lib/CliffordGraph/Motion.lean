import Submission.Lib.CliffordGraph.Kernel
import Submission.Lib.CliffordGraph.Scalar
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Differentiate the equation along any curve of zeros -/
open CliffordGaussianReturn Submission.Lib.CliffordProfile Submission.Lib.CliffordReturn
open Submission.Lib.CliffordJacobi Submission.Lib.CliffordStationary
open Submission.Lib.CliffordPolynomial (jacobi)
open Set Filter
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordGraph

variable {p v : Point} {γ : ℝ → Point} {H V : Profile}

theorem moving_value (hγ : HasDerivAt γ v 0) (hp : γ 0 = p)
    (hh : ContDiffAt ℝ ∞ H p) (hv : ContDiffAt ℝ ∞ V p) :
    HasDerivAt (fun t : ℝ => H (γ t) + t * V (γ t)) (V p + dir v H p) 0 := by
  subst p
  have h := (hh.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hγ
  have k := (hv.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hγ
  have hk := h.fun_add ((hasDerivAt_id' (0:ℝ)).fun_mul k)
  rw [one_mul,zero_mul,add_zero,add_comm] at hk
  exact hk

theorem moving_equation (hγ : HasDerivAt γ v 0) (hp : γ 0 = p)
    (hh : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ H y) (hv : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ V y) :
    HasDerivAt (fun t : ℝ => equation 0 (H + t • V) (γ t))
      (linear H V p + dir v (equation 0 H) p) 0 := by
  have ht : Tendsto γ (𝓝 0) (𝓝 p) := hp ▸ hγ.continuousAt.tendsto
  have he := ht.eventually (hh.and hv)
  have h := hh.self_of_nhds
  have k := hv.self_of_nhds
  let W := V + (1:ℝ) • dir v H
  have d (w : Point) :
      HasDerivAt (fun t : ℝ => dir w (H + t • V) (γ t)) (dir w W p) 0 := by
    dsimp only [W]
    rw [dir_add_smul (k.differentiableAt (by simp))
      ((dir_smooth h v).differentiableAt (by simp)),one_mul,commute h w v]
    apply (moving_value hγ hp (dir_smooth h w) (dir_smooth k w)).congr_of_eventuallyEq
    filter_upwards [he] with t ht
    exact dir_add_smul (ht.1.differentiableAt (by simp)) (ht.2.differentiableAt (by simp)) t
  have dd (i j : Idx) :
      HasDerivAt (fun t : ℝ => dxx (H + t • V) (γ t) i j) (dxx W p i j) 0 := by
    delta dxx
    dsimp only [W]
    rw [dir2_add_smul k (dir_smooth h v),one_mul,← commute3 hh v]
    apply (moving_value hγ hp (dir_smooth (dir_smooth h _) _)
      (dir_smooth (dir_smooth k _) _)).congr_of_eventuallyEq
    filter_upwards [he] with t ht
    exact dir2_add_smul ht.1 ht.2 t
  have dl := deriv_contraction (g := fun t : ℝ => gx (H + t • V) (γ t))
    (b := fun t : ℝ => ds (H + t • V) (γ t)) (u := gx W p)
    (A := fun t : ℝ => dxx (H + t • V) (γ t)) (fun i => d (space i)) (d timeDir) dd
  simp only [zero_smul,add_zero,hp] at dl
  have hw : linear H V p + dir v (equation 0 H) p = linear H W p := by
    dsimp only [W]
    rw [linear_add_smul H k (dir_smooth h v) 1,one_mul,dir_equation hh]
  rw [hw]
  apply dl.congr_of_eventuallyEq
  filter_upwards [he] with t ht
  exact equation_eq (ht.1.add (ht.2.const_smul t))

theorem moving_jacobi (hγ : HasDerivAt γ v 0) (hp : γ 0 = p)
    (hs : 0 < p.2) (hh : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ H y)
    (hv : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ V y)
    (hr : Regular H) (he : Solves 0 H)
    (hz : ∀ᶠ t : ℝ in 𝓝 0, (H + t • V) (γ t) = 0) :
    Q H p * deriv (fun t : ℝ => equation 0 (H + t • V) (γ t)) 0 = jacobi H V p := by
  have h := hh.self_of_nhds
  have h0 : H p = 0 := by simpa only [zero_smul,add_zero,hp] using hz.self_of_nhds
  have hd := moving_value hγ hp h hv.self_of_nhds
  have h₁ : V p + dir v H p = 0 :=
    hd.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq hz)
  have hq : Q H p ≠ 0 := (hr _ hs.le (point_ne hs) h0).ne'
  let n : Point := (gx H p,0)
  have hn : dir n H p = Q H p := fderiv_dot H p _
  have hu : dir ((Q H p)⁻¹ • n) H p = 1 := by
    rw [dir,map_smul,smul_eq_mul]
    exact (congrArg ((Q H p)⁻¹ * ·) hn).trans (inv_mul_cancel₀ hq)
  have ht : dir (Q H p • v + V p • n) H p = 0 := by
    rw [dir,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    change Q H p * dir v H p + V p * dir n H p = 0
    rw [hn]
    linear_combination Q H p * h₁
  have hm : ∀ᶠ y in 𝓝 p, H y = 0 → equation 0 H y ≤ equation 0 H p := by
    filter_upwards [continuousAt_snd.eventually (lt_mem_nhds hs)] with y hy hz'
    exact (he y hy.le (point_ne hy) hz' |>.trans (he p hs.le (point_ne hs) h0).symm).le
  have hd' := tangent_frechet h h0 hu ((smooth_eqn hh).differentiableAt (by simp)) hm ht
  rw [dir,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hd'
  change Q H p * dir v (equation 0 H) p + V p * R H p = 0 at hd'
  rw [(moving_equation hγ hp hh hv).deriv]
  delta jacobi
  linear_combination hd'

open Submission.Lib.CliffordAngular.Angular (jet dr dt)
variable {z : Base} {g k : Scalar}

/-- A globally smooth representative of a smooth germ. -/
theorem smooth_germ (hk : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ k y) :
    ∃ f : Scalar, ContDiff ℝ ∞ f ∧ k =ᶠ[𝓝 z] f := by
  obtain ⟨b,hb,_,hd,_,hz⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (show {y | ContDiffAt ℝ ∞ k y} ∈ 𝓝 z from hk)
  let w := fun x => Real.smoothTransition (2*b x)
  have hw : ContDiff ℝ ∞ w :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul hd)
  refine ⟨fun y => w y * k y,contDiff_iff_contDiffAt.mpr fun y => ?_,?_⟩
  · by_cases hy : y ∈ tsupport b
    · exact hw.contDiffAt.mul (show ContDiffAt ℝ ∞ k y from hb hy)
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with x hx
    simp [w,hx]
  · have h₀ : 1 < 2*b z := by rw [hz]; norm_num
    filter_upwards [(continuous_const.mul hd.continuous).continuousAt.eventually
      (lt_mem_nhds h₀)] with y hy
    dsimp only [w]
    rw [Real.smoothTransition.one_of_one_le (show 1 ≤ 2 * b y from hy.le),one_mul]

theorem jet_congr (h : g =ᶠ[𝓝 z] k) : jet g z = jet k z := by
  have hr : dr g =ᶠ[𝓝 z] dr k :=
    (h.fderiv (𝕜 := ℝ)).mono fun _ he => DFunLike.congr_fun he (1,0)
  have ht : dt g =ᶠ[𝓝 z] dt k :=
    (h.fderiv (𝕜 := ℝ)).mono fun _ he => DFunLike.congr_fun he (0,1)
  delta jet dr dt
  rw [h.eq_of_nhds,h.fderiv_eq,show fderiv ℝ (fun y => fderiv ℝ g y (1,0)) z =
    fderiv ℝ (fun y => fderiv ℝ k y (1,0)) z from hr.fderiv_eq,
    show fderiv ℝ (fun y => fderiv ℝ g y (0,1)) z =
    fderiv ℝ (fun y => fderiv ℝ k y (0,1)) z from ht.fderiv_eq]

theorem residual_congr (h : g =ᶠ[𝓝 z] k) : residual g z = residual k z := by
  let y : Base := (z.1+z.2^2,z.2)
  let ψ : Base → Base := fun w => (w.1-w.2^2,w.2)
  have he : ψ y = z := Prod.ext (add_sub_cancel_right _ _) rfl
  have ht : Tendsto ψ (𝓝 y) (𝓝 z) := he ▸ (show Continuous ψ by dsimp [ψ]; fun_prop).tendsto y
  have ha : angular g =ᶠ[𝓝 y] angular k := (h.comp_tendsto ht).mono fun _ hh => congrArg Neg.neg hh
  delta residual
  dsimp only
  rw [h.eq_of_nhds,jet_congr ha]

theorem equation_congr (h : H =ᶠ[𝓝 p] V) : equation 0 H p = equation 0 V p := by
  have hg : gx H =ᶠ[𝓝 p] gx V := (h.fderiv (𝕜 := ℝ)).mono
    fun _ he => funext fun _ => DFunLike.congr_fun he _
  rw [equation_spatial,equation_spatial]
  delta Q spatial ds
  rw [hg.eq_of_nhds,hg.fderiv_eq,h.fderiv_eq]

theorem residual_local (hk : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ k y) (hz : z ∈ domain k) :
    equation 0 (profile k) (chart k z) = residual k z := by
  obtain ⟨f,hf,he⟩ := smooth_germ hk
  have hfz : z ∈ domain f := ⟨he.eq_of_nhds ▸ hz.1,hz.2⟩
  have hc : chart k z = chart f z := by rw [chart,chart,he.eq_of_nhds]
  have ht := (coord_smooth (chart_ne hz)).continuousAt.tendsto
  rw [chart_coord hz] at ht
  have hh : profile k =ᶠ[𝓝 (chart k z)] profile f := by
    filter_upwards [ht.eventually he] with x hx
    rw [profile,profile,vary,vary,hx]
  rw [equation_congr hh,hc,residual_eq hf hfz,residual_congr he]

theorem profile_add (g k : Scalar) (t : ℝ) :
    profile (g + t • k) = profile g + t • vary k := by
  funext y
  simp only [profile,vary,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem chart_diff (k : Scalar) (hz : z ∈ core g) :
    DifferentiableAt ℝ (fun t : ℝ => chart (g + t • k) z) 0 := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hz.1
  have hd : DifferentiableAt ℝ (fun t : ℝ => (g + t • k) z) 0 := by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    fun_prop
  have hl := ((differentiableAt_const (c := z.1) |>.sub hd).div_const (2:ℝ)).sqrt
    (show (z.1 - (g + (0:ℝ) • k) z)/2 ≠ 0 by rw [zero_smul,add_zero]; linarith)
  have hr := ((differentiableAt_const (c := z.1) |>.add hd).div_const (2:ℝ)).sqrt
    (show (z.1 + (g + (0:ℝ) • k) z)/2 ≠ 0 by rw [zero_smul,add_zero]; linarith)
  apply DifferentiableAt.prodMk
  · apply differentiableAt_pi.mpr
    intro i
    fin_cases i <;> first | exact hl | exact hr | exact differentiableAt_const _
  · exact differentiableAt_const _

theorem core_open (hg : Shape g) : IsOpen (core g) := by
  have h₁ := isOpen_lt hg.smooth.continuous.abs continuous_fst
  have hc : Continuous (fun y : Base => y.1+y.2^2) := by fun_prop
  exact h₁.inter (isOpen_lt hc continuous_const)

theorem perturbed_domain (k : Scalar) (hz : z ∈ core g) :
    ∀ᶠ t : ℝ in 𝓝 0, z ∈ domain (g + t • k) := by
  have hc : Continuous (fun t : ℝ => |(g + t • k) z|) := by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    fun_prop
  have h₀ : |(g + (0:ℝ) • k) z| < z.1 := by rw [zero_smul,add_zero]; exact hz.1
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h₀)] with t ht
  exact ⟨ht.le,hz.2.le⟩

/-- The Jacobi equation on the core is the derivative of the two-variable
residual at fixed graph coordinates. The last argument of the angular
polynomial varies as well as the two-jet. -/
theorem jacobi_eq_deriv (hg : Shape g) (he : Equation g) (hk : Trace g k) (hz : z ∈ core g) :
    jacobi (profile g) (vary k) (chart g z) =
      Q (profile g) (chart g z) * deriv (fun t : ℝ => residual (g + t • k) z) 0 := by
  have hd := core_domain hz
  have hp := chart_ne hd
  have hs : 0 < (chart g z).2 := sub_pos.mpr hz.2
  have hf : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ k y :=
    ((core_open hg).eventually_mem hz).mono fun _ hy => trace_smooth hg hk hy
  have hv : ∀ᶠ q in 𝓝 (chart g z), ContDiffAt ℝ ∞ (vary k) q := by
    have ht := (coord_smooth hp).continuousAt.tendsto
    rw [chart_coord hd] at ht
    filter_upwards [ht.eventually hf,eventually_ne_nhds hp] with q hq hn
    exact vary_smooth hn hq
  let γ := fun t : ℝ => chart (g + t • k) z
  have hγ : HasDerivAt γ _ 0 := (chart_diff k hz).hasDerivAt
  have h₀ : γ 0 = chart g z := by simp [γ]
  have hx : ∀ᶠ t : ℝ in 𝓝 0, (profile g + t • vary k) (γ t) = 0 := by
    filter_upwards [perturbed_domain k hz] with t ht
    rw [← profile_add]
    exact chart_zero ht
  have hl := moving_jacobi hγ h₀ hs (regular_near (profile_variation hg).1 hp) hv
    (regular hg) (solves hg he) hx
  rw [← hl]
  apply congrArg (_ * ·)
  apply EventuallyEq.deriv_eq
  filter_upwards [perturbed_domain k hz] with t ht
  rw [← profile_add]
  exact residual_local (hf.mono fun _ h => hg.smooth.contDiffAt.add (h.const_smul t)) ht

theorem spectral_iff (hg : Shape g) (he : Equation g) :
    Spectral g ↔ ∀ k : Scalar, Trace g k →
      (∀ z ∈ core g, deriv (fun t : ℝ => residual (g + t • k) z) 0 = 0) →
      ∀ z ∈ domain g, k z = 0 := by
  have hi (k : Scalar) (hk : Trace g k) (z : Base) (hz : z ∈ core g) :
      jacobi (profile g) (vary k) (chart g z) = 0 ↔
      deriv (fun t : ℝ => residual (g + t • k) z) 0 = 0 := by
    have hd := core_domain hz
    have hq := regular hg _ (chart_nonneg hd) (chart_ne hd) (chart_zero hd)
    rw [jacobi_eq_deriv hg he hk hz,mul_eq_zero,or_iff_right hq.ne']
  exact ⟨fun h k hk h₁ => h k hk fun z hz => (hi k hk z hz).mpr (h₁ z hz),
    fun h k hk h₁ => h k hk fun z hz => (hi k hk z hz).mp (h₁ z hz)⟩
