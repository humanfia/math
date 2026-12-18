import Submission.Lib.CliffordJacobi.Fold

/-! # Signed kernel of the flat solution

A homogeneous linearized deformation of the plane solves the backward
heat equation on it. Its time derivative solves the same equation and
has negative degree, hence vanishes by the comparison theorem.
-/

open CliffordGaussianReturn Submission.Lib.CliffordProfile Submission.Lib.CliffordReturn
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordJacobi

def plane : Profile := fun p => p.1 4

theorem plane_smooth : ContDiff ℝ ∞ plane := by delta plane; fun_prop

theorem plane_signed : Variation plane :=
  ⟨plane_smooth.contDiffOn, fun _ _ _ _ _ => rfl, fun _ _ _ _ h => h.2.2, fun _ _ _ => rfl⟩

theorem dir_plane (p v : Point) : dir v plane p = v.1 4 := by
  have h := (hasFDerivAt_apply (𝕜 := ℝ) 4 p.1).comp p hasFDerivAt_fst
  exact DFunLike.congr_fun h.fderiv v

theorem gx_plane (p : Point) : gx plane p = axis 4 := by
  funext i
  change dir (space i) plane p = _
  rw [dir_plane]
  delta space axis; simp [Pi.single_apply,eq_comm]

theorem dxx_plane (p : Point) (i j : Idx) : dxx plane p i j = 0 := by
  have he : dir (space j) plane = fun _ => (space j).1 4 := funext fun x => dir_plane x _
  rw [dxx, he, dir, fderiv_const_apply, zero_apply]

theorem ds_plane (p : Point) : ds plane p = 0 := dir_plane p timeDir

theorem plane_regular : Regular plane := by
  intro p _ _ _
  rw [Q, gx_plane, dot_of_axis]
  exact show 0 < (axis 4 : X) 4 by delta axis; simp

theorem plane_transverse : Transverse plane := by
  intro x s _ _ hz
  refine ⟨axis 4, by rwa [dot_of_axis], ?_⟩
  change dir (space 4) plane (x,s) ≠ 0
  rw [dir_plane]; delta space axis; simp

theorem zero_plane (U V : Profile) (p : Point) : trilinear U V plane p = 0 := by
  simp [trilinear,contraction,dxx_plane,ds_plane]

theorem equation_plane : equation 0 plane = fun _ => 0 := by
  funext p
  rw [equation_eq plane_smooth.contDiffAt, zero_plane]

theorem solves_plane : Solves 0 plane := by
  intro p _ _ _
  rw [equation_plane]

theorem R_plane (p : Point) : R plane p = 0 := by
  simp only [R, equation_plane, dir, fderiv_const_apply, zero_apply]

theorem linear_plane (V : Profile) (p : Point) :
    linear plane V p = (∑ j : Idx, dxx V p j j) - dxx V p 4 4 + 2 * ds V p := by
  rw [linear, zero_plane, zero_plane, zero_add, zero_add, trilinear, gx_plane,
    contraction, dot_of_axis]
  delta axis; simp [Pi.single_apply, Finset.sum_sub_distrib, mul_sub, mul_ite, ite_mul]

variable {V : Profile} {p : Point}

theorem heat_derivative (hv : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ V q) (v : Point) :
    HasDerivAt (fun t : ℝ => linear plane V (p + t • v)) (linear plane (dir v V) p) 0 := by
  let γ : ℝ → Point := fun t => p + t • v
  have hγ : γ 0 = p := by simp [γ]
  have dγ : HasDerivAt γ v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add p
  have d (F : Profile) (hf : ContDiffAt ℝ ∞ F p) :
      HasDerivAt (F ∘ γ) (dir v F p) 0 := by
    have hf' : ContDiffAt ℝ ∞ F (γ 0) := by rwa [hγ]
    simpa only [hγ, dir] using
      (hf'.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 dγ
  have d₂ (i j : Idx) : HasDerivAt (fun t => dxx V (γ t) i j)
      (dxx (dir v V) p i j) 0 := by
    delta dxx
    rw [← commute3 hv v]
    exact d _ (dir_smooth (dir_smooth hv.self_of_nhds _) _)
  have db : HasDerivAt ((dir timeDir V) ∘ γ) (dir timeDir (dir v V) p) 0 := by
    rw [commute hv.self_of_nhds timeDir v]
    exact d _ (dir_smooth hv.self_of_nhds _)
  simp only [linear_plane]
  exact ((HasDerivAt.fun_sum (u := Finset.univ) fun i _ => d₂ i i).fun_sub
    (d₂ 4 4)).fun_add (db.const_mul 2)

theorem heat_closed (hv : ContDiffOn ℝ ∞ V {0}ᶜ) (hj : InteriorKernel plane V) :
    InteriorKernel plane (ds V) := by
  intro p hs hz
  have he : (fun t : ℝ => linear plane V (p + t • timeDir)) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [lt_mem_nhds (show -p.2 < 0 from neg_neg_of_pos hs)] with t ht
    have hq : 0 < (p + t • timeDir).2 := by
      simp [timeDir]
      linarith [show -p.2 < t from ht]
    have hqz : plane (p + t • timeDir) = 0 := by simpa [plane,timeDir] using hz
    have hd := hj _ hq hqz
    rw [R_plane, mul_zero] at hd
    exact (mul_eq_zero.mp hd).resolve_left (plane_regular _ hq.le (point_ne hq) hqz).ne'
  have h := (heat_derivative (regular_near hv (point_ne hs)) timeDir).unique
    ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq he)
  change linear plane (ds V) p = 0 at h
  rw [h,R_plane,mul_zero,mul_zero]

theorem heat_time_zero (hv : Variation V) (hj : InteriorKernel plane V)
    (hs : 0 < p.2) (hz : plane p = 0) : ds V p = 0 := by
  by_contra h
  obtain ⟨q, _, _, he⟩ := obstruction plane_signed.1 plane_signed.2.1 plane_regular
    solves_plane hv.1 hv.2.1 (heat_closed hv.1 hj) hs hz h (axis 4)
  rw [dir_plane] at he; delta axis at he; simp at he

theorem heat_time_const (hv : Variation V) (hj : InteriorKernel plane V)
    {x : X} (hx : x 4 = 0) {s t : ℝ} (hs : 0 ≤ s) (hn : (x,s) ≠ (0 : Point))
    (ht : s ≤ t) : V (x,t) = V (x,s) := by
  rcases ht.eq_or_lt with rfl | h
  · rfl
  have hd (a : ℝ) (ha : s ≤ a) :
      HasDerivAt (fun r : ℝ => V (x,r)) (ds V (x,a)) a := by
    have hne : (x,a) ≠ (0 : Point) := by
      rcases ha.eq_or_lt with rfl | hlt
      · exact hn
      · exact point_ne (hs.trans_lt hlt)
    have hh := (regular_near hv.1 hne).self_of_nhds.differentiableAt (by simp)
    exact hh.hasFDerivAt.comp_hasDerivAt a
      ((hasDerivAt_const a x).prodMk (hasDerivAt_id' a))
  have hdiff : DifferentiableOn ℝ (fun r : ℝ => V (x,r)) (Icc s t) :=
    fun a ha => (hd a ha.1).differentiableAt.differentiableWithinAt
  obtain ⟨a,ha,he⟩ := exists_deriv_eq_slope _ h hdiff.continuousOn
    (hdiff.mono Ioo_subset_Icc_self)
  rw [(hd a ha.1.le).deriv, heat_time_zero (p := (x,a)) hv hj (hs.trans_lt ha.1) hx] at he
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right (sub_pos.mpr h).ne')

/-- Only the interior equation is needed, even to conclude vanishing on
the limiting hyperplane at the collapsed orbit. -/
theorem plane_kernel (hv : Variation V) (hj : InteriorKernel plane V)
    (hs : 0 ≤ p.2) (hn : p ≠ 0) (hz : plane p = 0) : V p = 0 := by
  obtain ⟨x,s⟩ := p
  have hx : x 4 = 0 := hz
  have he := center_limit hv x (fun t ht =>
    heat_time_const hv hj hx zero_le_one (by simp) ht)
  rw [hx,zero_mul] at he
  rcases le_total s 1 with h | h
  · exact (heat_time_const hv hj hx hs hn h).symm.trans he.symm
  · exact (heat_time_const hv hj hx zero_le_one (by simp) h).trans he.symm

theorem interior_of_linearized {H : Profile} (hh : ContDiffOn ℝ ∞ H {0}ᶜ)
    (hv : Variation V)
    (hj : ∀ q : Point, 0 ≤ q.2 → q ≠ 0 → H q = 0 →
      dot (gx H q) (gx H q) * deriv (fun t : ℝ => equation 0 (H + t • V) q) 0 =
        V q * fderiv ℝ (equation 0 H) q (gx H q, 0)) :
    InteriorKernel H V := by
  intro q hs hz
  have h := hj q hs.le (point_ne hs) hz
  rw [deriv_equation (regular_near hh (point_ne hs)).self_of_nhds
    (regular_near hv.1 (point_ne hs)).self_of_nhds] at h
  exact h

theorem plane_nondegenerate : Nondegenerate plane :=
  fun _ hv hj _ hs hn hz =>
    plane_kernel hv (interior_of_linearized plane_signed.1 hv hj) hs hn hz

/-- All the conditions of the Gaussian-profile problem with the
off-equator condition deleted. -/
theorem flat_model :
    ∃ H : Profile, Variation H ∧ Regular H ∧ Transverse H ∧ Solves 0 H ∧
      Nondegenerate H ∧ (∀ x : X, slice H x = 0 → x 4 = 0) :=
  ⟨plane,plane_signed,plane_regular,plane_transverse,solves_plane,plane_nondegenerate,
    fun _ h => h⟩

end Submission.Lib.CliffordJacobi
