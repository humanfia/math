import Submission.Lib.CliffordJacobi.Contact
import Submission.Lib.CliffordReturn

/-! # Linearization by polarization of the weighted parabolic equation

This uses no inverses of block radii. Spatial and time translations are
treated on the same footing as variations of a defining function. -/

open CliffordGaussianReturn Submission.Lib.CliffordProfile Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordJacobi

abbrev Point := X × ℝ
abbrev Idx := Fin 5
abbrev space (i : Idx) : Point := (axis i, 0)
abbrev timeDir : Point := (0,1)

def dxx (F : Profile) (p : Point) (i j : Idx) := dir (space i) (dir (space j) F) p

def contraction (u v : X) (b : ℝ) (A : Idx → Idx → ℝ) :=
  (∑ i, ∑ j, u i * (v i * A j j - v j * A j i)) + 2 * dot u v * b

def trilinear (K L F : Profile) (p : Point) :=
  contraction (gx K p) (gx L p) (ds F p) (dxx F p)

def linear (H V : Profile) (p : Point) :=
  trilinear V H H p + trilinear H V H p + trilinear H H V p

variable {p : Point} {H V F : Profile}

theorem dxx_apply (hh : ContDiffAt ℝ ∞ H p) (i : Idx) (v : X) :
    fderiv ℝ (gx H) p (v,0) i = ∑ j, v j * dxx H p j i := by
  have he : (v,(0 : ℝ)) = ∑ j, v j • space j := by
    apply Prod.ext
    · ext k
      delta space axis
      simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    · delta space axis
      simp [Prod.snd_sum]
  have hd (i : Idx) : DifferentiableAt ℝ (dir (space i) H) p :=
    (dir_smooth hh _).differentiableAt (by simp)
  change fderiv ℝ (fun q j => dir (space j) H q) p (v,0) i = _
  rw [fderiv_pi hd, he, ContinuousLinearMap.pi_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ =>
    map_smul (fderiv ℝ (dir (space i) H) p) (v j) (space j)

theorem equation_eq (hh : ContDiffAt ℝ ∞ H p) :
    equation 0 H p = trilinear H H H p := by
  have diag (j : Idx) : fderiv ℝ (gx H) p (axis j, 0) j = dxx H p j j := by
    rw [dxx_apply hh]
    delta axis
    simp [Pi.single_apply]
  delta equation normalSq traceTerm normalTerm velocity trilinear contraction
  rw [Finset.sum_congr rfl fun j _ => diag j]
  simp only [mul_zero, zero_mul, add_zero, mul_one,
    mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]
  delta dot
  simp only [dxx_apply hh, ← mul_assoc, ← Finset.sum_mul]
  ring

theorem smooth_eqn (hh : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ H q) :
    ContDiffAt ℝ ∞ (equation 0 H) p := by
  have h := hh.self_of_nhds
  have hs (i : Idx) : ContDiffAt ℝ ∞ (fun q => gx H q i) p := dir_smooth h (space i)
  have ht : ContDiffAt ℝ ∞ (ds H) p := dir_smooth h timeDir
  have hd (i j : Idx) : ContDiffAt ℝ ∞ (fun q => dxx H q i j) p :=
    dir_smooth (dir_smooth h _) _
  have he : equation 0 H =ᶠ[𝓝 p] trilinear H H H := hh.mono fun _ hq => equation_eq hq
  apply ContDiffAt.congr_of_eventuallyEq _ he
  delta trilinear contraction dot
  apply ContDiffAt.add
  · apply ContDiffAt.sum
    intro i _
    apply ContDiffAt.sum
    intro j _
    exact (hs i).mul (((hs i).mul (hd j j)).sub ((hs j).mul (hd j i)))
  · exact (contDiffAt_const.mul (ContDiffAt.sum fun i _ => (hs i).mul (hs i))).mul ht

theorem deriv_contraction {g : ℝ → X} {b : ℝ → ℝ} {A : ℝ → Idx → Idx → ℝ}
    {u : X} {c : ℝ} {B : Idx → Idx → ℝ}
    (hg : ∀ i, HasDerivAt (fun t => g t i) (u i) 0)
    (hb : HasDerivAt b c 0) (ha : ∀ i j, HasDerivAt (fun t => A t i j) (B i j) 0) :
    HasDerivAt (fun t => contraction (g t) (g t) (b t) (A t))
      (contraction u (g 0) (b 0) (A 0) + contraction (g 0) u (b 0) (A 0) +
        contraction (g 0) (g 0) c B) 0 := by
  have h₁ := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      (hg i).fun_mul (((hg i).fun_mul (ha j j)).fun_sub ((hg j).fun_mul (ha j i)))
  have h₂ := ((HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (hg i).fun_mul (hg i)).const_mul 2).fun_mul hb
  delta contraction dot
  convert h₁.fun_add h₂ using 1
  simp only [Finset.sum_add_distrib, mul_sub, mul_add, Finset.sum_sub_distrib]
  ring

theorem commute3 (hh : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ H q) (v w z : Point) :
    dir v (dir w (dir z H)) p = dir w (dir z (dir v H)) p := by
  rw [commute (dir_smooth hh.self_of_nhds z) v w]
  have he : dir v (dir z H) =ᶠ[𝓝 p] dir z (dir v H) := hh.mono fun _ h => commute h v z
  exact DFunLike.congr_fun he.fderiv_eq w

theorem dir_equation (hh : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ H q) (v : Point) :
    dir v (equation 0 H) p = linear H (dir v H) p := by
  let γ : ℝ → Point := fun t => p + t • v
  have dγ : HasDerivAt γ v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add p
  have hp : γ 0 = p := by simp [γ]
  have ht : Tendsto γ (𝓝 0) (𝓝 p) := hp ▸ dγ.continuousAt.tendsto
  have d (F : Profile) (hf : ContDiffAt ℝ ∞ F p) :
      HasDerivAt (F ∘ γ) (dir v F p) 0 := by
    have hf' : ContDiffAt ℝ ∞ F (γ 0) := by rwa [hp]
    simpa only [hp, dir] using
      (hf'.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 dγ
  have h := hh.self_of_nhds
  have d₁ (w : Point) :
      HasDerivAt ((dir w H) ∘ γ) (dir w (dir v H) p) 0 := by
    rw [commute h w v]
    exact d _ (dir_smooth h w)
  have d₂ (i j : Idx) : HasDerivAt (fun t => dxx H (γ t) i j) (dxx (dir v H) p i j) 0 := by
    delta dxx
    rw [← commute3 hh v]
    exact d _ (dir_smooth (dir_smooth h _) _)
  have dl := deriv_contraction (g := gx H ∘ γ) (b := ds H ∘ γ)
    (u := gx (dir v H) p) (A := dxx H ∘ γ) (fun i => d₁ (space i)) (d₁ timeDir) d₂
  have eq := (d _ (smooth_eqn hh)).unique (dl.congr_of_eventuallyEq
    ((ht.eventually hh).mono fun t h' => equation_eq h'))
  simp only [Function.comp_apply, hp] at eq
  exact eq

theorem dir_add_smul {v : Point} (hf : DifferentiableAt ℝ F p)
    (hv : DifferentiableAt ℝ V p) (a : ℝ) :
    dir v (F + a • V) p = dir v F p + a * dir v V p := by
  delta dir
  rw [(hf.hasFDerivAt.add (hv.hasFDerivAt.const_smul a)).fderiv]
  rfl

theorem dir2_add_smul {v w : Point} (hf : ContDiffAt ℝ ∞ F p)
    (hv : ContDiffAt ℝ ∞ V p) (a : ℝ) :
    dir v (dir w (F + a • V)) p = dir v (dir w F) p + a * dir v (dir w V) p := by
  have he : dir w (F + a • V) =ᶠ[𝓝 p] dir w F + a • dir w V :=
    ((near_diff hf).and (near_diff hv)).mono fun _ ⟨hf', hv'⟩ => dir_add_smul hf' hv' a
  exact (DFunLike.congr_fun he.fderiv_eq v).trans
    (dir_add_smul ((dir_smooth hf _).differentiableAt (by simp))
      ((dir_smooth hv _).differentiableAt (by simp)) a)

/-- The derivative in the frozen kernel test is the explicit linearized operator. -/
theorem deriv_equation (hh : ContDiffAt ℝ ∞ H p) (hv : ContDiffAt ℝ ∞ V p) :
    deriv (fun t : ℝ => equation 0 (H + t • V) p) 0 = linear H V p := by
  have d (w : Point) :
      HasDerivAt (fun t : ℝ => dir w (H + t • V) p) (dir w V p) 0 := by
    have de := ((hasDerivAt_id' (0 : ℝ)).mul_const (dir w V p)).const_add (dir w H p)
    rw [one_mul] at de
    exact de.congr_of_eventuallyEq (Eventually.of_forall fun t =>
      dir_add_smul (hh.differentiableAt (by simp)) (hv.differentiableAt (by simp)) t)
  have dd (i j : Idx) :
      HasDerivAt (fun t : ℝ => dxx (H + t • V) p i j) (dxx V p i j) 0 := by
    have de := ((hasDerivAt_id' (0 : ℝ)).mul_const (dxx V p i j)).const_add (dxx H p i j)
    rw [one_mul] at de
    exact de.congr_of_eventuallyEq (Eventually.of_forall fun t => dir2_add_smul hh hv t)
  have dl := deriv_contraction (g := fun t : ℝ => gx (H + t • V) p)
    (b := fun t : ℝ => ds (H + t • V) p) (u := gx V p)
    (A := fun t : ℝ => dxx (H + t • V) p) (fun i => d (space i)) (d timeDir) dd
  simp only [zero_smul, add_zero] at dl
  exact (dl.congr_of_eventuallyEq (Eventually.of_forall fun t =>
    equation_eq (hh.add (hv.const_smul t)))).deriv

theorem regular_near (hh : ContDiffOn ℝ ∞ H {0}ᶜ) (hp : p ≠ 0) :
    ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ H q := by
  have ho : IsOpen ({0}ᶜ : Set Point) := isOpen_compl_singleton
  filter_upwards [ho.mem_nhds hp] with q hq
  exact hh.contDiffAt (ho.mem_nhds hq)

/-- Every spatial or time translation solves the same moving-level
linearization in the interior, without requiring that it be signed. -/
theorem translation {v : Point} (hh : ContDiffOn ℝ ∞ H {0}ᶜ) (he : Solves 0 H)
    (hp : p ≠ 0) (hs : 0 < p.2) (hz : H p = 0) (hr : 0 < dot (gx H p) (gx H p)) :
    dot (gx H p) (gx H p) * linear H (dir v H) p =
      dir v H p * dir (gx H p,0) (equation 0 H) p := by
  have h := regular_near hh hp
  let Q := dot (gx H p) (gx H p)
  let n : Point := Q⁻¹ • (gx H p, (0 : ℝ))
  have hn : dir n H p = 1 := by
    rw [dir, map_smul, smul_eq_mul, fderiv_dot]
    exact inv_mul_cancel₀ hr.ne'
  have ht : dir (v - dir v H p • n) H p = 0 := by
    rw [dir, map_sub, map_smul, smul_eq_mul]
    change _ - _ * dir n H p = _
    rw [hn, mul_one, dir, sub_self]
  have hm : ∀ᶠ q in 𝓝 p, H q = 0 → equation 0 H q ≤ equation 0 H p := by
    filter_upwards [continuousAt_snd.eventually (lt_mem_nhds hs),
      isOpen_compl_singleton.mem_nhds hp] with q hqs hq
    intro hqz
    rw [he q (le_of_lt hqs) hq hqz, he p hs.le hp hz]
  have hd := tangent_frechet h.self_of_nhds hz hn ((smooth_eqn h).differentiableAt (by simp))
    hm ht
  rw [dir, map_sub, map_smul, smul_eq_mul] at hd
  dsimp only [n] at hd
  rw [map_smul, smul_eq_mul] at hd
  rw [← dir_equation h, dir, dir]
  change Q * _ = _
  have hq : Q ≠ 0 := hr.ne'
  rw [sub_eq_zero.mp hd]
  field_simp
  rfl

end Submission.Lib.CliffordJacobi
