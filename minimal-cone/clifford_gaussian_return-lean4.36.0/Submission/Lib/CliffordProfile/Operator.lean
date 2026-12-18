import ChallengeDeps

/-!
# The reduced minimal hypersurface equation

Put `l = 1/(k-1)` and `s = l |Z|²`. A defining function of the form
`B(X,Z) = H(X,s)` has a minimality operator depending only on a two-jet in
six fixed variables. No division by the orbit radius occurs in the formula.
At `l = 0` the equation on the slice `s = 1` is the Gaussian equation
when H is homogeneous of degree one for the weights (1,2).
-/
open CliffordGaussianReturn Filter Set
open scoped ContDiff Topology ENNReal

set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordProfile

abbrev Profile := X × ℝ → ℝ

def scale (k : ℕ) : ℝ := ((k : ℝ) - 1)⁻¹

theorem scale_pos {k : ℕ} (hk : 2 ≤ k) : 0 < scale k :=
  inv_pos.mpr (sub_pos.mpr (by exact_mod_cast show 1 < k by omega))

theorem scale_mul {k : ℕ} (hk : 2 ≤ k) : scale k * (k - 1 : ℝ) = 1 :=
  inv_mul_cancel₀ (sub_pos.mpr (by exact_mod_cast show 1 < k by omega)).ne'

def orbit {k : ℕ} (l : ℝ) (u : W k) : X × ℝ :=
  (partX u, l * dot (partZ u) (partZ u))

def coneFn (k : ℕ) (H : Profile) : W k → ℝ := H ∘ orbit (scale k)
def slice (H : Profile) (x : X) := H (x,1)

def gx (H : Profile) (p : X × ℝ) : X :=
  fun i => fderiv ℝ H p (axis i, 0)

def ds (H : Profile) (p : X × ℝ) : ℝ :=
  fderiv ℝ H p (0,1)

def normalSq (l : ℝ) (H : Profile) (p : X × ℝ) :=
  dot (gx H p) (gx H p) + 4 * l * p.2 * ds H p ^ 2

def velocity (l : ℝ) (H : Profile) (p : X × ℝ) :=
  (gx H p, 4 * l * p.2 * ds H p)

def traceTerm (l : ℝ) (H : Profile) (p : X × ℝ) :=
  (∑ i, fderiv ℝ (gx H) p (axis i, 0) i) +
    (2 * (1+l) * ds H p + 4 * l * p.2 * fderiv ℝ (ds H) p (0,1))

def normalTerm (l : ℝ) (H : Profile) (p : X × ℝ) :=
  dot (gx H p) (fderiv ℝ (gx H) p (velocity l H p)) +
    4 * l * p.2 * ds H p *
      (fderiv ℝ (ds H) p (velocity l H p) + 2 * l * ds H p ^ 2)

def equation (l : ℝ) (H : Profile) (p : X × ℝ) :=
  normalSq l H p * traceTerm l H p - normalTerm l H p

section Dot
variable {ι : Type} [Fintype ι]

theorem dot_def (x y : E ι) : dot x y = ∑ i, x i * y i := rfl

theorem dot_left (x y : E ι) (a : ℝ) : dot (a • x) y = a * dot x y := by
  simp [dot_def, Finset.mul_sum, mul_assoc]

theorem dot_right (x y : E ι) (a : ℝ) : dot x (a • y) = a * dot x y := by
  simp [dot_def, Finset.mul_sum, mul_left_comm]

theorem dot_nonneg (x : E ι) : 0 ≤ dot x x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

theorem dot_eq_zero (x : E ι) : dot x x = 0 ↔ x = 0 := by
  rw [dot_def, Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (x i))]
  simp [funext_iff]

theorem dot_of_axis [DecidableEq ι] (x : E ι) (i : ι) : dot x (axis i) = x i := by
  change ∑ j, x j * (Pi.single i (1 : ℝ) : E ι) j = x i
  simp [Pi.single_apply]

end Dot

variable {k : ℕ} {l : ℝ} {H : Profile} {u : W k}

theorem dot_sum (u v : W k) :
    dot u v = dot (partX u) (partX v) + dot (partZ u) (partZ v) :=
  Fintype.sum_sum_type _

def px (k : ℕ) : W k →L[ℝ] X := ContinuousLinearMap.pi fun i =>
  ContinuousLinearMap.proj (.inl i)
def pz (k : ℕ) : W k →L[ℝ] E (Fin k) := ContinuousLinearMap.pi fun i =>
  ContinuousLinearMap.proj (.inr i)

theorem orbit_smooth (k : ℕ) (l : ℝ) :
    ContDiff ℝ ∞ (orbit (k := k) l) := by
  change ContDiff ℝ ∞ (fun u : W k => (px k u, l * ∑ i, u (.inr i) * u (.inr i)))
  fun_prop

theorem orbit_deriv (l : ℝ) (u v : W k) :
    fderiv ℝ (orbit l) u v =
      (partX v, 2 * l * dot (partZ u) (partZ v)) := by
  have d (j : Fin k) := hasFDerivAt_apply (𝕜 := ℝ) (Sum.inr j) u
  have d' := (px k).hasFDerivAt (x := u) |>.prodMk
    ((HasFDerivAt.fun_sum (u := Finset.univ)
      (fun j _ => (d j).fun_mul (d j))).const_mul l)
  rw [show fderiv ℝ (orbit l) u = _ from d'.fderiv]
  refine Prod.ext rfl ?_
  rw [show dot (partZ u) (partZ v) = ∑ j : Fin k, u (.inr j) * v (.inr j) from rfl]
  simp only [ContinuousLinearMap.prod_apply, smul_apply, sum_apply, add_apply, smul_eq_mul, ContinuousLinearMap.proj_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem orbit_deriv_left (l : ℝ) (u : W k) (i : Fin 5) :
    fderiv ℝ (orbit l) u (axis (.inl i)) = (axis i, 0) := by
  rw [orbit_deriv]
  have hx : partX (axis (.inl i) : W k) = axis i := by
    funext j
    change (Pi.single (.inl i) 1 : W k) (Sum.inl j : Fin 5 ⊕ Fin k) = (Pi.single i 1 : X) j
    simp [Pi.single_apply]
  have hz : partZ (axis (.inl i) : W k) = 0 := by
    funext j
    change (Pi.single (.inl i) 1 : W k) (Sum.inr j : Fin 5 ⊕ Fin k) = 0
    simp
  rw [hx, hz, show dot (partZ u) 0 = 0 by simp [dot_def], mul_zero]

theorem orbit_deriv_right (l : ℝ) (u : W k) (j : Fin k) :
    fderiv ℝ (orbit l) u (axis (.inr j)) = (2 * l * partZ u j) • ((0,1) : X × ℝ) := by
  rw [orbit_deriv]
  have hx : partX (axis (.inr j) : W k) = 0 := by
    funext i
    change (Pi.single (.inr j) 1 : W k) (Sum.inl i : Fin 5 ⊕ Fin k) = 0
    simp
  have hz : partZ (axis (.inr j) : W k) = axis j := by
    funext i
    change (Pi.single (.inr j) 1 : W k) (Sum.inr i : Fin 5 ⊕ Fin k) = (Pi.single j 1 : E (Fin k)) i
    simp [Pi.single_apply]
  rw [hx, hz, dot_of_axis, Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]


theorem grad_x (hH : DifferentiableAt ℝ H (orbit l u)) :
    partX (grad (H ∘ orbit l) u) = gx H (orbit l u) := by
  funext i
  change fderiv ℝ (H ∘ orbit l) u (axis (.inl i)) = _
  rw [fderiv_comp u hH ((orbit_smooth k l).differentiable (by simp) u),
    ContinuousLinearMap.comp_apply, orbit_deriv_left]
  rfl

theorem grad_z (hH : DifferentiableAt ℝ H (orbit l u)) :
    partZ (grad (H ∘ orbit l) u) = (2 * l * ds H (orbit l u)) • partZ u := by
  funext j
  change fderiv ℝ (H ∘ orbit l) u (axis (.inr j)) = _
  rw [fderiv_comp u hH ((orbit_smooth k l).differentiable (by simp) u),
    ContinuousLinearMap.comp_apply, orbit_deriv_right, map_smul, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul]
  delta ds
  ring

theorem normalSq_eq (hH : DifferentiableAt ℝ H (orbit l u)) :
    dot (grad (H ∘ orbit l) u) (grad (H ∘ orbit l) u) = normalSq l H (orbit l u) := by
  rw [dot_sum, grad_x hH, grad_z hH, dot_left, dot_right]
  delta normalSq
  rw [show (orbit l u).2 = l * dot (partZ u) (partZ u) from rfl]
  ring

theorem velocity_eq (hH : DifferentiableAt ℝ H (orbit l u)) :
    fderiv ℝ (orbit l) u (grad (H ∘ orbit l) u) = velocity l H (orbit l u) := by
  rw [orbit_deriv, grad_x hH, grad_z hH, dot_right]
  refine Prod.ext rfl ?_
  change 2 * l * (2 * l * ds H (orbit l u) * dot (partZ u) (partZ u)) =
    4 * l * (l * dot (partZ u) (partZ u)) * ds H (orbit l u)
  ring

theorem deriv_smooth {V U : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {f : V → U} {x : V}
    (hf : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (fderiv ℝ f) x :=
  hf.fderiv_right (by simp)

theorem grad_diff {ι : Type} [Fintype ι] [DecidableEq ι] {f : E ι → ℝ} {x : E ι}
    (hf : ContDiffAt ℝ ∞ f x) : DifferentiableAt ℝ (grad f) x := by
  have h : ContDiffAt ℝ ∞ (grad f) x := contDiffAt_pi.mpr fun i =>
    (deriv_smooth hf).clm_apply (contDiffAt_const (c := axis i))
  exact h.differentiableAt (by simp)

theorem gx_diff {p : X × ℝ} (hH : ContDiffAt ℝ ∞ H p) :
    DifferentiableAt ℝ (gx H) p := by
  have h : ContDiffAt ℝ ∞ (gx H) p := contDiffAt_pi.mpr fun i =>
    (deriv_smooth hH).clm_apply (contDiffAt_const (c := (axis i,0)))
  exact h.differentiableAt (by simp)

theorem ds_diff {p : X × ℝ} (hH : ContDiffAt ℝ ∞ H p) :
    DifferentiableAt ℝ (ds H) p :=
  ((deriv_smooth hH).clm_apply (contDiffAt_const (c := ((0,1) : X × ℝ)))).differentiableAt
    (by simp)

theorem near_diff {V U : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {f : V → U} {x : V}
    (hf : ContDiffAt ℝ ∞ f x) : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
  ((hf.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).eventually (by simp)).mono fun _ h =>
    h.differentiableAt (by simp)

theorem hess_x (hH : ContDiffAt ℝ ∞ H (orbit l u)) (v : W k) :
    partX (fderiv ℝ (grad (H ∘ orbit l)) u v) =
      fderiv ℝ (gx H) (orbit l u) (fderiv ℝ (orbit l) u v) := by
  have he : (px k) ∘ grad (H ∘ orbit l) =ᶠ[𝓝 u] gx H ∘ orbit l :=
    (((orbit_smooth k l).continuous.tendsto u).eventually (near_diff hH)).mono
      fun _ h => grad_x h
  have he' := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (px k).differentiableAt
    (grad_diff (hH.comp u (orbit_smooth k l).contDiffAt)), (px k).fderiv,
    fderiv_comp _ (gx_diff hH) ((orbit_smooth k l).differentiable (by simp) u)] at he'
  exact DFunLike.congr_fun he' v

theorem hess_z (hH : ContDiffAt ℝ ∞ H (orbit l u)) (v : W k) :
    partZ (fderiv ℝ (grad (H ∘ orbit l)) u v) =
      (2 * l * ds H (orbit l u)) • partZ v +
      (2 * l * fderiv ℝ (ds H) (orbit l u) (fderiv ℝ (orbit l) u v)) • partZ u := by
  have he : (pz k) ∘ grad (H ∘ orbit l) =ᶠ[𝓝 u]
      (fun w : W k => 2 * l * (ds H ∘ orbit l) w) • (pz k : W k → E (Fin k)) :=
    (((orbit_smooth k l).continuous.tendsto u).eventually (near_diff hH)).mono
      fun _ h => grad_z h
  have he' := he.fderiv_eq (𝕜 := ℝ)
  have hd := ((ds_diff hH).hasFDerivAt.comp u
    ((orbit_smooth k l).differentiable (by simp) u).hasFDerivAt).const_mul (2 * l)
  rw [fderiv_comp _ (pz k).differentiableAt
    (grad_diff (hH.comp u (orbit_smooth k l).contDiffAt)), (pz k).fderiv,
    (hd.smul (pz k).hasFDerivAt).fderiv] at he'
  exact DFunLike.congr_fun he' v


theorem dot_add_right {ι : Type} [Fintype ι] (x y z : E ι) :
    dot x (y + z) = dot x y + dot x z := by
  simp [dot_def, mul_add, Finset.sum_add_distrib]

theorem normalTerm_eq (hH : ContDiffAt ℝ ∞ H (orbit l u)) :
    dot (grad (H ∘ orbit l) u)
      (fderiv ℝ (grad (H ∘ orbit l)) u (grad (H ∘ orbit l) u)) =
      normalTerm l H (orbit l u) := by
  have hd := hH.differentiableAt (by simp)
  rw [dot_sum, hess_x hH, hess_z hH, velocity_eq hd, grad_x hd, grad_z hd,
    dot_left, dot_add_right, dot_right, dot_right, dot_right]
  delta normalTerm
  rw [show (orbit l u).2 = l * dot (partZ u) (partZ u) from rfl]
  ring

theorem traceTerm_eq (hkl : l * ((k : ℝ) - 1) = 1)
    (hH : ContDiffAt ℝ ∞ H (orbit l u)) :
    (∑ i, fderiv ℝ (grad (H ∘ orbit l)) u (axis i) i) = traceTerm l H (orbit l u) := by
  rw [Fintype.sum_sum_type]
  apply congrArg₂ (· + ·)
  · exact Finset.sum_congr rfl fun i _ => by
      change partX (fderiv ℝ (grad (H ∘ orbit l)) u (axis (.inl i))) i =
        fderiv ℝ (gx H) (orbit l u) (axis i,0) i
      rw [hess_x hH, orbit_deriv_left]
  · have hz (j : Fin k) :
        fderiv ℝ (grad (H ∘ orbit l)) u (axis (.inr j)) (.inr j) =
        2 * l * ds H (orbit l u) +
        (4 * l * l * fderiv ℝ (ds H) (orbit l u) (0,1)) * (partZ u j * partZ u j) := by
      change partZ (fderiv ℝ (grad (H ∘ orbit l)) u (axis (.inr j))) j = _
      rw [hess_z hH, orbit_deriv_right, map_smul, Pi.add_apply, Pi.smul_apply,
        Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      rw [show partZ (axis (.inr j) : W k) j = 1 from Pi.single_eq_same _ _]
      ring
    rw [Finset.sum_congr rfl fun j _ => hz j]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    change _ = 2 * (1 + l) * ds H (orbit l u) +
      4 * l * (l * ∑ i, partZ u i * partZ u i) * fderiv ℝ (ds H) (orbit l u) (0,1)
    linear_combination 2 * ds H (orbit l u) * hkl

/-- This identity includes the collapsed orbit Z = 0. -/
theorem cone_curvature (hk : 2 ≤ k) (hH : ContDiffAt ℝ ∞ H (orbit (scale k) u)) :
    curvature (coneFn k H) u = equation (scale k) H (orbit (scale k) u) := by
  delta curvature coneFn equation
  dsimp only
  rw [normalSq_eq (hH.differentiableAt (by simp)), traceTerm_eq (scale_mul hk) hH,
    normalTerm_eq hH]


/-- Homogeneity for the coordinate s = |Z|² / (k-1). -/
def Weighted (H : Profile) : Prop :=
  ∀ x s, 0 ≤ s → ∀ a : ℝ, 0 < a → H (a • x, a^2 * s) = a * H (x,s)

theorem fderiv_dot (H : Profile) (p : X × ℝ) (v : X) :
    fderiv ℝ H p (v,0) = dot v (gx H p) := by
  have he : (v,(0 : ℝ)) = ∑ i, v i • (axis i, (0 : ℝ)) := by
    delta axis
    apply Prod.ext
    · ext j
      simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    · simp [Prod.snd_sum]
  rw [he, map_sum]
  exact Finset.sum_congr rfl fun i _ => map_smul (fderiv ℝ H p) (v i) (axis i,0)

theorem euler {x : X} {s : ℝ} (hh : Weighted H) (hs : 0 ≤ s)
    (hd : DifferentiableAt ℝ H (x,s)) :
    dot x (gx H (x,s)) + 2 * s * ds H (x,s) = H (x,s) := by
  have d := hasDerivAt_id' (1 : ℝ)
  have dc : HasDerivAt (fun a : ℝ => (a • x, a^2 * s)) (x,2*s) 1 := by
    simpa using (d.smul_const x).prodMk ((d.pow 2).mul_const s)
  have he : HasFDerivAt H (fderiv ℝ H (x,s)) ((1 : ℝ) • x, (1 : ℝ)^2 * s) := by
    simpa using hd.hasFDerivAt
  have de : HasDerivAt (fun a : ℝ => a * H (x,s)) (fderiv ℝ H (x,s) (x,2*s)) 1 :=
    (he.comp_hasDerivAt 1 dc).congr_of_eventuallyEq
      ((lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)).mono fun a ha => (hh x s hs a ha).symm)
  have h := de.unique (d.mul_const (H (x,s)))
  rw [show (x,2*s) = (x,(0 : ℝ)) + (2*s) • ((0,1) : X × ℝ) by simp [Prod.smul_mk],
    map_add, map_smul, fderiv_dot, smul_eq_mul, one_mul] at h
  exact h

theorem slice_grad {x : X} (hd : DifferentiableAt ℝ H (x,1)) :
    grad (slice H) x = gx H (x,1) := by
  have hc := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (1 : ℝ) x)
  funext i
  change fderiv ℝ (H ∘ fun y => (id y, (1 : ℝ))) x (axis i) = _
  rw [(hd.hasFDerivAt.comp x hc).fderiv]
  rfl

theorem slice_hess {x : X} (hd : ContDiffAt ℝ ∞ H (x,1)) (v : X) :
    fderiv ℝ (grad (slice H)) x v = fderiv ℝ (gx H) (x,1) (v,0) := by
  have hc := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (1 : ℝ) x)
  have he : grad (slice H) =ᶠ[𝓝 x] gx H ∘ fun y => (id y, (1 : ℝ)) :=
    (hc.continuousAt.tendsto.eventually (near_diff hd)).mono fun _ h => slice_grad h
  rw [he.fderiv_eq, ((gx_diff hd).hasFDerivAt.comp x hc).fderiv]
  rfl

/-- At parameter zero the reduced equation has the centered Gaussian drift. -/
theorem gaussian_curvature {x : X} (hh : Weighted H) (hd : ContDiffAt ℝ ∞ H (x,1))
    (hz : slice H x = 0) :
    equation 0 H (x,1) = curvature (slice H) x -
      dot (grad (slice H) x) (grad (slice H) x) * dot x (grad (slice H) x) := by
  have he := euler hh zero_le_one (hd.differentiableAt (by simp))
  change H (x,1) = 0 at hz
  rw [hz, mul_one] at he
  delta curvature equation normalSq traceTerm normalTerm velocity axis
  simp only [slice_grad (hd.differentiableAt (by simp)), slice_hess hd, zero_mul, mul_zero,
    add_zero, mul_one]
  linear_combination dot (gx H (x,1)) (gx H (x,1)) * he

end Submission.Lib.CliffordProfile

