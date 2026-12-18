import Submission.Lib.CliffordJacobi.Global

/-! # A necessary loss of graphicality on every nonflat Gaussian slice -/

open CliffordGaussianReturn Submission.Lib.CliffordProfile Submission.Lib.CliffordReturn
open Set Filter Metric
open scoped Topology ContDiff
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordJacobi
variable {H : Profile}

theorem center_zero (h : Variation H) : H (0,1) = 0 := by
  have ho := h.2.2.2 0 1 zero_le_one
  have hz : swap 0 = 0 := by delta swap; ext i; fin_cases i <;> simp
  rw [hz] at ho
  linarith

theorem center_horizontal (h : Variation H) (x : X) (hx : x 4 = 0) :
    dir (x,0) H (0,1) = 0 := by
  have h₀ := (regular_near h.1 (p := (0,1)) (by simp)).self_of_nhds
  let γ := fun t : ℝ => (t • x, (1 : ℝ))
  have hd : HasDerivAt γ (x, (0 : ℝ)) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const x).prodMk
      (hasDerivAt_const (0 : ℝ) (1 : ℝ))
  have hγ : γ 0 = (0,1) := by simp [γ]
  have hd' := (show DifferentiableAt ℝ H (γ 0) by
    rw [hγ]; exact h₀.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hd
  have he : (fun t : ℝ => (H ∘ γ) (-t)) = H ∘ γ := by
    ext t
    apply h.2.2.1 _ _ 1 zero_le_one
    delta sameBlocks
    simp [hx]
  have hdn := hd'.comp_of_eq (0 : ℝ) (hasDerivAt_id' (0 : ℝ)).neg (by simp)
  change HasDerivAt (fun t : ℝ => (H ∘ γ) (-t)) _ 0 at hdn
  rw [he] at hdn
  have ee := hd'.unique hdn
  rw [hγ] at ee
  delta dir
  linarith

theorem center_dir (h : Variation H) (x : X) :
    dir (x,0) H (0,1) = x 4 * dir (space 4) H (0,1) := by
  have he := center_horizontal h (x - x 4 • axis 4) (by delta axis; simp)
  rw [show (x - x 4 • axis 4, (0 : ℝ)) = ((x,0) : Point) - x 4 • space 4 by
    refine Prod.ext rfl ?_; change (0 : ℝ) = 0 - x 4 * 0; ring, dir, map_sub, map_smul,
    smul_eq_mul, sub_eq_zero] at he
  exact he

theorem center_limit (h : Variation H) (x : X) {c : ℝ}
    (hc : ∀ t : ℝ, 1 ≤ t → H (x,t) = c) :
    x 4 * dir (space 4) H (0,1) = c := by
  rw [← center_dir h]
  let γ := fun t : ℝ => (t • x, (1 : ℝ))
  have hd : HasDerivAt γ (x, (0 : ℝ)) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const x).prodMk
      (hasDerivAt_const (0 : ℝ) (1 : ℝ))
  have hγ : γ 0 = (0,1) := by simp [γ]
  have hd' := (show DifferentiableAt ℝ H (γ 0) by
    rw [hγ]
    exact (regular_near h.1 (p := (0,1)) (by simp)).self_of_nhds.differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt 0 hd
  have he : (H ∘ γ) =ᶠ[𝓝[>] 0] fun t => t*c := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (gt_mem_nhds (show (0 : ℝ) < 1 by simp))] with t ht ht'
    have ht₀ : 0 < t := ht
    have ht₁ : t < 1 := ht'
    have hb : 1 ≤ (t^2)⁻¹ := one_le_inv₀ (sq_pos_of_pos ht₀) |>.mpr (by nlinarith)
    have e := h.2.1 x (t^2)⁻¹ (zero_le_one.trans hb) t ht₀
    rwa [mul_inv_cancel₀ (sq_pos_of_pos ht₀).ne', hc _ hb] at e
  have hz : (H ∘ γ) 0 = 0*c := by simp [hγ,center_zero h]
  have heq := (((hasDerivAt_id' (0 : ℝ)).mul_const c).hasDerivWithinAt.congr_of_eventuallyEq
    he hz).derivWithin (uniqueDiffWithinAt_Ioi 0)
  rw [hd'.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 0), one_mul, hγ] at heq
  exact heq

theorem norm_sq_le (x : X) : ‖x‖ ^ 2 ≤ dot x x := by
  rw [← Real.sqrt_le_sqrt_iff (dot_nonneg x), Real.sqrt_sq (norm_nonneg x),
    pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  rw [← Real.sqrt_sq (norm_nonneg (x i)), Real.sqrt_le_sqrt_iff (dot_nonneg x),
    Real.norm_eq_abs, sq_abs, sq]
  exact Finset.single_le_sum (f := fun j => x j * x j)
    (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)

def barrier (x : X) (C : ℝ) (p : Point) := p.2 - C * dot (p.1 - x) (p.1 - x)

theorem barrier_time (x : X) (C : ℝ) (p : Point) : dir timeDir (barrier x C) p = 1 := by
  let f := fun y : X => C * dot (y - x) (y - x)
  have h : DifferentiableAt ℝ f p.1 := by dsimp [f]; delta dot; fun_prop
  have hd := (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).sub
    (h.hasFDerivAt.comp p hasFDerivAt_fst)
  change fderiv ℝ (Prod.snd - f ∘ Prod.fst) p timeDir = 1
  rw [hd.fderiv]
  simp [timeDir]

/-- If the time vector is tangent everywhere then the zero set persists
at each fixed spatial point. A quadratic penalty keeps the maximum in the
interior of a compact cylinder. -/
theorem persists (hh : ContDiffOn ℝ ∞ H {0}ᶜ) (hr : Regular H)
    (ht : ∀ q : Point, 0 < q.2 → H q = 0 → ds H q = 0)
    {x : X} (hx : H (x,1) = 0) (T : ℝ) (hT : 1 ≤ T) : H (x,T) = 0 := by
  by_contra hn
  have ht₀ : 0 < T := zero_lt_one.trans_le hT
  have hc := (regular_near hh (p := (x,T)) (by simp [ht₀.ne'])).self_of_nhds.continuousAt
  have hn' : ∀ᶠ y in 𝓝 x, H (y,T) ≠ 0 :=
    (continuousAt_id.prodMk_nhds continuousAt_const).eventually (hc.eventually_ne hn)
  obtain ⟨δ,hδ,hb⟩ := nhds_basis_closedBall.eventually_iff.mp hn'
  let C := T / δ ^ 2
  have hC : 0 < C := div_pos ht₀ (sq_pos_of_pos hδ)
  let S := closedBall x δ ×ˢ Icc (1/2 : ℝ) T
  have hS : IsCompact S := (isCompact_closedBall x δ).prod isCompact_Icc
  have hs (q : Point) (hq : q ∈ S) : 0 < q.2 :=
    lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hq.2.1
  have hsc := hh.continuousOn.mono (show S ⊆ {0}ᶜ from fun q hq => point_ne (hs q hq))
  have hk : IsCompact {q | q ∈ S ∧ H q = 0} :=
    hS.of_isClosed_subset (hS.isClosed.isClosed_eq hsc continuousOn_const) fun _ h => h.1
  have hf : Differentiable ℝ (barrier x C) := by delta barrier dot; fun_prop
  have hx' : (x,1) ∈ {q | q ∈ S ∧ H q = 0} :=
    ⟨⟨mem_closedBall_self hδ.le, by norm_num, hT⟩,hx⟩
  obtain ⟨q,⟨hq,hz⟩,hm⟩ := hk.exists_isMaxOn ⟨_,hx'⟩ hf.continuous.continuousOn
  have hmax : 1 ≤ q.2 - C * dot (q.1 - x) (q.1 - x) := by
    have h₁ : barrier x C (x,1) ≤ barrier x C q := hm hx'
    simpa [barrier, dot_def] using h₁
  have hqt : q.2 < T := lt_of_le_of_ne hq.2.2 (fun e =>
    hb hq.1 (show H (q.1,T) = 0 by rw [← e]; exact hz))
  have hqt' : 1/2 < q.2 := by
    linarith [mul_nonneg hC.le (dot_nonneg (q.1 - x))]
  have hqx : dist q.1 x < δ := by
    rw [dist_eq_norm]
    by_contra! hle
    have he : C * δ ^ 2 = T := div_mul_cancel₀ T (sq_pos_of_pos hδ).ne'
    have hb' := (sq_le_sq₀ hδ.le (norm_nonneg _)).mpr hle
    linarith [mul_le_mul_of_nonneg_left (hb'.trans (norm_sq_le _)) hC.le]
  have hm' : ∀ᶠ y in 𝓝 q, H y = 0 → barrier x C y ≤ barrier x C q := by
    have hN : S ∈ 𝓝 q := prod_mem_nhds (closedBall_mem_nhds_of_mem hqx)
      (Icc_mem_nhds hqt' hqt)
    filter_upwards [hN] with y hy using fun h => hm ⟨hy,h⟩
  have hne := point_ne (hs q hq)
  have hQ := hr q (hs q hq).le hne hz
  have hdir : dir ((Q H q)⁻¹ • (gx H q, (0 : ℝ))) H q = 1 := by
    rw [dir, map_smul, smul_eq_mul, fderiv_dot]
    exact inv_mul_cancel₀ hQ.ne'
  have hzero : dir timeDir H q = 0 := ht q (hs q hq) hz
  have hcontra := tangent_frechet (regular_near hh hne).self_of_nhds hz hdir (hf q) hm' hzero
  rw [barrier_time] at hcontra
  exact one_ne_zero hcontra

theorem axial_nonzero (h : Admissible H) :
    dir (space 4) H (0,1) ≠ 0 := by
  have hv : Variation H := ⟨h.smooth,h.homog,h.blocks,h.odd⟩
  have hr := h.regular (0,1) zero_le_one (by simp) (center_zero hv)
  intro hz
  have hv₀ : gx H (0,1) = 0 := by
    funext i
    change dir (axis i, 0) H (0,1) = 0
    rw [center_dir hv, hz, mul_zero]
  exact hr.ne' ((dot_eq_zero _).mpr hv₀)

theorem time_nontrivial (h : Admissible H) :
    ∃ p : Point, 0 < p.2 ∧ H p = 0 ∧ ds H p ≠ 0 := by
  by_contra! he
  obtain ⟨x,hx,hn⟩ := h.nonflat
  have hv : Variation H := ⟨h.smooth,h.homog,h.blocks,h.odd⟩
  have h₀ := center_limit hv x (persists h.smooth h.regular he hx)
  exact mul_ne_zero hn (axial_nonzero h) h₀

/-- For every fixed direction a nonflat signed solution has a tangent
parallel to that direction on the affine slice. No radial transversality
or nondegeneracy assumption is used. -/
theorem tangent_direction (h : Admissible H) (he : Solves 0 H) (v : X) :
    ∃ x : X, slice H x = 0 ∧ fderiv ℝ (slice H) x v = 0 := by
  obtain ⟨p, hs, hz, hn⟩ := time_nontrivial h
  obtain ⟨q, hq, hqz, hd⟩ := obstruction h.smooth h.homog h.regular he h.smooth h.homog
    (trans_kernel h.smooth h.regular he timeDir) hs hz hn v
  let a := (Real.sqrt q.2)⁻¹
  have ha := inv_pos.mpr (Real.sqrt_pos.mpr hq)
  let x := a • q.1
  have hq' : a^2 * q.2 = 1 := by
    dsimp only [a]
    rw [inv_pow, Real.sq_sqrt hq.le,inv_mul_cancel₀ hq.ne']
  have hx : rescale a q = (x,1) := Prod.ext rfl hq'
  have hz' := h.homog q.1 q.2 hq.le a ha
  rw [show a^2 * q.2 = 1 from hq', hqz,mul_zero] at hz'
  have hd' := rescale_space h.smooth h.homog hq ha v
  rw [hx,hd] at hd'
  refine ⟨x, hz', ?_⟩
  have h₁ := (regular_near h.smooth (p := (x,1)) (by simp)).self_of_nhds
  have d : HasFDerivAt (fun y : X => (y,(1 : ℝ))) _ x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x)
  exact (DFunLike.congr_fun (((h₁.differentiableAt (by simp)).hasFDerivAt.comp x d).fderiv) v
    ).trans hd'

end Submission.Lib.CliffordJacobi
