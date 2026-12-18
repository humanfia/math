import Submission.Obl.Clifford__stripRegularity.Bootstrap

/-! The symbol for level graphs. The unknown displacement has derivative −1
on the chosen axis. Add a multiple of the second derivative on that axis. -/
open Filter Set Metric CliffordGaussianReturn
open scoped ContDiff Topology
open Submission.Lib.CliffordElliptic Submission.Lib.CliffordProfile
noncomputable section
namespace Submission.Obl.Clifford__stripRegularity
namespace Graph
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {x : E ι} {u H : E ι → ℝ}

theorem axes (v : E ι) : ∑ i, v i • axis i = v := by
  ext i
  simp [Finset.sum_apply,axis,Pi.single_apply]

def tan (d : Dual (E ι)) (i j : ι) :=
  d (axis i) • axis j - d (axis j) • axis i

def ev (v : E ι) : Symb (E ι) :=
  (ContinuousLinearMap.apply ℝ ℝ v).comp (ContinuousLinearMap.apply ℝ (Dual (E ι)) v)

def sym (r : ι) (d : Dual (E ι)) : Symb (E ι) :=
  (∑ i, ∑ j, ev (tan d i j)) + (∑ i, d (axis i)^2) • ev (axis r)

theorem sym_apply (r : ι) (d : Dual (E ι)) (b : Hess (E ι)) :
    sym r d b = (∑ i, ∑ j, b (tan d i j) (tan d i j)) +
      (∑ i, d (axis i)^2) * b (axis r) (axis r) := by
  simp [sym,ev]

theorem smooth (r : ι) : ContDiff ℝ ∞ (sym (ι := ι) r) := by
  apply contDiff_iff_contDiffAt.mpr
  intro d
  apply clm_cd
  intro b
  simp only [sym_apply,tan]
  fun_prop

theorem psd_sum (b : Hess (E ι)) (hp : ∀ w, 0 ≤ b w w) (v : E ι) (hv : ‖v‖ = 1) :
    b v v ≤ (Fintype.card ι:ℝ) * ∑ i, b (axis i) (axis i) := by
  let w := fun i => v i • axis i
  have hw : ∑ i, w i = v := axes v
  have hh (i j) : b (w i) (w j) + b (w j) (w i) ≤ b (axis i) (axis i) + b (axis j) (axis j) := by
    have h (i) : b (w i) (w i) ≤ b (axis i) (axis i) := by
      have hi : |v i| ≤ 1 := (norm_le_pi_norm v i).trans_eq hv
      have h2 : v i ^ 2 ≤ 1 := by nlinarith [abs_le.mp hi]
      simpa [w,sq,mul_assoc] using mul_le_mul_of_nonneg_right h2 (hp (axis i))
    have h' := hp (w i - w j)
    simp only [map_sub,_root_.sub_apply] at h'
    linarith [h i,h j]
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => hh i j
  simp only [Finset.sum_add_distrib,← map_sum,← _root_.sum_apply,hw,
    Finset.sum_const,Finset.card_univ] at h
  simp only [map_nsmul] at h
  simp only [nsmul_eq_mul,← Finset.mul_sum] at h
  linarith

theorem strong (r : ι) {d : Dual (E ι)} (h : d (axis r) = -1) :
    Strong (sym r d) (1+2*(Fintype.card ι:ℝ)) := by
  intro b hp v hv
  rw [sym_apply]
  let P := fun i j => b (tan d i j) (tan d i j)
  have hp' (i j) : 0 ≤ P i j := hp _
  have h1 (i) : b (axis i) (axis i) ≤ 2*P r i + 2*d (axis i)^2*b (axis r) (axis r) := by
    have he : tan d r i + d (axis i) • axis r = -axis i := by
      simp [tan,h]
    have he' := congrArg (fun w => b w w) he
    have ht := hp (tan d r i - d (axis i) • axis r)
    simp only [map_add,map_sub,map_neg,map_smul,neg_apply,add_apply,_root_.sub_apply,
      smul_apply,smul_eq_mul,neg_neg] at he' ht
    unfold P
    linarith only [he',ht]
  have h2 := Finset.sum_le_sum (s := Finset.univ) fun i _ => h1 i
  simp only [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum] at h2
  have h3 : ∑ i, P r i ≤ ∑ i, ∑ j, P i j := Finset.single_le_sum
    (f := fun i => ∑ j, P i j) (fun i _ => Finset.sum_nonneg fun j _ => hp' _ _)
    (Finset.mem_univ r)
  refine (psd_sum b hp v hv).trans ?_
  change _ ≤ _ * ((∑ i, ∑ j, P i j) + _)
  have h4 := Finset.sum_nonneg (s := Finset.univ) fun i _ => hp (axis i)
  linarith only [h4,h2,h3,mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)),
    mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))]

theorem grad_hess (hu : ContDiffAt ℝ 2 u x) (v : E ι) (i : ι) :
    fderiv ℝ (grad u) x v i = dd u x v (axis i) := by
  have h := (hu.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have h1 (j : ι) := h.hasFDerivAt.clm_apply (hasFDerivAt_const (axis j) x)
  unfold grad
  rw [(hasFDerivAt_pi.mpr h1).fderiv]
  simp [dd]

theorem sum_cross (b : Hess (E ι)) (z : E ι) :
    ∑ i, ∑ j, z i * (z j * b (axis i) (axis j)) = b z z := by
  calc
    _ = b (∑ i, z i • axis i) (∑ i, z i • axis i) := by
      simp only [map_sum,map_smul,_root_.sum_apply,smul_apply,smul_eq_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
    _ = _ := by rw [axes]

theorem curv (hu : ContDiffAt ℝ 2 u x) :
    ∑ i, ∑ j, dd u x (tan (fderiv ℝ u x) i j) (tan (fderiv ℝ u x) i j) =
      2 * curvature u x := by
  let g := grad u x
  let b := dd u x
  have h1 (i j : ι) :
      b (tan (fderiv ℝ u x) i j) (tan (fderiv ℝ u x) i j) =
      (g i*g i)*b (axis j) (axis j) + (g j*g j)*b (axis i) (axis i) -
      g i*(g j*b (axis i) (axis j)) - g j*(g i*b (axis j) (axis i)) := by
    simp only [tan,map_sub,map_smul,smul_apply,_root_.sub_apply,smul_eq_mul,g,grad]
    ring
  have he : dot g (fderiv ℝ (grad u) x g) = b g g := by
    unfold dot
    simp only [grad_hess hu]
    simpa only [map_sum,map_smul,smul_eq_mul] using congrArg (b g) (axes g)
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ =>
    Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ => h1 i j
  rw [hs]
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => g j*(g i*b (axis j) (axis i))),
    sum_cross]
  change _ = 2 * (dot g g * _ - dot g (fderiv ℝ (grad u) x g))
  rw [he]
  simp only [grad_hess hu,dot,← Finset.mul_sum,← Finset.sum_mul,b]
  ring

end Graph
theorem implicit {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {n : WithTop ℕ∞} {f : B × ℝ → ℝ} {p : B} {t : ℝ}
    (h : ContDiffAt ℝ n f (p,t)) (hn : n ≠ 0)
    (hd : deriv (fun s => f (p,s)) t ≠ 0) :
    ∃ g : B → ℝ, g p = t ∧ ContDiffAt ℝ n g p ∧
      (∀ᶠ y in 𝓝 p, f (y,g y) = f (p,t)) ∧
      ∀ᶠ y in 𝓝 (p,t), f y = f (p,t) ↔ g y.1 = y.2 := by
  have hd' := (h.differentiableAt hn).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t p).prodMk (hasDerivAt_id' t))
  have h0 : fderiv ℝ f (p,t) (0,1) ≠ 0 := by
    convert hd using 1
    exact hd'.deriv.symm
  have hi : (fderiv ℝ f (p,t) ∘L ContinuousLinearMap.inr ℝ B ℝ).IsInvertible := by
    refine ⟨(LinearEquiv.smulOfNeZero ℝ ℝ _ h0).toContinuousLinearEquiv,
      ContinuousLinearMap.ext_ring ?_⟩
    exact mul_one _
  exact ⟨_,h.implicitFunction_apply_self hn hi,h.contDiffAt_implicitFunction hn hi,
    h.eventually_apply_implicitFunction hn hi,h.eventually_apply_eq_iff_implicitFunction hn hi⟩

namespace Graph
variable {ι : Type} [Fintype ι] [DecidableEq ι] {x : E ι} {u H : E ι → ℝ}

def move (r : ι) (u : E ι → ℝ) (y : E ι) := y + u y • axis r

theorem move_d (r : ι) (hu : DifferentiableAt ℝ u x) (w : E ι) :
    fderiv ℝ (move r u) x w = w + fderiv ℝ u x w • axis r := by
  change fderiv ℝ (fun y => id y + u y • axis r) x w = _
  rw [((hasFDerivAt_id x).fun_add (hu.hasFDerivAt.smul_const (axis r))).fderiv]
  rfl

variable {r : ι}

structure At (r : ι) (H u : E ι → ℝ) (x : E ι) : Prop where
  cd : ContDiffAt ℝ 2 u x
  level : H ∘ move r u =ᶠ[𝓝 x] fun _ => 0
  reg : ContDiffAt ℝ 2 H (move r u x)
  normal : fderiv ℝ H (move r u x) (axis r) ≠ 0
  flat : curvature H (move r u x) = 0

theorem slope (hu : ContDiffAt ℝ 2 u x)
    (he : H ∘ move r u =ᶠ[𝓝 x] fun _ => 0) (hH : ContDiffAt ℝ 2 H (move r u x)) (w : E ι) :
    fderiv ℝ H (move r u x) w +
      fderiv ℝ u x w * fderiv ℝ H (move r u x) (axis r) = 0 := by
  have hd := hu.differentiableAt (by decide)
  have hm : DifferentiableAt ℝ (move r u) x := by unfold move; fun_prop
  have he' := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x (hH.differentiableAt (by decide)) hm,fderiv_fun_const] at he'
  simpa only [ContinuousLinearMap.comp_apply,move_d r hd,map_add,map_smul,smul_eq_mul,
    _root_.zero_apply,Pi.zero_apply] using DFunLike.congr_fun he' w

theorem At.first (h : At r H u x) :
    fderiv ℝ H (move r u x) = (- fderiv ℝ H (move r u x) (axis r)) • fderiv ℝ u x := by
  ext w
  rw [smul_apply,smul_eq_mul]
  linarith only [slope h.cd h.level h.reg w]

theorem At.vertical (h : At r H u x) : fderiv ℝ u x (axis r) = -1 := by
  apply mul_right_cancel₀ h.normal
  linarith only [slope h.cd h.level h.reg (axis r)]

theorem At.second (h : At r H u x) (w : E ι) :
    let p := w + fderiv ℝ u x w • axis r
    dd H (move r u x) p p + dd u x w w * fderiv ℝ H (move r u x) (axis r) = 0 := by
  have hd := h.cd.differentiableAt (by decide)
  have hm : DifferentiableAt ℝ (move r u) x := by unfold move; fun_prop
  have h0 : (fun y => fderiv ℝ H (move r u y) (w + fderiv ℝ u y w • axis r)) =ᶠ[𝓝 x]
      fun _ => 0 := by
    filter_upwards [h.cd.eventually (by decide),hm.continuousAt.eventually
      (h.reg.eventually (by decide)),h.level.eventuallyEq_nhds] with y hy hh he
    rw [map_add,map_smul,smul_eq_mul]
    exact slope hy he hh w
  have h1 := ((h.reg.fderiv_right (m := 1) le_rfl).differentiableAt
    one_ne_zero).hasFDerivAt.comp x hm.hasFDerivAt
  have h2 := (((h.cd.fderiv_right (m := 1) le_rfl).differentiableAt
    one_ne_zero).hasFDerivAt.clm_apply (hasFDerivAt_const w x)).smul_const (axis r)
  have ht := h0.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_fun_const] at ht
  have tt := (h1.clm_apply (h2.const_add w)).fderiv.symm.trans ht
  have ht' := DFunLike.congr_fun tt w
  simp only [ContinuousLinearMap.comp_apply,Function.comp_apply,move_d r hd,add_apply,
    ContinuousLinearMap.flip_apply,ContinuousLinearMap.smulRight_apply,map_smul,
    smul_eq_mul,_root_.zero_apply,Pi.zero_apply,map_zero,zero_add] at ht'
  simpa only [dd,add_comm] using ht'

theorem At.solve (h : At r H u x) :
    op (sym r ∘ fderiv ℝ u) u x = 0 := by
  let d := fderiv ℝ u x
  let a := fderiv ℝ H (move r u x) (axis r)
  have hv := h.second (axis r)
  have hv' : dd u x (axis r) (axis r) = 0 := by
    apply mul_right_cancel₀ h.normal
    simpa [h.vertical] using hv
  have ht (i j) : dd H (move r u x)
      (tan (fderiv ℝ H (move r u x)) i j) (tan (fderiv ℝ H (move r u x)) i j) =
      -(a^3) * dd u x (tan d i j) (tan d i j) := by
    have hn : d (tan d i j) = 0 := by simp [tan,mul_comm]
    have hh := h.second (tan d i j)
    change fderiv ℝ u x (tan d i j) = 0 at hn
    simp only [hn,zero_smul,add_zero] at hh
    have he : tan (fderiv ℝ H (move r u x)) i j = -a • tan d i j := by
      have ht' : fderiv ℝ H (move r u x) = -a • d := h.first
      rw [ht']; simp [tan,smul_sub,smul_smul]
    simp only [he,map_smul,smul_apply,smul_eq_mul]
    unfold a
    linear_combination (fderiv ℝ H (move r u x) (axis r))^2 * hh
  have hc := curv h.reg
  simp only [ht,← Finset.mul_sum,h.flat,mul_zero] at hc
  rw [op,Function.comp_apply,sym_apply,hv',mul_zero,add_zero]
  exact (mul_eq_zero.mp hc).resolve_left (neg_ne_zero.mpr (pow_ne_zero _ h.normal))


theorem local_graph (hH : ContDiffAt ℝ 3 H x) (hz : H x = 0)
    (hn : fderiv ℝ H x ≠ 0) (hc : ∀ᶠ y in 𝓝 x, H y = 0 → curvature H y = 0) :
    ∃ (v : E ι) (u : E ι → ℝ), fderiv ℝ H x v ≠ 0 ∧
      ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ u y ∧ (H y = 0 →
        u y = 0 ∧ fderiv ℝ H y = (-fderiv ℝ H y v) • fderiv ℝ u y) := by
  obtain ⟨r,hr⟩ : ∃ r, fderiv ℝ H x (axis r) ≠ 0 := by
    by_contra! h
    apply hn
    ext w
    simpa only [map_sum,map_smul,h,smul_zero,Finset.sum_const_zero,_root_.zero_apply] using
      (congrArg (fderiv ℝ H x) (axes w)).symm
  let f := fun p : E ι × ℝ => H (p.1 + p.2 • axis r)
  have eq : f (x,0) = 0 := by simp [f,hz]
  have h : ContDiffAt ℝ 3 f (x,0) :=
    (show ContDiffAt ℝ 3 H (x+(0:ℝ) • axis r) by simpa).comp
      (f := fun p : E ι × ℝ => p.1 + p.2 • axis r) _ (by fun_prop)
  have hd : HasDerivAt (fun t => f (x,t)) (fderiv ℝ H x (axis r)) 0 := by
    have h' : DifferentiableAt ℝ H (x+(0:ℝ) • axis r) := by
      simpa using hH.differentiableAt (by decide)
    have ht := h'.hasFDerivAt.comp_hasDerivAt 0
      (((hasDerivAt_id' (0:ℝ)).smul_const (axis r)).const_add x)
    simpa [f,Function.comp_def] using ht
  obtain ⟨u,hu,hs,hl,he⟩ := implicit h (by decide) (hd.deriv.symm ▸ hr)
  rw [eq] at hl he
  have hem : H ∘ move r u =ᶠ[𝓝 x] fun _ => 0 := hl
  have hm : Tendsto (move r u) (𝓝 x) (𝓝 x) := by
    have hmc : ContinuousAt (move r u) x :=
      continuousAt_id.add (hs.continuousAt.smul continuousAt_const)
    simpa only [show move r u x = x by simp [move,hu]] using hmc.tendsto
  have hne : ∀ᶠ y in 𝓝 x, fderiv ℝ H y (axis r) ≠ 0 :=
    ((hH.fderiv_right (m := 2) le_rfl).continuousAt.clm_apply continuousAt_const).eventually_ne hr
  have ht : ∀ᶠ y in 𝓝 x, At r H u y := by
    filter_upwards [hs.eventually (by decide),hem.eventuallyEq_nhds,
      hm.eventually (hH.eventually (by decide)),hm.eventually hne,hm.eventually hc]
      with y hy hy' hh hy0 he'
    exact ⟨hy.of_le (by decide),hy',hh.of_le (by decide),hy0,he' hy'.eq_of_nhds⟩
  have hi : Tendsto (fun y => (y,(0:ℝ))) (𝓝 x) (𝓝 (x,0)) := tendsto_id.prodMk_nhds tendsto_const_nhds
  refine ⟨axis r,u,hr,?_⟩
  filter_upwards [hs.eventually (by decide),ht.eventually_nhds,hi.eventually he]
    with y hy hty hey
  refine ⟨quasilinear (smooth r) hy ⟨_,le_add_of_nonneg_right
    (show 0 ≤ 2*(Fintype.card ι : ℝ) by positivity),
    hty.mono fun z hz => strong r hz.vertical⟩ (hty.mono fun z hz => hz.solve),fun h0 => ?_⟩
  have hu0 : u y = 0 := hey.mp (by simpa [f] using h0)
  exact ⟨hu0,by simpa only [show move r u y = y by simp [move,hu0]] using hty.self_of_nhds.first⟩

end Graph
end Submission.Obl.Clifford__stripRegularity
