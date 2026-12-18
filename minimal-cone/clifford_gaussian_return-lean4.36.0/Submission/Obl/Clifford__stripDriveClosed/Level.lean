import Submission.Obl.Clifford__stripDriveClosed.Quasi
import Submission.Obl.Clifford__stripRegularity.Symbol

/-! # Level sets with prescribed curvature

Adapted from: here:o048 (`Submission/Obl/Clifford__stripRegularity/Symbol.lean`,
`Graph.At` and `Graph.local_graph`). There the level set has zero curvature and
three derivatives. Here the curvature is a smooth multiple of the cube of the
gradient length and the level function has two derivatives; the displacement
then solves a quasilinear equation with a smooth lower order right side.
-/
open Filter Set Metric CliffordGaussianReturn
open scoped ContDiff Topology
open Submission.Lib.CliffordElliptic Submission.Lib.CliffordProfile
open Submission.Obl.Clifford__stripRegularity
open Submission.Obl.Clifford__stripRegularity.Graph
noncomputable section
namespace Submission.Obl.Clifford__stripDriveClosed
namespace Level
variable {ι : Type} [Fintype ι] [DecidableEq ι] {x : E ι} {u H Ψ : E ι → ℝ} {r : ι}

/-- Squared Euclidean length of a covector. -/
def gsq (d : Dual (E ι)) : ℝ := ∑ i, d (axis i)^2

theorem gsq_smooth : ContDiff ℝ ∞ (gsq (ι := ι)) := by
  unfold gsq
  fun_prop

structure At (r : ι) (H u Ψ : E ι → ℝ) (x : E ι) : Prop where
  cd : ContDiffAt ℝ 2 u x
  level : H ∘ move r u =ᶠ[𝓝 x] fun _ => 0
  reg : ContDiffAt ℝ 2 H (move r u x)
  normal : fderiv ℝ H (move r u x) (axis r) ≠ 0
  curved : curvature H (move r u x) =
    Ψ (move r u x) * (√(dot (grad H (move r u x)) (grad H (move r u x))))^3

theorem At.first (h : At r H u Ψ x) :
    fderiv ℝ H (move r u x) = (- fderiv ℝ H (move r u x) (axis r)) • fderiv ℝ u x := by
  ext w
  rw [smul_apply,smul_eq_mul]
  linarith only [slope h.cd h.level h.reg w]

theorem At.vertical (h : At r H u Ψ x) : fderiv ℝ u x (axis r) = -1 := by
  apply mul_right_cancel₀ h.normal
  linarith only [slope h.cd h.level h.reg (axis r)]

theorem At.second (h : At r H u Ψ x) (w : E ι) :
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

theorem At.grad_sq (h : At r H u Ψ x) :
    dot (grad H (move r u x)) (grad H (move r u x)) =
      (fderiv ℝ H (move r u x) (axis r))^2 * gsq (fderiv ℝ u x) := by
  have he := h.first
  rw [dot_def,gsq,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change fderiv ℝ H (move r u x) (axis i) * fderiv ℝ H (move r u x) (axis i) = _
  have hi : fderiv ℝ H (move r u x) (axis i) =
      -fderiv ℝ H (move r u x) (axis r) * fderiv ℝ u x (axis i) := by
    conv_lhs => rw [he]
    rfl
  rw [hi]
  ring

theorem At.solve (h : At r H u Ψ x) :
    (fderiv ℝ H (move r u x) (axis r))^3 * op (sym r ∘ fderiv ℝ u) u x =
      -2 * Ψ (move r u x) *
        (|fderiv ℝ H (move r u x) (axis r)| * √(gsq (fderiv ℝ u x)))^3 := by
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
  simp only [ht,← Finset.mul_sum] at hc
  rw [h.curved,h.grad_sq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs] at hc
  rw [op,Function.comp_apply,sym_apply,hv',mul_zero,add_zero]
  linear_combination -hc

theorem local_graph (hH : ContDiffAt ℝ 2 H x) (hz : H x = 0)
    (hn : fderiv ℝ H x ≠ 0) (hΨ : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ Ψ y)
    (hc : ∀ᶠ y in 𝓝 x, H y = 0 →
      curvature H y = Ψ y * (√(dot (grad H y) (grad H y)))^3) :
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
  have h : ContDiffAt ℝ 2 f (x,0) :=
    (show ContDiffAt ℝ 2 H (x+(0:ℝ) • axis r) by simpa).comp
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
  have hmx : move r u x = x := by simp [move,hu]
  have hm : Tendsto (move r u) (𝓝 x) (𝓝 x) := by
    have hmc : ContinuousAt (move r u) x :=
      continuousAt_id.add (hs.continuousAt.smul continuousAt_const)
    simpa only [hmx] using hmc.tendsto
  have hac : ContinuousAt (fun y => fderiv ℝ H y (axis r)) x :=
    (hH.fderiv_right (m := 1) le_rfl).continuousAt.clm_apply continuousAt_const
  have hne : ∀ᶠ y in 𝓝 x, fderiv ℝ H y (axis r) ≠ 0 := hac.eventually_ne hr
  have ht : ∀ᶠ y in 𝓝 x, At r H u Ψ y := by
    filter_upwards [hs.eventually (by decide),hem.eventuallyEq_nhds,
      hm.eventually (hH.eventually (by decide)),hm.eventually hne,hm.eventually hc]
      with y hy hy' hh hy0 he'
    exact ⟨hy,hy',hh,hy0,he' hy'.eq_of_nhds⟩
  obtain ⟨σ,hσ,hsign⟩ : ∃ σ : ℝ, σ^3 = σ ∧ σ ≠ 0 ∧
      ∀ᶠ y in 𝓝 x, |fderiv ℝ H (move r u y) (axis r)| = σ * fderiv ℝ H (move r u y) (axis r) := by
    rcases lt_or_gt_of_ne hr with hneg|hpos
    · refine ⟨-1,by norm_num,by norm_num,?_⟩
      filter_upwards [hm.eventually (hac.eventually (gt_mem_nhds hneg))] with y hy
      rw [abs_of_neg hy]; ring
    · refine ⟨1,by norm_num,by norm_num,?_⟩
      filter_upwards [hm.eventually (hac.eventually (lt_mem_nhds hpos))] with y hy
      rw [abs_of_pos hy]; ring
  obtain ⟨hσ0,hsign⟩ := hsign
  let Φ := fun p : E ι × ℝ × Dual (E ι) =>
    -2 * σ * Ψ (p.1 + p.2.1 • axis r) * (√(gsq p.2.2))^3
  have heqn : ∀ᶠ y in 𝓝 x, op (sym r ∘ fderiv ℝ u) u y = Φ (y,u y,fderiv ℝ u y) := by
    filter_upwards [ht,hsign] with y hy hsy
    have e := hy.solve
    rw [hsy] at e
    apply mul_left_cancel₀ (pow_ne_zero 3 hy.normal)
    rw [e]
    change _ = _ * (-2 * σ * Ψ (move r u y) * (√(gsq (fderiv ℝ u y)))^3)
    linear_combination (-2 * Ψ (move r u y) * (fderiv ℝ H (move r u y) (axis r))^3 *
      (√(gsq (fderiv ℝ u y)))^3) * hσ
  have hi : Tendsto (fun y => (y,(0:ℝ))) (𝓝 x) (𝓝 (x,0)) := tendsto_id.prodMk_nhds tendsto_const_nhds
  refine ⟨axis r,u,hr,?_⟩
  filter_upwards [hs.eventually (by decide),ht.eventually_nhds,hi.eventually he,
    heqn.eventually_nhds,hm.eventually hΨ] with y hy hty hey hqy hΨy
  refine ⟨?_,fun h0 => ?_⟩
  · have hΦ : ContDiffAt ℝ ∞ Φ (y,u y,fderiv ℝ u y) := by
      have h1 : ContDiffAt ℝ ∞ (fun p : E ι × ℝ × Dual (E ι) => Ψ (p.1 + p.2.1 • axis r))
          (y,u y,fderiv ℝ u y) :=
        ContDiffAt.comp (g := Ψ) (f := fun p : E ι × ℝ × Dual (E ι) => p.1 + p.2.1 • axis r)
          _ hΨy (by fun_prop)
      have h2 : ContDiffAt ℝ ∞ (fun p : E ι × ℝ × Dual (E ι) => √(gsq p.2.2))
          (y,u y,fderiv ℝ u y) := by
        refine ContDiffAt.sqrt (gsq_smooth.contDiffAt.comp _ (by fun_prop)) ?_
        have hv := hty.self_of_nhds.vertical
        have h1 : (1:ℝ) ≤ gsq (fderiv ℝ u y) := by
          have := Finset.single_le_sum (f := fun i => fderiv ℝ u y (axis i)^2)
            (fun i _ => sq_nonneg _) (Finset.mem_univ r)
          simpa [gsq,hv] using this
        exact (zero_lt_one.trans_le h1).ne'
      exact (contDiffAt_const.mul h1).mul (h2.pow 3)
    exact smooth_of_equation (smooth r) hy hΦ ⟨_,le_add_of_nonneg_right
      (show 0 ≤ 2*(Fintype.card ι : ℝ) by positivity),
      hty.mono fun z hz => strong r hz.vertical⟩ hqy
  · have hu0 : u y = 0 := hey.mp (by simpa [f] using h0)
    exact ⟨hu0,by simpa only [show move r u y = y by simp [move,hu0]] using hty.self_of_nhds.first⟩

end Level
end Submission.Obl.Clifford__stripDriveClosed
