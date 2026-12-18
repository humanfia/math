import Submission.Obl.Clifford__stripDrivenStep.Kernel

/-! Exact small solutions with a common limiting direction. We rescale the
linearized variation to unit parameter speed and select one positive step. -/
open Set Filter
open scoped Topology ContDiff
open Submission.Lib.CliffordRound
open Submission.Lib.CliffordSupport.Quadratic
open Submission.Lib.CliffordStripTrials (domain)
open Submission.Lib.CliffordStripDrive
open Submission.Lib.CliffordWindowChart (compact)
open Submission.Obl.Clifford__triangleScaleInterpolation (node den)
open Submission.Obl.Clifford__interiorJetBounds.ChartEqn (fd_param)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__stripDrivenStep
variable {k : ℕ} {A f : Shape} {Z : Family} {t e d : ℝ}

-- The argument of CliffordElliptic.partial_smooth with a pair of parameters.
theorem spatial_jets {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : Pair → Pair → G} (h : ContDiff ℝ ∞ (Function.uncurry g)) (j : ℕ) :
    ContDiff ℝ ∞ (fun x : Pair × Pair => iteratedFDeriv ℝ j (g x.1) x.2) := by
  induction j generalizing G with
  | zero => exact (continuousMultilinearCurryFin0 ℝ Pair G).symm.contDiff.comp h
  | succ j ih =>
    have hd : ContDiff ℝ ∞ (Function.uncurry (fun z => fderiv ℝ (g z))) :=
      contDiff_iff_contDiffAt.mpr fun _ => fd_param h.contDiffAt
    simp only [iteratedFDeriv_succ_eq_comp_right]
    exact (continuousMultilinearCurryRightEquiv' ℝ j Pair G).symm.contDiff.comp (ih hd)

theorem allowance_pos (j : ℕ) : 0 < allowance j := by unfold allowance; positivity

theorem small_remainder (h : ContDiff ℝ ∞ A) (hd : 0 < d)
    (hZ : ContDiff ℝ ∞ (Function.uncurry Z)) :
    ∀ᶠ z in 𝓝 (0:Pair), 0 < z.1 →
      Remainder A ((-d)⁻¹ • Z 0) (moved A Z z) (z.1*d) := by
  have he : ∀ᶠ z in 𝓝 (0:Pair), ∀ j ∈ Iic (3:ℕ), ∀ p ∈ domain,
      ‖iteratedFDeriv ℝ j (Z z) p - iteratedFDeriv ℝ j (Z 0) p‖ < d * (allowance j / 2) := by
    apply (eventually_all_finite (finite_Iic _)).mpr
    intro j _
    have hc := (spatial_jets hZ j).continuous
    have h₁ := (hc.sub (hc.comp (continuous_const (y := (0:Pair)) |>.prodMk continuous_snd))).norm
    apply compact.eventually_forall_of_forall_eventually
    intro p _
    refine (h₁.tendsto (0,p)).eventually (gt_mem_nhds ?_)
    simp only [Pi.sub_apply,Function.comp_apply,sub_self,norm_zero]
    exact mul_pos hd (half_pos (allowance_pos _))
  filter_upwards [he] with z hz ha j hj p hp
  have hj' : (j : WithTop ℕ∞) ≤ ∞ := by simp
  have h₁ (q : Pair) : ContDiffAt ℝ j (Z q) p :=
    ((hZ.comp (contDiff_const (c := q) |>.prodMk contDiff_id)).contDiffAt.of_le hj')
  have hc : z.1 * d * (-d)⁻¹ = -z.1 := by field_simp
  rw [moved,iteratedFDeriv_add_apply (g := z.1 • Z z) (h.contDiffAt.of_le hj') ((h₁ z).const_smul z.1),
    iteratedFDeriv_const_smul_apply (h₁ z),iteratedFDeriv_const_smul_apply (h₁ 0),
    add_sub_cancel_left,smul_smul,hc,neg_smul,← sub_eq_add_neg,← smul_sub,norm_smul,
    Real.norm_eq_abs,abs_of_pos ha,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hz j hj p hp).le ha.le)

theorem node_zero : Tendsto node atTop (𝓝 0) := by
  unfold node den
  have ht : Tendsto (fun i : ℕ => (i : ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun i => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  exact tendsto_inv_atTop_zero.comp ht


theorem path (h : Center A) (hk : 2 ≤ k) (hf : ContDiff ℝ ∞ f)
    (ho : ∀ r t, f (r,-t) = -f (r,t)) (hs : Solves k f t A) (hi : TrivialKernel k f t A) :
    ∃ (d : ℝ) (Z : Family) (z : ℕ → Pair), 0 < d ∧ ContDiff ℝ ∞ (Function.uncurry Z) ∧
      (∀ q, Amplitude (Z q)) ∧ Tendsto z atTop (𝓝 0) ∧
      Tendsto (fun i => (z i).1) atTop (𝓝[>] (0:ℝ)) ∧
      ∀ᶠ i in atTop, Solves k f (t + (z i).1 * -d) (moved A Z (z i)) := by
  obtain ⟨C⟩ := tube_exists h
  obtain ⟨e,he⟩ := width_exists h C
  have hQ := C.regular h he hk hf ho hs
  obtain ⟨d,M,hd,hsol⟩ := Round.solutions hk hQ (C.injective h he hk hf hs hQ hi)
  obtain ⟨a,ha,ha'⟩ := exists_seq_forall_of_frequently hsol.frequently
  choose u hu hM hu' using ha'
  obtain ⟨U,m,hU,hU',hm,hr⟩ := Trace.family hk hu hM
  obtain ⟨Z,hZ,hZ',_,hz⟩ := reconstruct h C e hU hU'
  let z : ℕ → Pair := fun i => (a (m i),node i)
  have h₁ : Tendsto (fun i => (z i).1) atTop (𝓝[>] (0:ℝ)) := ha.comp hm
  have h₂ : Tendsto z atTop (𝓝 0) :=
    (h₁.mono_right nhdsWithin_le_nhds).prodMk_nhds node_zero
  refine ⟨d,Z,z,hd,hZ,hZ',h₂,h₁,?_⟩
  filter_upwards [h₂.eventually (C.eventually_fit h hU hZ hz),
    h₂.fst_nhds.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < 1 by simp))] with i h₃ h₄ p hp
  obtain ⟨P,hP,heq⟩ := C.pull (t := t) (f := f) h he hk hp (moved_amp h.amp hZ' (z i)).1
    hU h₄ (h₃ p hp) (hu (m i)) (hr i) ((z i).1 * -d)
  have hn := pow_pos (h₃ p hp).positive 3
  exact (mul_eq_zero_iff_left hn.ne').mp (heq.symm.trans (hu' (m i) _ hP))

theorem step (h : Center A) (hk : 2 ≤ k) (hf : ContDiff ℝ ∞ f)
    (ho : ∀ r t, f (r,-t) = -f (r,t)) (ht : 0 < t) (hs : Solves k f t A)
    (hi : TrivialKernel k f t A) :
    ∃ V : Shape, Linearized k f t A V 1 ∧ ∃ s : ℝ, 0 < s ∧ s ≤ t ∧
      ∃ B : Shape, Amplitude B ∧ Solves k f (t-s) B ∧ Remainder A V B s := by
  obtain ⟨d,Z,z,hd,hZ,hZ',hz,ha,he⟩ := path h hk hf ho hs hi
  have hl : Linearized k f t A (Z 0) (-d) := by
    refine ⟨hZ' 0,fun p hp => ?_⟩
    apply tendsto_nhds_unique (variation_limit hk hp h hf hs hZ (-d) hz ha)
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with i hi
    rw [hi p hp,mul_zero]
  have hv := linear_scale (-d)⁻¹ hl
  rw [inv_mul_cancel₀ (neg_ne_zero.mpr hd.ne')] at hv
  have h₀ : Tendsto (fun i => (z i).1*d) atTop (𝓝 0) := by
    simpa only [Prod.fst_zero,zero_mul] using hz.fst_nhds.mul_const d
  obtain ⟨i,h₁,h₂,h₃,h₄⟩ := (he.and ((hz.eventually (small_remainder h.amp.1 hd hZ)).and
    ((ha.eventually self_mem_nhdsWithin).and (h₀.eventually (gt_mem_nhds ht))))).exists
  refine ⟨_,hv,_,mul_pos h₃ hd,h₄.le,_,moved_amp h.amp hZ' _,?_,h₂ h₃⟩
  rwa [mul_neg,← sub_eq_add_neg] at h₁

end Submission.Obl.Clifford__stripDrivenStep
