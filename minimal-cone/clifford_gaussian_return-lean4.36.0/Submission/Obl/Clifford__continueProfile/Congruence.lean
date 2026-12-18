import Submission.Obl.Clifford__continueProfile.Criterion

/-! # Independence of the extension to negative height

At height zero, smooth functions agreeing on the nonnegative half-space
still have equal derivatives of every order. This allows the compact
family to choose its own extensions.
-/
open CliffordGaussianReturn Set Filter
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__continueProfile
open Submission.Lib.CliffordProfile Submission.Lib.CliffordReturn Submission.Lib.CliffordGauge

variable {H U V W : Profile} {l t δ : ℝ} {p : Point}

theorem section_ne (hp : p ∈ unitSection) : p ≠ 0 := by
  rintro rfl
  have h := hp.2
  change dot (0 : X) 0 + 0 = 1 at h
  simp [dot_def] at h

def domain : Set Point := {p | 0 ≤ p.2} ∩ {0}ᶜ

theorem domain_unique : UniqueDiffOn ℝ domain := by
  apply UniqueDiffOn.inter _ isOpen_compl_singleton
  have he : {p : Point | 0 ≤ p.2} = (univ : Set X) ×ˢ Ici (0 : ℝ) := by ext; simp
  rw [he]
  exact uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)

theorem eq_jets (hv : Variation V) (hw : Variation W) (h : EqOn V W domain)
    (hp : p ∈ domain) (j : ℕ) : iteratedFDeriv ℝ j V p = iteratedFDeriv ℝ j W p := by
  have hm : {0}ᶜ ∈ 𝓝 p := isOpen_compl_singleton.mem_nhds hp.2
  have v : ContDiffAt ℝ (j : ℕ∞ω) V p := (hv.1.contDiffAt hm).of_le (by simp)
  have w : ContDiffAt ℝ (j : ℕ∞ω) W p := (hw.1.contDiffAt hm).of_le (by simp)
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv domain_unique v hp,
    ← iteratedFDerivWithin_eq_iteratedFDeriv domain_unique w hp]
  exact h.iteratedFDerivWithin j hp

theorem strict_congr (hv : Variation V) (hw : Variation W) (h : EqOn V W domain)
    (hs : StrictBall V) : StrictBall W := by
  intro j hj q hq
  rw [← eq_jets hv hw h (show q ∈ domain from ⟨hq.1, section_ne hq⟩) j]
  exact hs j hj q hq

theorem edge_moves (hv : InBall H δ V) (hn : ¬ StrictBall V) : Moves H V := by
  by_contra hf
  have he : EqOn V 0 domain := by
    intro p hp
    change V p = 0
    by_contra hn'
    obtain ⟨q,hq,hz,r,hr,a,ha,eq⟩ := hv.2.2.1 p hp.1 hn'
    have h0 : V q = 0 := by
      by_contra ne
      exact hf ⟨q,hq.1,section_ne hq,hz,ne⟩
    apply hn'
    rw [eq,hv.1.2.1 (tube H q r).1 (tube H q r).2 hq.1 a ha,hv.2.1 q hq hz r hr,h0,mul_zero,mul_zero]
  have h0 : Variation 0 := by
    exact ⟨contDiffOn_const, fun _ _ _ _ _ => (mul_zero _).symm,
      fun _ _ _ _ _ => rfl, fun _ _ _ => (neg_zero).symm⟩
  apply hn
  apply strict_congr h0 hv.1 he.symm
  intro j _ q _
  simp only [iteratedFDeriv_zero, Pi.zero_apply, norm_zero, zero_lt_one]

theorem eq_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Point → E} (h : EqOn f g domain) (hp : p ∈ domain)
    (hf : ContDiffAt ℝ ∞ f p) (hg : ContDiffAt ℝ ∞ g p) :
    fderiv ℝ f p = fderiv ℝ g p := by
  have hd := domain_unique p hp
  rw [← (hf.differentiableAt (by simp)).fderivWithin hd,
    ← (hg.differentiableAt (by simp)).fderivWithin hd]
  exact fderivWithin_congr h (h hp)

theorem eq_equation (hv : Variation V) (hw : Variation W) (h : EqOn V W domain)
    (hp : p ∈ domain) (s : ℝ) : equation s V p = equation s W p := by
  have ed : EqOn (fderiv ℝ V) (fderiv ℝ W) domain := fun _ hq =>
    eq_fderiv h hq (hv.1.contDiffAt (isOpen_compl_singleton.mem_nhds hq.2))
      (hw.1.contDiffAt (isOpen_compl_singleton.mem_nhds hq.2))
  have eg : EqOn (gx V) (gx W) domain := by
    intro q hq
    delta gx
    rw [ed hq]
  have eb : EqOn (ds V) (ds W) domain := by
    intro q hq
    delta ds
    rw [ed hq]
  have sm (A : Profile) (hA : Variation A) :
      ContDiffAt ℝ ∞ (gx A) p ∧ ContDiffAt ℝ ∞ (ds A) p := by
    have c : ContDiffAt ℝ ∞ (fderiv ℝ A) p :=
      (hA.1.contDiffAt (isOpen_compl_singleton.mem_nhds hp.2)).fderiv_right (by simp)
    exact ⟨contDiffAt_pi.mpr fun i => c.clm_apply (contDiffAt_const (c := (axis i,0))),
      c.clm_apply (contDiffAt_const (c := (0,1)))⟩
  have dg := eq_fderiv eg hp (sm V hv).1 (sm W hw).1
  have db := eq_fderiv eb hp (sm V hv).2 (sm W hw).2
  delta equation normalSq normalTerm traceTerm velocity
  rw [eg hp, eb hp, dg, db]

theorem add_eq (h : EqOn V W domain) (U : Profile) (s : ℝ) :
    EqOn (U + s • V) (U + s • W) domain := by
  intro q hq
  simp only [Pi.add_apply,Pi.smul_apply,h hq]

theorem path_congr (hv : Variation V) (hw : Variation W) (h : EqOn V W domain)
    (hs : OnPath H l t V) : OnPath H l t W := by
  intro q hq hq' hz
  have hm : q ∈ domain := ⟨hq,hq'⟩
  rw [residual_def, ← eq_equation hv hw h hm]
  exact hs q hq hq' ((h hm).trans hz)

theorem detected_congr (hu : Variation U) (hv : Variation V) (hw : Variation W)
    (h : EqOn V W domain) (hd : Detected H l t U V) : Detected H l t U W := by
  obtain ⟨q,hq,hz,hn⟩ := hd
  refine ⟨q,hq,?_,?_⟩
  · filter_upwards [hz] with s hs
    exact ⟨hs.1,hs.2.1,((add_eq h U s) (show q s ∈ domain from ⟨hs.1,hs.2.1⟩)).symm.trans hs.2.2⟩
  · have eq : (fun s : ℝ => residual H (l + s^2) t (U + s • V) (q s)) =ᶠ[𝓝 0]
        (fun s : ℝ => residual H (l + s^2) t (U + s • W) (q s)) := by
      filter_upwards [hz] with s hs
      have hq' : q s ∈ domain := ⟨hs.1,hs.2.1⟩
      rw [residual_def,residual_def,eq_equation (variation_add_smul hu hv s)
        (variation_add_smul hu hw s) (add_eq h U s) hq']
    rw [← eq.deriv_eq]
    exact hn

end Submission.Obl.Clifford__continueProfile
