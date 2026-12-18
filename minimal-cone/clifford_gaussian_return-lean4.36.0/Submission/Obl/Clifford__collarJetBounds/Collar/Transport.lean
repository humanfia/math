import Submission.Obl.Clifford__collarJetBounds.Collar.Support
import Submission.Lib.CliffordRim

/-!
# Equations on a neighborhood of a rim zero

The fiber identities only identify the two profiles on the closed half-space.
Unique differentiability there identifies their ambient derivatives as well.
-/

open Submission.Lib
open CliffordGaussianReturn Submission.Lib.CliffordProfile Submission.Lib.CliffordGauge
open Submission.Lib.CliffordRim Filter Set Metric
open scoped Topology ContDiff

set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__collarJetBounds.Collar

open Submission.Lib.CliffordReturn

variable {H V W : Profile} {o p : Point} {δ : ℝ} {b : Move} {L : Law}

theorem half_fderiv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u v : Point → E}
    (hp : p ∈ half) (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p)
    (he : u =ᶠ[𝓝[half] p] v) : fderiv ℝ u p = fderiv ℝ v p := by
  rw [← hu.fderivWithin (half_unique p hp),← hv.fderivWithin (half_unique p hp)]
  exact he.fderivWithin_eq (he.eq_of_nhdsWithin hp)

theorem equation_half (hv : ContDiffAt ℝ ∞ V p) (hw : ContDiffAt ℝ ∞ W p)
    (hp : p ∈ half) (he : V =ᶠ[𝓝[half] p] W) (l : ℝ) :
    equation l V p = equation l W p := by
  have h : fderiv ℝ V =ᶠ[𝓝[half] p] fderiv ℝ W := by
    filter_upwards [he.fderivWithin (𝕜 := ℝ),self_mem_nhdsWithin,
      (near_diff hv).filter_mono nhdsWithin_le_nhds,
      (near_diff hw).filter_mono nhdsWithin_le_nhds] with q hq hq' h₁ h₂
    rwa [← h₁.fderivWithin (half_unique q hq'), ← h₂.fderivWithin (half_unique q hq')]
  have hx : gx V =ᶠ[𝓝[half] p] gx W := by
    filter_upwards [h] with q hq
    delta gx
    rw [hq]
  have hs : ds V =ᶠ[𝓝[half] p] ds W := by
    filter_upwards [h] with q hq
    delta ds
    rw [hq]
  have hxx := half_fderiv hp (gx_diff hv) (gx_diff hw) hx
  have hss := half_fderiv hp (ds_diff hv) (ds_diff hw) hs
  delta equation normalSq normalTerm traceTerm velocity
  rw [hxx,hss,hx.eq_of_nhdsWithin hp,hs.eq_of_nhdsWithin hp]

def Traced (H : Profile) (δ : ℝ) (w : Profile) :=
  ContDiffOn ℝ ∞ w {0}ᶜ ∧
    ∀ x y : Point, (∀ V, InBall H δ V → V x = V y) → w x = w y

theorem traced_smul (hv : InBall H δ V) (e : ℝ) : Traced H δ (e • V) :=
  ⟨hv.1.1.const_smul e,fun _ _ h => congrArg (e • ·) (h V hv)⟩

theorem Traced.add (hv : Traced H δ V) (hw : Traced H δ W) : Traced H δ (V + W) :=
  ⟨hv.1.add hw.1,fun x y h => congrArg₂ (· + ·) (hv.2 x y h) (hw.2 x y h)⟩

/-- A common neighborhood, parametrized by the value of the displacement. -/
def Tested (H : Profile) (δ : ℝ) (b : Move) (L : Law) (z : Point × ℝ) :=
  ContDiffAt ℝ ∞ b (z.1,-z.2) ∧
    (0 ≤ z.1.2 → ∀ w, Traced H δ w → w z.1 = z.2 →
      0 ≤ (b (z.1,-z.2)).2 ∧ b (z.1,-z.2) ≠ 0 ∧
      (H + w) (b (z.1,-z.2)) = 0 ∧
      ∀ l t : ℝ, L.eval l t w z.1 = residual H l t (H + w) (b (z.1,-z.2)))

theorem tested_near (hh : Admissible H) (ho : o ∈ unitSection) (hz : H o = 0)
    (hb : Fiber H δ o b) (hl : Represents L H b o) :
    ∀ᶠ z in 𝓝 (o,(0:ℝ)), Tested H δ b L z := by
  let neg (z : Point × ℝ) := (z.1, -z.2)
  have hn : Tendsto neg (𝓝 (o,0)) (𝓝 (o,0)) := by
    have hc : Continuous neg := by unfold neg; fun_prop
    simpa only [neg,neg_zero] using hc.tendsto (o,0)
  have hbo : b (o,0) = o := by simpa only [hz] using hb.self.self_of_nhds
  have hm : Tendsto (b ∘ neg) (𝓝 (o,0)) (𝓝 o) := by
    have hc := hb.smooth.self_of_nhds.continuousAt.tendsto
    rw [hbo] at hc
    exact hc.comp hn
  have hs := (CliffordJacobi.regular_near hh.smooth (section_ne ho)).self_of_nhds
  have ht : Tendsto (fun z : Point × ℝ => H z.1) (𝓝 (o,(0:ℝ))) (𝓝 0) := by
    have h := hs.continuousAt.tendsto
    rw [hz] at h
    exact h.comp (continuous_fst.tendsto _)
  have hr := hm.prodMk_nhds ht
  have h₀ : ∀ᶠ y in 𝓝 o, y ≠ 0 := eventually_ne_nhds (section_ne ho)
  filter_upwards [hl,hn.eventually hb.smooth,hn.eventually hb.height,hn.eventually hb.level,
    hn.eventually hb.trace,hn.eventually hb.back,hm.eventually h₀,continuousAt_fst.eventually h₀,
    hr.eventually hb.smooth,hr.eventually hb.trace.eventually_nhds,
    ((continuous_fst.tendsto _).prodMk_nhds ht).eventually hb.trace.eventually_nhds]
    with z hrep hsm hheight hlevel htr hback hne hne' hsm' htr' htr''
  refine ⟨hsm,?_⟩
  intro hp w hw he
  let q := b (z.1,-z.2)
  have hq : q ∈ half := le_trans hp (ge_of_eq hheight)
  refine ⟨hq,hne,?_,?_⟩
  · change H q + w q = 0
    have h₁ : H q = -z.2 := hlevel
    have h₂ : w q = w z.1 := hw.2 _ _ (htr hp)
    rw [h₁,h₂,he,neg_add_cancel]
  intro l t
  have hx := (CliffordJacobi.regular_near hw.1 hne').self_of_nhds
  have h₁ : (fun y => w (b (z.1,y))) =ᶠ[𝓝 (H z.1)] fun _ => w z.1 := by
    have hc : ContinuousAt (fun y : ℝ => (z.1,y)) (H z.1) := by fun_prop
    filter_upwards [hc.eventually htr''] with y hy using hw.2 _ _ (hy hp)
  have h₂ : deriv (deriv (fun y => w (b (z.1,y)))) (H z.1) = 0 := by
    rw [h₁.deriv.deriv_eq]
    simp
  rw [hrep l t w he hx]
  delta pulled
  rw [h₂,add_zero,he]
  have heq : H + (fun y => w (b (y,H z.1))) =ᶠ[𝓝[half] q] H + w := by
    have hc : ContinuousAt (fun y : Point => (y,H z.1)) q := by fun_prop
    filter_upwards [(hc.eventually htr').filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
      with y hy hys
    exact congrArg (H y + ·) (hw.2 _ _ (hy hys))
  have h₃ := (CliffordJacobi.regular_near hh.smooth hne).self_of_nhds
  have h₄ := (CliffordJacobi.regular_near hw.1 hne).self_of_nhds
  have h₅ : ContDiffAt ℝ ∞ (fun y => w (b (y,H z.1))) q := by
    have hc : ContDiffAt ℝ ∞ (fun y : Point => (y,H z.1)) q := by fun_prop
    have hwb : ContDiffAt ℝ ∞ w (b (q,H z.1)) := by
      rw [show b (q,H z.1) = z.1 from hback]
      exact hx
    exact hwb.comp q (hsm'.comp q hc)
  exact congrArg (· - t * (equation l H q - equation 0 H q))
    (equation_half (h₃.add h₅) (h₃.add h₄) hq heq l)

open Submission.Lib.CliffordJets

theorem test_scales (ho : o ∈ unitSection) (ht : ∀ᶠ z in 𝓝 (o,(0:ℝ)), Tested H δ b L z) :
    ∀ᶠ z in 𝓝 (o,(0:ℝ)), 0 ≤ z.1.2 → ∀ V, InBall H δ V →
      ∀ᶠ y in 𝓝 (z.1,(z.2 • V) z.1), Tested H δ b L y := by
  obtain ⟨d,hd,hm⟩ := nhds_basis_closedBall.eventually_iff.mp ht.eventually_nhds
  have hr : 0 < radius o := by rw [section_radius ho]; norm_num
  have hc : Continuous (fun z : Point × ℝ => (z.1,|z.2| * radius z.1)) :=
    continuous_fst.prodMk (continuous_snd.abs.mul (cont_radius.comp continuous_fst))
  have ht' := hc.tendsto (o,0)
  simp only [abs_zero,zero_mul] at ht'
  filter_upwards [ht'.eventually (closedBall_mem_nhds _ hd),
    (cont_radius.comp continuous_fst).continuousAt.eventually (lt_mem_nhds hr)]
    with z hz hr' hp V hv
  change 0 < radius z.1 at hr'
  have hl : |V z.1| ≤ radius z.1 := by
    have hs := hv.2.2.2 0 (by simp) _ (project_mem hp hr')
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at hs
    rw [← project_value hv.1.2.1 hp hr',abs_mul,abs_of_pos hr']
    exact mul_le_of_le_one_right (le_of_lt hr') hs
  apply hm
  rw [mem_closedBall]
  rw [Prod.dist_eq,max_le_iff,Real.dist_eq,sub_zero] at hz ⊢
  refine ⟨hz.1,?_⟩
  rw [Pi.smul_apply,smul_eq_mul,abs_mul]
  exact (mul_le_mul_of_nonneg_left hl (abs_nonneg _)).trans ((le_abs_self _).trans hz.2)

theorem apply_test {e t : ℝ} (hp : 0 ≤ p.2) (hv : InBall H δ V)
    (ht : ∀ᶠ y in 𝓝 (p,(e • V) p), Tested H δ b L y)
    (hu : OnPath H (e^2) t (H + e • V)) :
    L.eval (e^2) t (e • V) p = 0 ∧
      ∀ W : Profile, InBall H δ W → ¬ Detected H (e^2) t (H + e • V) W →
        L.linear e t V W p = 0 := by
  obtain ⟨hb,ht₀⟩ := ht.self_of_nhds
  have hw := traced_smul hv e
  obtain ⟨hs,hne,hz,hl⟩ := ht₀ hp _ hw rfl
  refine ⟨(hl _ _).trans (hu _ hs hne hz),?_⟩
  intro W hW hD
  let w : ℝ → Profile := fun r => e • V + r • W
  let q : ℝ → Point := fun r => b (p,-w r p)
  have h₀ : w 0 = e • V := by simp [w]
  have ht' : Tendsto (fun r => (p,w r p)) (𝓝 0) (𝓝 (p,(e • V) p)) := by
    have hc : Continuous (fun r => (p,w r p)) := by
      simp only [w,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      fun_prop
    simpa only [h₀] using hc.tendsto 0
  have hq : ContDiffAt ℝ 1 q 0 := by
    have hg : ContDiffAt ℝ 1 (fun r => (p,-w r p)) 0 := by
      simp only [w,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      fun_prop
    have hb' : ContDiffAt ℝ ∞ b (p,-w 0 p) := by rw [h₀]; exact hb
    exact (hb'.of_le (show (1 : WithTop ENat) ≤ ∞ by simp)).comp 0 hg
  have he : ∀ᶠ r in 𝓝 (0:ℝ), 0 ≤ (q r).2 ∧ q r ≠ 0 ∧
      (H + e • V + r • W) (q r) = 0 ∧
      L.eval (e^2+r^2) t (w r) p = residual H (e^2+r^2) t (H + e • V + r • W) (q r) := by
    filter_upwards [ht'.eventually ht] with r h
    obtain ⟨h₁,h₂,h₃,h₄⟩ := h.2 hp (w r) (hw.add (traced_smul hW r)) rfl
    rw [add_assoc]
    exact ⟨h₁,h₂,h₃,h₄ _ _⟩
  have heq : (fun r => L.eval (e^2+r^2) t (w r) p) =ᶠ[𝓝 (0:ℝ)]
      fun r => residual H (e^2+r^2) t (H + e • V + r • W) (q r) :=
    he.mono fun _ h => h.2.2.2
  by_contra hn
  exact hD ⟨q,hq,he.mono (fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩),fun h => hn (heq.deriv_eq.trans h)⟩

theorem transport (H : Profile) (hh : Admissible H) (δ : ℝ) (_hd : 0 < δ)
    (o : Point) (ho : o ∈ unitSection) (_hs : o.2 = 0) (hz : H o = 0)
    (b : Move) (hb : Fiber H δ o b) (L : Law) (hl : Represents L H b o) :
    Equations L H δ o := by
  filter_upwards [test_scales ho (tested_near hh ho hz hb hl)] with z ht hp _ t _ V hv hu
  exact apply_test hp hv (ht hp V hv) hu

end Submission.Obl.Clifford__collarJetBounds.Collar
