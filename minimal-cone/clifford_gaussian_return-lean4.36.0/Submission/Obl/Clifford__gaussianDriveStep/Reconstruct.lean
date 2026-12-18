import Submission.Obl.Clifford__gaussianDriveStep.Pullback
import Submission.Obl.Clifford__stripDrivenStep.Step
import Submission.Obl.Clifford__triangleFirstBound.Bounds

/-! Reconstruct the amplitude by solving for its normalized increment.
The first parameter is the actual step, the second labels the driving functions. -/
open Filter Set
open scoped Topology ContDiff
open Submission.Lib
open Submission.Lib.CliffordSupport.Quadratic
open Submission.Lib.CliffordAngular.Angular (dt)
open Submission.Lib.CliffordStripTrials (domain)
open Submission.Lib.CliffordStripDrive
open Submission.Lib.CliffordTriangle.Triangle (chart)
open Submission.Lib.CliffordStrip (Signed Regular strip)
open Submission.Lib.CliffordAngularProfile (change total change_angular change_domain)
open Submission.Lib.CliffordCenterDrive (normSq operator)
open Submission.Lib.CliffordWindowChart (compact)
open Submission.Obl.Clifford__stripDrivenStep
  (Family implicit_even moved moved_zero moved_sm moved_amp rev)
open Submission.Obl.Clifford__stripDrivenStep.Graph (ratio)
open Submission.Obl.Clifford__triangleFirstBound
  (atHeight sample slope slope_mul forcing forcing_mul Reciprocal chart_mem)
open Submission.Obl.Clifford__interiorJetBounds.ChartEqn (fd_param)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianDriveStep

variable {A G U : Shape} {m : Triple → ℝ} {F : ℝ × Triple → ℝ} {Z : Family}

structure EvenDrive (F : ℝ × Triple → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ F
  even : ∀ s r q d, F (s,r,-q,d) = F (s,r,q,d)

theorem EvenDrive.solve (h : EvenDrive F) :
    ∃ Z : Family, ContDiff ℝ ∞ (Function.uncurry Z) ∧ (∀ z, Amplitude (Z z)) ∧
      (∀ p ∈ domain, Z 0 p = F (0,atHeight p 0)) ∧
      ∀ p ∈ domain, ∀ᶠ x : Pair × Pair in 𝓝 (0,p),
        Z x.1 x.2 = F (x.1.2,atHeight x.2 (x.1.1 * Z x.1 x.2)) := by
  let E := fun x : (Pair × Pair) × ℝ =>
    x.2 - F (x.1.1.2,atHeight x.1.2 (x.1.1.1*x.2))
  let g := fun p => F (0,atHeight p 0)
  have he : ContDiff ℝ ∞ E := by
    unfold E atHeight
    have := h.smooth
    fun_prop
  have hg : Amplitude g := ⟨h.smooth.comp (contDiff_const.prodMk
    Submission.Obl.Clifford__triangleFirstBound.smooth_height),fun r q => h.even _ _ _ _⟩
  have hr (z p : Pair) (b : ℝ) : E ((z,rev p),b) = E ((z,p),b) := by
    simp only [E,rev,atHeight,h.even]
  have h0 (p : Pair) (_ : p ∈ domain) (b : ℝ) : E ((0,p),b) = b - g p := by simp [E,g]
  obtain ⟨Z,hz,ha,hv,hs⟩ := implicit_even he hg hr h0
  exact ⟨Z,hz,ha,hv,fun p hp => (hs p hp).mono fun _ he => sub_eq_zero.mp he⟩

theorem match_height (h : Chart A G) (hu : Signed U) (p : Pair) (a v : ℝ)
    (hi : m (atHeight p (a*v)) * slope A G (atHeight p (a*v)) = 1)
    (hv : v = forcing A U m (atHeight p (a*v))) :
    (G - a • U) (sample A (atHeight p (a*v))) = p.2 * (1-p.1*(A p+a*v)^2) := by
  have ht := forcing_mul hu hi
  rw [← hv] at ht
  dsimp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination -slope_mul h.reg.toSigned h.eq p (a*v) + a * ht

theorem family_slope (h : Chart A G) (hz : ContDiff ℝ ∞ (Function.uncurry Z)) :
    ContDiff ℝ ∞ (fun x : Pair × Pair => dt (T (moved A Z x.1)) x.2) := by
  have ht : ContDiff ℝ ∞ (Function.uncurry (fun z => T (moved A Z z))) :=
    contDiff_snd.snd.mul (moved_sm h.data.smooth hz)
  exact contDiff_iff_contDiffAt.mpr fun x =>
    (fd_param (p := x) ht.contDiffAt).clm_apply contDiffAt_const

theorem recover (h : Chart A G) (hm : Reciprocal A G m) (hf : EvenDrive F) :
    ∃ Z : Family, ContDiff ℝ ∞ (Function.uncurry Z) ∧ (∀ z, Amplitude (Z z)) ∧
      (∀ p ∈ domain, Z 0 p = F (0,atHeight p 0)) ∧
      ∀ᶠ z in 𝓝 (0 : Pair), ∀ U : Shape, Signed U →
        (∀ x, F (z.2,x) = forcing A U m x) →
        ∀ p ∈ domain,
          chart (moved A Z z) p ∈ strip (G - z.1 • U) ∧
          ∀ f t, defect 1 f t (moved A Z z) p = ratio (moved A Z z) p ^ 3 *
            operator f t (G - z.1 • U) (chart (moved A Z z) p) := by
  obtain ⟨Z,hz,ha,h0,he⟩ := hf.solve
  have hA : Amplitude A := ⟨h.data.smooth,h.data.even⟩
  have hb (z : Pair) := moved_amp hA ha z
  have hc : Continuous (fun x : Pair × Pair => moved A Z x.1 x.2) :=
    (moved_sm h.data.smooth hz).continuous
  let L (x : Pair × Pair) := atHeight x.2 (x.1.1 * Z x.1 x.2)
  have hl : Continuous L := continuous_snd.fst.prodMk
    (continuous_snd.snd.prodMk (continuous_fst.fst.mul hz.continuous))
  have hs : ∀ᶠ z in 𝓝 (0:Pair), ∀ p ∈ domain,
      0 < moved A Z z p ∧ |p.2| * (moved A Z z p)^2 < 1 ∧
      0 < dt (T (moved A Z z)) p ∧
      ∀ᶠ y in 𝓝 p, m (L (z,y)) * slope A G (L (z,y)) = 1 ∧
        Z z y = F (z.2,L (z,y)) := by
    apply compact.eventually_forall_of_forall_eventually
    intro p hp
    obtain ⟨c,hc',hc''⟩ := h.data.bound
    have h₁ : 0 < moved A Z 0 p := by rw [moved_zero]; exact hc'.trans_le (hc'' p)
    have h₂ : |p.2| * (moved A Z 0 p)^2 < 1 := by
      rw [moved_zero]; exact h.data.upper _ _ hp.1 hp.2
    have h₃ : 0 < dt (T (moved A Z 0)) p := by rw [moved_zero]; exact h.data.slope _
    have hinv := hl.tendsto (0,p)
    rw [show L (0,p) = atHeight p 0 by simp [L]] at hinv
    filter_upwards [(hc.tendsto (0,p)).eventually (lt_mem_nhds h₁),
      ((continuous_snd.snd.abs.mul (hc.pow 2)).tendsto (0,p)).eventually (gt_mem_nhds h₂),
      ((family_slope h hz).continuous.tendsto (0,p)).eventually (lt_mem_nhds h₃),
      ((hinv.eventually (hm.inverse p hp)).and (he p hp)).eventually_nhds] with x ha' hb' ht h'
    exact ⟨ha',hb',ht,(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h'⟩
  refine ⟨Z,hz,ha,h0,?_⟩
  filter_upwards [hs] with z hy U hu hf' p hp
  have hgood : Good (moved A Z z) := ⟨(hb z).1,(hb z).2,
    fun r q hq hr => (hy (r,q) ⟨hq,hr⟩).1,fun r q hq hr => (hy (r,q) ⟨hq,hr⟩).2.1⟩
  have hmatch : (G - z.1 • U) ∘ chart (moved A Z z) =ᶠ[𝓝 p] D (moved A Z z) := by
    filter_upwards [(hy p hp).2.2.2] with y h'
    exact match_height h hu y z.1 (Z z y) h'.1 (h'.2.trans (hf' _))
  refine ⟨⟨hp.2,?_⟩,pull (hb z).1 (h.reg.smooth.sub (hu.smooth.const_smul z.1))
    hmatch hp (hy p hp).2.2.1⟩
  change |((G - z.1 • U) ∘ chart (moved A Z z)) p| ≤ _
  rw [hmatch.eq_of_nhds]
  exact chart_mem hgood hp

end Submission.Obl.Clifford__gaussianDriveStep
