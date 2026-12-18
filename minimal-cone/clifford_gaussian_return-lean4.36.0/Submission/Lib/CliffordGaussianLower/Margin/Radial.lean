import Submission.Lib.CliffordGaussianLower.Margin.Angular
import Submission.Lib.CliffordGaussianLower.Fields
import Submission.Lib.CliffordSlicePositive

/-! # Radial integration with an explicit mass estimate

The multiplier has one-sided derivatives at the internal joins. Use a
right derivative comparison on every interval ending at the upper
endpoint and approach the lower endpoint by continuity. -/

open MeasureTheory Set Filter
open scoped ContDiff Topology
open Submission.Lib.CliffordAngular.Angular (Function2)
open Submission.Lib.CliffordEnergy
open Submission.Lib.CliffordWindow
open Submission.Lib.CliffordSlice
open Submission.Lib.CliffordSlicePositive
open Submission.Lib.CliffordTriangle
open Submission.Lib.CliffordGaussianLower.Taylor (reserve Strong)
open Submission.Lib.CliffordGaussianLower.Road
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordGaussianLower.Margin

variable {A F : Function2} {a b : ℝ}

theorem compare_right {T J : ℝ → ℝ} (hab : a < b) (hT : ContinuousOn T (Icc a b))
    (hJ : Continuous J)
    (h : ∀ x ∈ Ioo a b, ∃ d, HasDerivWithinAt T d (Ici x) x ∧ d ≤ J x) :
    T b - T a ≤ ∫ r in a..b, J r := by
  let P (x : ℝ) := ∫ r in a..x, J r
  have dp (x : ℝ) : HasDerivAt P (J x) x := (hJ.integral_hasStrictDerivAt a x).hasDerivAt
  have hp : Continuous P := continuous_iff_continuousAt.mpr fun x => (dp x).continuousAt
  have hstep : ∀ x ∈ Ioc a b, T b ≤ T x - P x + P b := by
    intro x hx
    have he (r : ℝ) (hr : r ∈ Ico x b) := h r ⟨hx.1.trans_le hr.1, hr.2⟩
    choose! d hd hd' using he
    refine image_le_of_deriv_right_le_deriv_boundary (a := x) (b := b)
      (hT.mono (Icc_subset_Icc_left hx.1.le)) hd (B := fun y => T x-P x+P y)
      (B' := J) (by simp) (continuous_const.add hp).continuousOn
      (fun y _ => ((dp y).const_add _).hasDerivWithinAt) hd' (right_mem_Icc.mpr hx.2)
  have hu : T b ≤ T a - P a + P b := by
    apply le_on_closure (f := fun _ => T b) (g := fun x => T x-P x+P b) hstep continuousOn_const
    · rw [closure_Ioc hab.ne]
      exact (hT.sub hp.continuousOn).add continuousOn_const
    · rw [closure_Ioc hab.ne]; exact left_mem_Icc.mpr hab.le
  have hz : P a = 0 := by simp [P]
  change T b-T a ≤ P b
  linarith

def massSlice (F : Function2) (r : ℝ) := 2*(r*weight r)*angularMass (sliceV F r)

theorem massSlice_cont (hf : Continuous F) : Continuous (massSlice F) := by
  have hc : Continuous (fun p : ℝ × ℝ => (p.2*(Real.sqrt p.1*F p))^2) :=
    (continuous_snd.mul (continuous_fst.sqrt.mul hf)).pow 2
  have h : Continuous (fun r => ∫ z in (0:ℝ)..1, (z*sliceV F r z)^2) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun r z => (z*sliceV F r z)^2) hc 0 1
  simp only [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo] at h
  exact (continuous_const.mul (continuous_id.mul weight_cont)).mul h

def excess (A F : Function2) (r : ℝ) := Jfun A F r - reserve * massSlice F r

theorem excess_cont (hA : Triangle.Data A) (hf : ContDiff ℝ ∞ F) : Continuous (excess A F) :=
  (Jfun_cont hA hf).sub (continuous_const.mul (massSlice_cont hf.continuous))

theorem find_frame {fs : List Frame} {cs : List Cell} (hs : List.Forall₂ Strong fs cs)
    (he : edges fs cs) {c : Cell} (hc : c ∈ cs) :
    ∃ f, Strong f c ∧ f.check c := by
  induction hs with
  | nil => simp at hc
  | @cons f q fs cs hf _ ih =>
    simp only [edges,Bool.and_eq_true] at he
    rcases List.mem_cons.mp hc with h|h
    · subst c; exact ⟨f,hf,he.1⟩
    · exact ih he.2 h

theorem nonneg_piece {i j : ℤ} {fs : List Frame} {cs : List Cell}
    (hc : supports i j cs) (hs : List.Forall₂ Strong fs cs) (he : edges fs cs)
    (hi : a = (i:ℝ)/55000) (hj : b = (j:ℝ)/55000) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hA : Triangle.Data A) (hw : Window A)
    (hf : ContDiff ℝ ∞ F) (hev : ∀ r z : ℝ, F (r,-z) = F (r,z))
    (hma : a = 0 ∨ Mfun F a = 0) (hmb : b = 1 ∨ Mfun F b = 0) :
    0 ≤ ∫ r in a..b, excess A F r := by
  obtain ⟨g,hg,hd⟩ := multiplier hc hi hj hb
  have ht : ContinuousOn (Tfun g F) (Icc a b) :=
    ((continuousOn_const.mul Lam_cont.continuousOn).mul hg).mul
      ((Mfun_cont hf).continuousOn.pow 2)
  have hta : Tfun g F a = 0 := by
    rcases hma with rfl|hm
    · simp [Tfun,Lam]
    · simp [Tfun,hm]
  have htb : Tfun g F b = 0 := by
    rcases hmb with rfl|hm
    · simp [Tfun,Lam]
    · simp [Tfun,hm]
  rw [show (0:ℝ) = Tfun g F b - Tfun g F a by rw [htb,hta,sub_self]]
  apply compare_right hab ht (excess_cont hA hf)
  intro r hr
  obtain ⟨c,hm,hrc,d,hg',hh⟩ := hd r hr
  obtain ⟨f,hf',hf''⟩ := find_frame hs he hm
  have hr0 := ha.trans_lt hr.1
  have hr1 := hr.2.trans_le hb
  have h := angular hA hw hf' hf'' hrc hr0 hr1 hh (sliceV_smooth hf r) (sliceN_cont hf r)
  refine ⟨_, Tfun_deriv hf hr0 hr1 hg',?_⟩
  rw [excess,Jfun_slice hA hf hev ⟨hr0.le,hr1.le⟩,massSlice]
  have hp : 0 ≤ 2*(r*weight r) := mul_nonneg (by norm_num)
    (mul_pos hr0 (weight_pos hr1)).le
  linarith only [mul_le_mul_of_nonneg_left h hp]

end Submission.Lib.CliffordGaussianLower.Margin
