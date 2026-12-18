import Mathlib
import Submission.Lib.CliffordSlice
import Submission.Lib.CliffordSlicePositive.Parity
import Submission.Lib.CliffordSlicePositive.Moment

/-! # Integrating one slice certificate over a radial segment

Given `CliffordSlice.Certificate A a b` and a smooth even amplitude whose moments
vanish at the internal endpoints of `[a,b]`, the energy over the segment is
nonnegative, and it is zero only if the amplitude vanishes on the open substrip.

With `λ = r · weight r`, `B = 2r(1-r)`, `M` the moment of `√r F(r,·)` and `g` the
multiplier, the function `T = 2 B λ g M²` has right derivative `2 λ · lower`, which
the certificate bounds by the angular integral `J` of `CliffordEnergy.pair`.
Hence `∫ J - T` is nondecreasing, and `T` vanishes at both ends.
-/
open MeasureTheory Set Filter
open scoped ContDiff Topology
open Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordTriangle
open Submission.Lib.CliffordWindow
open Submission.Lib.CliffordEnergy
open Submission.Lib.CliffordSlice
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordSlicePositive

variable {A F : ℝ × ℝ → ℝ}

/-- Nearest point of the closed strip. -/
def clamp (p : ℝ × ℝ) : ℝ × ℝ := (max 0 (min p.1 1), max (-1) (min p.2 1))

theorem clamp_cont : Continuous clamp := by
  unfold clamp
  fun_prop

theorem clamp_mem (p : ℝ × ℝ) : clamp p ∈ closedStrip :=
  ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩,
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩⟩

theorem clamp_eq {p : ℝ × ℝ} (hp : p ∈ closedStrip) : clamp p = p := by
  obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩ := hp
  simp only [clamp, min_eq_left h2, max_eq_right h1, min_eq_left h4, max_eq_right h3]

/-- Angular integral of the energy density, as a continuous function of the radius. -/
def Jfun (A F : ℝ × ℝ → ℝ) (r : ℝ) : ℝ := ∫ z in (-1:ℝ)..1, pair A F F (clamp (r,z))

theorem Jfun_cont (h : Triangle.Data A) (hf : ContDiff ℝ ∞ F) : Continuous (Jfun A F) := by
  have hc : Continuous fun p : ℝ × ℝ => pair A F F (clamp p) :=
    (pair_cont h hf hf).comp_continuous clamp_cont clamp_mem
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun r z => pair A F F (clamp (r,z))) hc (-1) 1

theorem Jfun_eq (A F : ℝ × ℝ → ℝ) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    ∫ z in Ioo (-1:ℝ) 1, pair A F F (r,z) = Jfun A F r := by
  unfold Jfun
  rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro z hz
  have hm : (r,z) ∈ closedStrip := ⟨hr, ⟨hz.1.le, hz.2.le⟩⟩
  simp only [clamp_eq hm]

theorem Jfun_slice (h : Triangle.Data A) (hf : ContDiff ℝ ∞ F)
    (he : ∀ r z : ℝ, F (r,-z) = F (r,z)) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    Jfun A F r = 2 * (r * weight r) * slice A r (sliceV F r) (sliceN F r) := by
  rw [← Jfun_eq A F hr]
  have hc : ContinuousOn (fun z : ℝ => pair A F F (r,z)) (Icc (-1) 1) :=
    (pair_cont h hf hf).comp (continuous_const.prodMk continuous_id).continuousOn
      (fun z hz => ⟨hr,hz⟩)
  rw [integral_even hc (fun z hz => pair_even h hf he ⟨hr,hz⟩)]
  have e : ∫ z in Ioo (0:ℝ) 1, pair A F F (r,z) =
      r * weight r * slice A r (sliceV F r) (sliceN F r) := by
    unfold slice
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro z _
    change r * weight r * hess (base A (r,z)) (vel F (r,z)) (vel F (r,z)) =
      r * weight r * hess (base A (r,z)) (0, sliceV F r z, sliceN F r z, deriv (sliceV F r) z)
        (0, sliceV F r z, sliceN F r z, deriv (sliceV F r) z)
    rw [slice_vel hf]
  rw [e]
  ring

/-- The boundary term of the radial integration. -/
def Tfun (g : ℝ → ℝ) (F : ℝ × ℝ → ℝ) (s : ℝ) : ℝ := 2 * Lam s * g s * (Mfun F s)^2

theorem Tfun_deriv (hf : ContDiff ℝ ∞ F) {g : ℝ → ℝ} {r d : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hd : HasDerivWithinAt g d (Ici r) r) :
    HasDerivWithinAt (Tfun g F)
      (2 * (r * weight r) * lower r (g r) d (sliceV F r) (sliceN F r)) (Ici r) r := by
  have hL := (Lam_deriv hr1).hasDerivWithinAt (s := Ici r)
  have hM := (Mfun_deriv hf hr0).hasDerivWithinAt (s := Ici r)
  have hprod := ((hL.const_mul 2).fun_mul hd).fun_mul (hM.fun_pow 2)
  refine hprod.congr_deriv ?_
  unfold lower
  rw [moment_eq, ← transport_eq F hr0]
  simp only [Lam]
  push_cast
  ring

theorem sliceIntegral (h : Triangle.Data A) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hc : Certificate A a b) (hf : ContDiff ℝ ∞ F) (he : ∀ r z : ℝ, F (r,-z) = F (r,z))
    (h0 : a = 0 ∨ moment a (fun z => Real.sqrt a * F (a,z)) = 0)
    (h1 : b = 1 ∨ moment b (fun z => Real.sqrt b * F (b,z)) = 0) :
    0 ≤ (∫ r in Ioo a b, ∫ z in Ioo (-1:ℝ) 1, pair A F F (r,z)) ∧
      ((∫ r in Ioo a b, ∫ z in Ioo (-1:ℝ) 1, pair A F F (r,z)) = 0 →
        ∀ r ∈ Ioo a b, ∀ z ∈ Ioo (-1:ℝ) 1, F (r,z) = 0) := by
  obtain ⟨g,hg,hcert⟩ := hc
  have hint : ∫ r in Ioo a b, ∫ z in Ioo (-1:ℝ) 1, pair A F F (r,z) =
      ∫ r in a..b, Jfun A F r := by
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro r hr
    exact Jfun_eq A F ⟨ha.trans hr.1.le, hr.2.le.trans hb⟩
  rw [hint]
  have hJ := Jfun_cont (A := A) h hf
  have hTc : ContinuousOn (Tfun g F) (Icc a b) :=
    ((continuousOn_const.mul Lam_cont.continuousOn).mul hg).mul
      ((Mfun_cont hf).continuousOn.pow 2)
  have hTa : Tfun g F a = 0 := by
    rcases h0 with rfl | h0
    · simp [Tfun, Lam]
    · have hm : Mfun F a = 0 := by rw [← moment_eq]; exact h0
      simp [Tfun, hm]
  have hTb : Tfun g F b = 0 := by
    rcases h1 with rfl | h1
    · simp [Tfun, Lam]
    · have hm : Mfun F b = 0 := by rw [← moment_eq]; exact h1
      simp [Tfun, hm]
  have key : ∀ r ∈ Ioo a b, ∃ t' : ℝ, HasDerivWithinAt (Tfun g F) t' (Ici r) r ∧
      t' ≤ Jfun A F r ∧ (t' = Jfun A F r → ∀ z ∈ Ioo (0:ℝ) 1, F (r,z) = 0) := by
    intro r hr
    have hr0 : 0 < r := ha.trans_lt hr.1
    have hr1 : r < 1 := hr.2.trans_le hb
    obtain ⟨d,hd,hin⟩ := hcert r hr
    obtain ⟨hle,heq⟩ := hin (sliceV F r) (sliceN F r) (sliceV_smooth hf r) (sliceN_cont hf r)
    have hlam : 0 < r * weight r := mul_pos hr0 (weight_pos hr1)
    have hJs := Jfun_slice h hf he (r := r) ⟨hr0.le, hr1.le⟩
    refine ⟨2 * (r * weight r) * lower r (g r) d (sliceV F r) (sliceN F r),
      Tfun_deriv hf hr0 hr1 hd, ?_, ?_⟩
    · rw [hJs]
      exact mul_le_mul_of_nonneg_left hle (by positivity)
    · intro ht z hz
      rw [hJs] at ht
      have hsl : slice A r (sliceV F r) (sliceN F r) =
          lower r (g r) d (sliceV F r) (sliceN F r) :=
        (mul_left_cancel₀ (by positivity : (2 * (r * weight r)) ≠ 0) ht).symm
      have hv : Real.sqrt r * F (r,z) = 0 := heq hsl z hz
      exact (mul_eq_zero.mp hv).resolve_left (Real.sqrt_pos.mpr hr0).ne'
  have step : ∀ x y : ℝ, a < x → x ≤ y → y < b →
      Tfun g F y - Tfun g F x ≤ ∫ s in x..y, Jfun A F s := by
    intro x y hx hxy hy
    classical
    let T' : ℝ → ℝ := fun r => if hr : r ∈ Ioo a b then Classical.choose (key r hr) else 0
    have hT' : ∀ r (hr : r ∈ Ioo a b),
        HasDerivWithinAt (Tfun g F) (T' r) (Ici r) r ∧ T' r ≤ Jfun A F r := by
      intro r hr
      simp only [T', hr, ↓reduceDIte]
      exact ⟨(Classical.choose_spec (key r hr)).1, (Classical.choose_spec (key r hr)).2.1⟩
    have hsub : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.le hy.le
    have hIco : ∀ r ∈ Ico x y, r ∈ Ioo a b := fun r hr => ⟨hx.trans_le hr.1, hr.2.trans hy⟩
    have hB : ∀ r, HasDerivAt (fun s => Tfun g F x + ∫ t in x..s, Jfun A F t) (Jfun A F r) r :=
      fun r => ((hJ.integral_hasStrictDerivAt x r).hasDerivAt).const_add (Tfun g F x)
    have hfin := image_le_of_deriv_right_le_deriv_boundary (f := Tfun g F) (f' := T')
      (a := x) (b := y) (hTc.mono hsub) (fun r hr => (hT' r (hIco r hr)).1)
      (B := fun s => Tfun g F x + ∫ t in x..s, Jfun A F t) (B' := Jfun A F)
      (by simp)
      (fun r _ => (hB r).continuousAt.continuousWithinAt)
      (fun r _ => (hB r).hasDerivWithinAt)
      (fun r hr => (hT' r (hIco r hr)).2)
      (right_mem_Icc.mpr hxy)
    linarith
  set P : ℝ → ℝ := fun s => (∫ t in a..s, Jfun A F t) - Tfun g F s with hP
  have hPc : ContinuousOn P (Icc a b) := by
    have hc1 : Continuous fun s => ∫ t in a..s, Jfun A F t :=
      continuous_iff_continuousAt.mpr fun s =>
        (hJ.integral_hasStrictDerivAt a s).hasDerivAt.continuousAt
    exact hc1.continuousOn.sub hTc
  have hPm : ∀ x y : ℝ, a < x → x ≤ y → y < b → P x ≤ P y := by
    intro x y hx hxy hy
    have h2 := step x y hx hxy hy
    have h3 : (∫ t in a..y, Jfun A F t) - ∫ t in a..x, Jfun A F t = ∫ t in x..y, Jfun A F t :=
      intervalIntegral.integral_interval_sub_left (hJ.intervalIntegrable _ _)
        (hJ.intervalIntegrable _ _)
    simp only [hP]
    linarith
  have hPa : P a = 0 := by simp [hP, hTa]
  have hPb : P b = ∫ r in a..b, Jfun A F r := by simp [hP, hTb]
  have hleft : ∀ y ∈ Ioo a b, P a ≤ P y := by
    intro y hy
    have hcl : a ∈ closure (Ioo a y) := by
      rw [closure_Ioo hy.1.ne]
      exact left_mem_Icc.mpr hy.1.le
    refine ContinuousWithinAt.closure_le hcl ?_ continuousWithinAt_const
      (fun x hx => hPm x y hx.1 hx.2.le hy.2)
    exact (hPc a (left_mem_Icc.mpr hab.le)).mono
      (fun x hx => ⟨hx.1.le, hx.2.le.trans hy.2.le⟩)
  have hright : ∀ x ∈ Ioo a b, P x ≤ P b := by
    intro x hx
    have hcl : b ∈ closure (Ioo x b) := by
      rw [closure_Ioo hx.2.ne]
      exact right_mem_Icc.mpr hx.2.le
    refine ContinuousWithinAt.closure_le hcl continuousWithinAt_const ?_
      (fun y hy => hPm x y hx.1 hy.1.le hy.2)
    exact (hPc b (right_mem_Icc.mpr hab.le)).mono
      (fun y hy => ⟨hx.1.le.trans hy.1.le, hy.2.le⟩)
  have hmid : (a+b)/2 ∈ Ioo a b := by constructor <;> linarith
  constructor
  · have e1 := hleft _ hmid
    have e2 := hright _ hmid
    linarith
  · intro hzero r hr z hz
    have hPzero : ∀ s ∈ Ioo a b, P s = 0 := by
      intro s hs
      have e1 := hleft s hs
      have e2 := hright s hs
      linarith
    obtain ⟨t',ht',_,hstrict⟩ := key r hr
    have hPd : HasDerivWithinAt P (Jfun A F r - t') (Ici r) r :=
      ((hJ.integral_hasStrictDerivAt a r).hasDerivAt.hasDerivWithinAt).sub ht'
    have hPd' : HasDerivWithinAt P (Jfun A F r - t') (Ico r b) r := hPd.mono Ico_subset_Ici_self
    have hP0 : HasDerivWithinAt P 0 (Ico r b) r :=
      (hasDerivWithinAt_const r (Ico r b) (0:ℝ)).congr
        (fun s hs => hPzero s ⟨hr.1.trans_le hs.1, hs.2⟩) (hPzero r hr)
    have huniq : UniqueDiffWithinAt ℝ (Ico r b) r := (uniqueDiffOn_Ico r b) r ⟨le_rfl, hr.2⟩
    have heq0 : Jfun A F r - t' = 0 := huniq.eq_deriv _ hPd' hP0
    have hzpos := hstrict (by linarith)
    have hall : ∀ z ∈ Icc (0:ℝ) 1, F (r,z) = 0 := by
      have hcl : IsClosed {z : ℝ | F (r,z) = 0} :=
        isClosed_eq (hf.continuous.comp (continuous_const.prodMk continuous_id)) continuous_const
      have hsub : closure (Ioo (0:ℝ) 1) ⊆ {z : ℝ | F (r,z) = 0} :=
        closure_minimal (fun z hz => hzpos z hz) hcl
      rw [closure_Ioo (by norm_num)] at hsub
      exact hsub
    by_cases hz0 : 0 ≤ z
    · exact hall z ⟨hz0, hz.2.le⟩
    · have e := hall (-z) ⟨by linarith, by linarith [hz.1]⟩
      rw [he] at e
      exact e

/-- The statement drafted as `Clifford.triangleSliceIntegral` in the split of o042 (x0128, 04246f6). -/
theorem triangleSliceIntegral : ∀ A : Submission.Lib.CliffordAngular.Angular.Function2, Submission.Lib.CliffordTriangle.Triangle.Data A → ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → Submission.Lib.CliffordSlice.Certificate A a b → ∀ F : Submission.Lib.CliffordAngular.Angular.Function2, ContDiff ℝ ((⊤ : ENat) : WithTop ENat) F → (∀ r z : ℝ, F (r,-z) = F (r,z)) → (a = 0 ∨ Submission.Lib.CliffordSlice.moment a (fun z => Real.sqrt a * F (a,z)) = 0) → (b = 1 ∨ Submission.Lib.CliffordSlice.moment b (fun z => Real.sqrt b * F (b,z)) = 0) → 0 ≤ (∫ r in Set.Ioo a b, ∫ z in Set.Ioo (-1:ℝ) 1, Submission.Lib.CliffordEnergy.pair A F F (r,z)) ∧ ((∫ r in Set.Ioo a b, ∫ z in Set.Ioo (-1:ℝ) 1, Submission.Lib.CliffordEnergy.pair A F F (r,z)) = 0 → ∀ r ∈ Set.Ioo a b, ∀ z ∈ Set.Ioo (-1:ℝ) 1, F (r,z) = 0) :=
  fun _ h _ _ ha hab hb hc _ hf he h0 h1 => sliceIntegral h ha hab hb hc hf he h0 h1

end Submission.Lib.CliffordSlicePositive
