import Submission.Lib.CliffordStripMass

/-! # A closed budget for cumulative motion in the weighted strip integral -/
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
open Submission.Lib.CliffordAngular.Angular (Function2)
open Submission.Lib.CliffordWindow (strip)
open Submission.Lib.CliffordStripDrive (mass)
open Submission.Lib.CliffordStripTrials (domain)
open Submission.Lib.CliffordStripMass
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianProfile.Drive.Cost

variable {V W : Function2} {a b : ℝ}

theorem cone (p : Point) (hp : p ∈ strip) : (p.1,p.1*p.2) ∈ domain := by
  refine ⟨?_,hp.1.2.le⟩
  rw [abs_mul,abs_of_pos hp.1.1]
  exact mul_le_of_le_one_right hp.1.1.le (abs_le.mpr ⟨hp.2.1.le,hp.2.2.le⟩)

theorem agree (h : EqOn V W domain) : mass V = mass W := by
  rw [mass_eq,mass_eq]
  apply setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
  exact fun p hp => by rw [density,density,h (cone p hp)]

theorem add (hv : Continuous V) (hw : Continuous W)
    (ha : 0 < a) (hb : 0 < b) (hV : mass V ≤ a^2) (hW : mass W ≤ b^2) :
    mass (V+W) ≤ (a+b)^2 := by
  have h : (a*b) * mass (V+W) + mass (b • V - a • W) =
      ((a+b)*b) * mass V + ((a+b)*a) * mass W := by
    simp only [mass_eq,← integral_const_mul]
    rw [← integral_add ((integrable (hv.add hw)).const_mul _)
      (integrable ((hv.const_smul _).sub (hw.const_smul _))),
      ← integral_add ((integrable hv).const_mul _) ((integrable hw).const_mul _)]
    apply setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
    intro p _
    simp only [density,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  apply le_of_mul_le_mul_left _ (mul_pos ha hb)
  linarith only [h,nonneg (b • V - a • W),
    mul_le_mul_of_nonneg_left hV (show 0 ≤ (a+b)*b by positivity),
    mul_le_mul_of_nonneg_left hW (show 0 ≤ (a+b)*a by positivity)]

theorem small (hb : 0 < b) :
    ∃ d : ℝ, 0 < d ∧ ∀ V : Function2, Continuous V → (∀ p ∈ domain, |V p| ≤ d) →
       mass V ≤ b^2 := by
  let d := b / (1+Real.sqrt (mass (fun _ => 1)))
  have hd : 0 < d := by unfold d; positivity
  refine ⟨d,hd,fun V hv he => ?_⟩
  have hu : mass V ≤ mass (d • (fun _ => (1:ℝ) : Function2)) := by
    rw [mass_eq,mass_eq]
    apply setIntegral_mono_on (integrable hv) (integrable (continuous_const.const_smul d))
      (measurableSet_Ioo.prod measurableSet_Ioo)
    intro p hp
    have h (W : Function2) : density W p = density (fun _ => 1) p * W (p.1,p.1*p.2)^2 := by
      unfold density
      ring
    rw [h V,h (d • _),Pi.smul_apply,smul_eq_mul,mul_one]
    refine mul_le_mul_of_nonneg_left (sq_le_sq.mpr ?_) (density_nonneg _ hp)
    rw [abs_of_pos hd]
    exact he _ (cone p hp)
  rw [mass_smul] at hu
  apply hu.trans
  have h := (div_mul_cancel₀ b (show 1+Real.sqrt (mass (fun _ => 1)) ≠ 0 by positivity))
  change d * _ = b at h
  rw [← Real.sq_sqrt (nonneg (fun _ => 1)),← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

theorem below {ι : Type} {l : Filter ι} {u : ι → Function2} (hu : ∀ i, Continuous (u i))
    (hv : Continuous V) (ht : TendstoUniformlyOn u V l domain)
    (ha : 0 < a) (hV : mass V < a^2) :
    ∀ᶠ i in l, mass (u i) ≤ a^2 := by
  have hh := (Real.sqrt_lt (nonneg V) ha.le).mpr hV
  obtain ⟨r,hr,hr'⟩ := exists_between hh
  have hr₀ := (Real.sqrt_nonneg _).trans_lt hr
  obtain ⟨d,hd,h⟩ := small (sub_pos.mpr hr')
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht d hd] with i hi
  have he := add hv ((hu i).sub hv) hr₀ (sub_pos.mpr hr')
    ((Real.sqrt_le_left hr₀.le).mp hr.le) (h _ ((hu i).sub hv) (fun p hp => by
      simpa only [Pi.sub_apply,← Real.dist_eq,dist_comm] using (hi p hp).le))
  rwa [add_sub_cancel,add_sub_cancel] at he

theorem closed {ι : Type} {l : Filter ι} [l.NeBot] {u : ι → Function2} {r : ι → ℝ}
    (hu : ∀ i, Continuous (u i)) (hv : Continuous V) (ht : TendstoUniformlyOn u V l domain)
    (hr : ∀ i, 0 < r i) (hr' : Tendsto r l (𝓝 a))
    (he : ∀ i, mass (u i) ≤ r i ^ 2) : mass V ≤ a^2 := by
  have h (b : ℝ) (hb : 0 < b) : mass V ≤ (a+b)^2 := by
    obtain ⟨d,hd,h⟩ := small hb
    apply ge_of_tendsto ((hr'.add_const b).pow 2)
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht d hd] with i hi
    have he' := add (hu i) (hv.sub (hu i)) (hr i) hb (he i)
      (h _ (hv.sub (hu i)) (fun p hp => by
        simpa only [Pi.sub_apply,← Real.dist_eq,dist_comm] using (hi p hp).le))
    rwa [add_sub_cancel] at he'
  have ht' : Tendsto (fun b : ℝ => (a+b)^2) (𝓝[>] 0) (𝓝 ((a+0)^2)) :=
    ((tendsto_const_nhds (x := a)).add (tendsto_id.mono_left nhdsWithin_le_nhds)).pow 2
  rw [add_zero] at ht'
  exact ge_of_tendsto ht' (eventually_mem_nhdsWithin.mono fun _ hb => h _ hb)

end Submission.Obl.Clifford__gaussianProfile.Drive.Cost
