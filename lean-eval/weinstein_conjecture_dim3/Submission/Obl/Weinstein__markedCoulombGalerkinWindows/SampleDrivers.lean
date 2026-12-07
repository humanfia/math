-- Adapted from this LOT tree, o070/x0171 at deb4397, SampleDrivers.lean.
-- Adapted from this LOT tree, o060/795133c at 795133c, SampleDrivers.lean.
-- Adapted from this LOT tree, o060/x0156 at 97ddc20, SampleDrivers.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CappedProfile

/-! # A common continuous square of drivers for a finite set of physical samples -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CappedProfile

open Set
open scoped ContDiff

variable {Q : Type*} [Fintype Q] (r : Q → ℝ)

/-- The first half of the parameter interval turns on the perturbation at unit coupling.
The second half contains every prescribed sample with the perturbation fully on. -/
def width := 1+∑ q, |r q-1|

theorem width_pos : 0 < width r := by unfold width; positivity

theorem sample_bound (q : Q) : r q-1 ≤ width r := by
  classical
  have h := Finset.single_le_sum (f := fun q => |r q-1|) (fun q _ => abs_nonneg (r q-1)) (Finset.mem_univ q)
  unfold width
  linarith only [h,le_abs_self (r q-1)]

def sampleTime (hr : ∀ q, 1 ≤ r q) (q : Q) : unitInterval :=
  ⟨(1+(r q-1)/width r)/2,by
    have h : 0 ≤ (r q-1)/width r := div_nonneg (sub_nonneg.mpr (hr q)) (width_pos r).le
    have k : (r q-1)/width r ≤ 1 := (div_le_one (width_pos r)).mpr (sample_bound r q)
    constructor <;> linarith⟩

def interpolation (s : unitInterval) := min (2*(s:ℝ)) 1

def coupling (s : unitInterval) := 1 + width r * max 0 (2*(s:ℝ)-1)

def coefficients (L μ : ℝ) (p : unitInterval × unitInterval) : ℝ × ℝ × ℝ :=
  (interpolation p.2,coupling r p.2,μ*Real.exp (L*((p.1:ℝ)-1)))

-- From this LOT tree, o063/x0159, SampleDrivers.lean at 5d40615 (from o060/x0156 at 4daffe9).
/-- Uniform coefficient bounds on every driven leg, including the parameter slides. -/
theorem blend_coefficients {L μ : ℝ} (hL : 0 ≤ L) (hμ : 0 ≤ μ)
    (p q : unitInterval × unitInterval) (t : ℝ) :
    let d := blend (coefficients r L μ p) (coefficients r L μ q) t
    d.1 ∈ Icc 0 1 ∧ d.2.1 ∈ Icc 1 (1+width r) ∧ d.2.2 ∈ Icc 0 μ := by
  have mix {a b u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
      (1-step t)*u+step t*v ∈ Icc a b := by
    have ht := range_step t
    constructor
    · nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hu.1),
        mul_nonneg ht.1 (sub_nonneg.mpr hv.1)]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hu.2),
        mul_nonneg ht.1 (sub_nonneg.mpr hv.2)]
  have hi (v : unitInterval) : interpolation v ∈ Icc 0 1 :=
    ⟨le_min (mul_nonneg (by norm_num) v.property.1) zero_le_one,min_le_right ..⟩
  have hc (v : unitInterval) : coupling r v ∈ Icc 1 (1+width r) := by
    have h : max 0 (2*(v:ℝ)-1) ≤ 1 := max_le zero_le_one (by linarith [v.property.2])
    unfold coupling
    constructor
    · exact le_add_of_nonneg_right (mul_nonneg (width_pos r).le (le_max_left ..))
    · simpa using add_le_add_left (mul_le_mul_of_nonneg_left h (width_pos r).le) 1
  have he (v : unitInterval) : μ*Real.exp (L*((v:ℝ)-1)) ∈ Icc 0 μ := by
    refine ⟨mul_nonneg hμ (Real.exp_pos _).le,?_⟩
    simpa using mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos hL (sub_nonpos.mpr v.property.2))) hμ
  exact ⟨mix (hi p.2) (hi q.2),mix (hc p.2) (hc q.2),mix (he p.1) (he q.1)⟩

theorem continuous_coefficients (L μ : ℝ) : Continuous (coefficients r L μ) := by
  unfold coefficients coupling interpolation
  fun_prop

theorem reference_coefficients (L μ : ℝ) (t : unitInterval) :
    coefficients r L μ (t,0) = (0,1,μ*Real.exp (L*((t:ℝ)-1))) := by
  simp [coefficients,interpolation,coupling]

theorem sample_coefficients (hr : ∀ q, 1 ≤ r q) (L μ : ℝ) (t : unitInterval) (q : Q) :
    coefficients r L μ (t,sampleTime r hr q) = (1,r q,μ*Real.exp (L*((t:ℝ)-1))) := by
  have h : 0 ≤ (r q-1)/width r := div_nonneg (sub_nonneg.mpr (hr q)) (width_pos r).le
  have e : 2*((sampleTime r hr q:unitInterval):ℝ) = 1+(r q-1)/width r := by dsimp [sampleTime]; ring
  unfold coefficients interpolation coupling
  simp only [e,min_eq_right (by linarith : 1 ≤ 1+(r q-1)/width r),add_sub_cancel_left,
    max_eq_right h]
  congr 2
  field_simp [(width_pos r).ne']
  ring

section
variable {P V : Type*} [TopologicalSpace P] [NormedAddCommGroup V] [NormedSpace ℝ V]
  (a : P → V)

theorem blend_continuous (ha : Continuous a) :
    Continuous (fun z : (P × P) × ℝ => blend (a z.1.1) (a z.1.2) z.2) := by
  unfold blend
  exact ((continuous_const.sub (smooth.continuous.comp continuous_snd)).smul
    (ha.comp (continuous_fst.comp continuous_fst))).add
    ((smooth.continuous.comp continuous_snd).smul (ha.comp (continuous_snd.comp continuous_fst)))

theorem blend_range [CompactSpace P] (ha : Continuous a) :
    ∃ U : Set V, IsCompact U ∧ ∀ p q t, blend (a p) (a q) t ∈ U := by
  let mix (z : (P × P) × unitInterval) := (1-(z.2:ℝ)) • a z.1.1 + (z.2:ℝ) • a z.1.2
  have hm : Continuous mix := ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
    (ha.comp (continuous_fst.comp continuous_fst))).add
    ((continuous_subtype_val.comp continuous_snd).smul (ha.comp (continuous_snd.comp continuous_fst)))
  exact ⟨range mix,isCompact_range hm,fun p q t => ⟨((p,q),⟨step t,range_step t⟩),rfl⟩⟩

theorem blend_left (p q : V) {t : ℝ} (ht : t ≤ 0) : blend p q t = p := by simp [blend,left ht]

theorem blend_right (p q : V) {t : ℝ} (ht : 1 ≤ t) : blend p q t = q := by simp [blend,right ht]

theorem blend_diagonal (p : V) (t : ℝ) : blend p p t = p := by simp [blend,← add_smul]

theorem blend_smooth (p q : V) : ContDiff ℝ ∞ (blend p q) := by
  unfold blend
  exact ((contDiff_const.sub smooth).smul contDiff_const).add (smooth.smul contDiff_const)

end
end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CappedProfile
