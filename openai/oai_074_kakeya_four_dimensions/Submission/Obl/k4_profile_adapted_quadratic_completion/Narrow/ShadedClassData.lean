import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.TaggedClassMass
import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.ClockedPlankMass
import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.ShadingDuration

/-! Literal per-class duration, eligibility and OLD mass comparison of the global shading. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow

open MeasureTheory Set
open Submission.Lib.K4ChartLifting (Trajectory)
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
  (OriginalPath AtlasData Incidence nativeClockEncoding originalClockLength originalClockLength_pos)
open Submission.Obl.k4_initial_horizon_bound (incidenceDuration)
open scoped ENNReal

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

def shadedClassLines {W : ℕ} {p : OriginalPath W} (a : AtlasData p) (width : ℝ)
    (S : Set (Fin a.n × Trajectory)) (l : Fin a.n × ℤ) : Set Trajectory :=
  {x | (l.1,x) ∈ S ∧ a.interceptCode l.1 width x = l.2}

theorem measurableSet_shadedClassLines {W : ℕ} {p : OriginalPath W} (a : AtlasData p)
    (width : ℝ) {S : Set (Fin a.n × Trajectory)} (hS : MeasurableSet S) (l : Fin a.n × ℤ) :
    MeasurableSet (shadedClassLines a width S l) :=
  (hS.preimage (measurable_const.prodMk measurable_id)).inter
    ((measurableSet_singleton l.2).preimage (a.interceptCode_measurable l.1 width))

theorem shadedClassSection_unit {W : ℕ} {p : OriginalPath W} (a : AtlasData p) (width : ℝ)
    {E : Set ((Fin a.n × Trajectory) × ℝ)} {S : Set (Fin a.n × Trajectory)}
    (hE : E ⊆ S ×ˢ Icc (0 : ℝ) 1) (l : Fin a.n × ℤ) :
    shadedClassSection a width E l ⊆ shadedClassLines a width S l ×ˢ Icc (0 : ℝ) 1 :=
  fun _ hz => ⟨⟨(hE hz.1).1,hz.2⟩,(hE hz.1).2⟩

theorem shadedClassSection_duration {W : ℕ} {p : OriginalPath W} (a : AtlasData p) (width : ℝ)
    (E : Set ((Fin a.n × Trajectory) × ℝ)) {S : Set (Fin a.n × Trajectory)}
    {θ : ℝ} (hdur : ∀ x ∈ S, ENNReal.ofReal θ ≤ incidenceDuration E x)
    (l : Fin a.n × ℤ) (x : Trajectory) (hx : x ∈ shadedClassLines a width S l) :
    ENNReal.ofReal θ ≤ incidenceDuration (shadedClassSection a width E l) x := by
  have heq : {t : ℝ | (x,t) ∈ shadedClassSection a width E l} =
      {t : ℝ | ((l.1,x),t) ∈ E} := by ext t; simp only [shadedClassSection,mem_setOf_eq,hx.2,and_true]
  change ENNReal.ofReal θ ≤ volume {t : ℝ | (x,t) ∈ shadedClassSection a width E l}
  rw [heq]
  exact hdur (l.1,x) hx.1

theorem shadedClassLines_eligible {W : ℕ} {p : OriginalPath W} (a : AtlasData p) (width : ℝ)
    {E : Set ((Fin a.n × Trajectory) × ℝ)} {S : Set (Fin a.n × Trajectory)}
    {θ : ℝ} (hθ : 0 < θ)
    (hdur : ∀ x ∈ S, ENNReal.ofReal θ ≤ incidenceDuration E x)
    (hassigned : ∀ z ∈ E, z.1.2 ∈ a.assigned z.1.1) (l : Fin a.n × ℤ) :
    shadedClassLines a width S l ⊆ a.assigned l.1 ∩ {x | a.interceptCode l.1 width x = l.2} := by
  intro x hx
  have hn : volume {t : ℝ | ((l.1,x),t) ∈ E} ≠ 0 :=
    ne_of_gt ((ENNReal.ofReal_pos.mpr hθ).trans_le (hdur (l.1,x) hx.1))
  obtain ⟨t,ht⟩ := nonempty_of_measure_ne_zero hn
  exact ⟨hassigned _ ht,hx.2⟩

section Actual

variable {W m Mp Dp : ℕ} {p : OriginalPath W} {N L κ₁ δ₀ σ : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {Ev : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 N L ω ν Ev B f κ₁ m s δ₀ Mp Dp σ)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df : ℕ} {α e : ℝ}
    {H : Fin W → Set Incidence}
    (ha : a.Valid N L ω ν Ev B m s Ξ Mf Df 2 α e H)

include ha in
theorem class_clock_inverse (v : Fin a.n) (z : Incidence) :
    (nativeClockEncoding p (a.original v)).symm z = (a.clockEncoding.symm ((v,z.1),z.2)).2 := by
  have hv := (ha.2.2.2.2.2.2.2.2.1 v).1
  change (z.1,(p.bin (a.original v) : ℝ) / (2 : ℝ) ^ p.T (p.lev (a.original v)) +
    ((2 : ℝ) ^ p.T (p.lev (a.original v)))⁻¹ * z.2) =
      (z.1,(p.bin (a.original v) : ℝ) / (2 : ℝ) ^ p.T a.level +
        ((2 : ℝ) ^ p.T a.level)⁻¹ * z.2)
  rw [hv]

include ha in
theorem shadedClassSection_original_class {width : ℝ}
    {E : Set ((Fin a.n × Trajectory) × ℝ)}
    (hcounted : ∀ z ∈ E, (a.clockEncoding.symm z).2 ∈ a.counted z.1.1)
    (l : Fin a.n × ℤ) :
    nativeClockEncoding p (a.original l.1) ⁻¹' shadedClassSection a width E l ⊆
      a.geometricInterceptClass l.1 width l.2 := by
  intro z hz
  have hc := hcounted _ hz.1
  rw [← class_clock_inverse ha] at hc
  rw [MeasurableEquiv.symm_apply_apply] at hc
  exact ⟨hc,hz.2⟩

include hp ha in
/-- A genuine shaded native class has no more mass than the unchanged OLD
whole native class. This supplies old-mass positivity for every retained class. -/
theorem shadedClassSection_mass_le_old (hν : ∀ w, IsProbabilityMeasure (ν w))
    {width : ℝ} {E : Set ((Fin a.n × Trajectory) × ℝ)} (hE : MeasurableSet E)
    (hcounted : ∀ z ∈ E, (a.clockEncoding.symm z).2 ∈ a.counted z.1.1)
    (l : Fin a.n × ℤ) (μ : Measure Trajectory) (hμ : μ ≤ ν (p.world (a.original l.1))) :
    (μ.prod volume) (shadedClassSection a width E l) ≤ a.oldNativeClassLaw ν width l univ := by
  letI : IsProbabilityMeasure (ν (p.world (a.original l.1))) := hν _
  have hclock : originalClockLength p (a.original l.1) = a.clockLength := by
    unfold originalClockLength AtlasData.clockLength
    rw [(ha.2.2.2.2.2.2.2.2.1 l.1).1]
  apply (ENNReal.mul_le_mul_iff_right (ne_of_gt (ENNReal.ofReal_pos.mpr a.clockLength_pos))
    ENNReal.ofReal_ne_top).mp
  calc _ = ENNReal.ofReal (originalClockLength p (a.original l.1)) *
          (μ.prod volume) (shadedClassSection a width E l) := by rw [hclock]
       _ ≤ ((ν (p.world (a.original l.1))).prod volume)
          (nativeClockEncoding p (a.original l.1) ⁻¹' shadedClassSection a width E l) :=
         clocked_original_mass p _ μ _ hμ _ (measurableSet_shadedClassSection a width hE l)
       _ ≤ ((ν (p.world (a.original l.1))).prod volume) (a.geometricInterceptClass l.1 width l.2) :=
         measure_mono (shadedClassSection_original_class ha hcounted l)
       _ = _ := (ha.oldNativeClassLaw_clock_mass hp hν width l).symm

end Actual
end
end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
