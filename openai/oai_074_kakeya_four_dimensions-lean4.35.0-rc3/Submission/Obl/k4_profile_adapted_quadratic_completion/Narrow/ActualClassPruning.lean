import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.ShadedClassData
import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.ClassMassPruning
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.FineCellCertificates

/-! Keep substantial actual shaded classes using the summed OLD references. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow

open MeasureTheory Set
open Submission.Lib.K4ChartLifting (Trajectory)
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource (OriginalPath AtlasData Incidence)
open scoped ENNReal

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

def shadedClassPrior {W : ℕ} {p : OriginalPath W} (a : AtlasData p)
    (ν : Fin W → Measure Trajectory) (flat : ℝ) (l : Fin a.n × ℤ) : Measure Trajectory :=
  ENNReal.ofReal flat • ν (p.world (a.original l.1))

def shadedClassNativeMass {W : ℕ} {p : OriginalPath W} (a : AtlasData p)
    (ν : Fin W → Measure Trajectory) (flat width : ℝ)
    (E : Set ((Fin a.n × Trajectory) × ℝ)) (l : Fin a.n × ℤ) : ENNReal :=
  ((shadedClassPrior a ν flat l).prod volume) (shadedClassSection a width E l)

def classClockWeight {W : ℕ} {p : OriginalPath W} (a : AtlasData p) (ω : Fin W → ℝ)
    (l : Fin a.n × ℤ) : ENNReal :=
  ENNReal.ofReal (ω (p.world (a.original l.1))) * ENNReal.ofReal a.clockLength

theorem shadedClassPrior_le {W : ℕ} {p : OriginalPath W} (a : AtlasData p)
    (ν : Fin W → Measure Trajectory) {flat : ℝ} (hflat : flat ≤ 1) (l : Fin a.n × ℤ) :
    shadedClassPrior a ν flat l ≤ ν (p.world (a.original l.1)) := by
  apply Measure.le_iff.mpr
  intro S hS
  change ENNReal.ofReal flat * ν (p.world (a.original l.1)) S ≤ _
  exact (mul_le_mul' (ENNReal.ofReal_le_one.mpr hflat) le_rfl).trans_eq (one_mul _)

section Actual

variable {W m Mp Dp : ℕ} {p : OriginalPath W} {N L κ₁ δ₀ σ : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {Ev : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 N L ω ν Ev B f κ₁ m s δ₀ Mp Dp σ)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df : ℕ} {α e : ℝ}
    {H : Fin W → Set Incidence}
    (ha : a.Valid N L ω ν Ev B m s Ξ Mf Df 2 α e H)

include hp ha in
/-- Manufacture the retained class carrier, its total mass, and every actual
positive class-to-old-mass ratio needed by T1. There is no class-count loss. -/
theorem exists_retained_shaded_classes (hν : ∀ w, IsProbabilityMeasure (ν w)) (hω : ∀ w, 0 ≤ ω w) (hω1 : ∑ w, ω w = 1)
    {flat width ε : ℝ} (hflat : flat ≤ 1) (hε : 0 ≤ ε)
    {E : Set ((Fin a.n × Trajectory) × ℝ)} (hE : MeasurableSet E)
    (hassigned : ∀ z ∈ E, z.1.2 ∈ a.assigned z.1.1)
    (hcounted : ∀ z ∈ E, (a.clockEncoding.symm z).2 ∈ a.counted z.1.1)
    (Sl : Finset (Fin a.n × ℤ))
    (hSl : ∀ v l, l ∈ a.assigned v → (v,a.interceptCode v width l) ∈ Sl) :
    ∃ Keep : Finset (Fin a.n × ℤ), Keep ⊆ Sl ∧
      ENNReal.ofReal flat * ((a.trajectoryReference ω ν).prod volume) E ≤
        (∑ l ∈ Keep, classClockWeight a ω l * shadedClassNativeMass a ν flat width E l) + ENNReal.ofReal ε ∧
      ∀ l ∈ Keep,
        0 < ω (p.world (a.original l.1)) ∧
        0 < (a.oldNativeClassLaw ν width l).real univ ∧
        0 < (shadedClassNativeMass a ν flat width E l).toReal ∧
        ε * (a.oldNativeClassLaw ν width l).real univ ≤
          (shadedClassNativeMass a ν flat width E l).toReal := by
  classical
  letI : ∀ w, IsProbabilityMeasure (ν w) := hν
  let current := fun l => classClockWeight a ω l * shadedClassNativeMass a ν flat width E l
  let old := fun l => classClockWeight a ω l * a.oldNativeClassLaw ν width l univ
  let Keep := Sl.filter (fun l => 0 < current l ∧ ENNReal.ofReal ε * old l ≤ current l)
  have hmass := shaded_class_mass_partition ha hE hassigned Sl hSl (θ := flat)
  have hold := ha.oldNativeClassLaw_budget hp hν hω hω1 width Sl
  have holdSum : ∑ l ∈ Sl, old l ≤ 1 := by
    change (∑ l : Sl, old l.val) ≤ 1 at hold
    rw [Finset.sum_coe_sort] at hold
    exact hold
  have hprune := discard_small_relative_classes_enn Sl current old (ENNReal.ofReal ε)
  refine ⟨Keep,Finset.filter_subset _ _,?_,?_⟩
  · calc _ = ∑ l ∈ Sl, current l := hmass
         _ ≤ (∑ l ∈ Keep, current l) + ENNReal.ofReal ε * ∑ l ∈ Sl, old l := hprune
         _ ≤ (∑ l ∈ Keep, current l) + ENNReal.ofReal ε := by
           apply add_le_add le_rfl
           exact (mul_le_mul' le_rfl holdSum).trans_eq (mul_one _)
  · intro l hl
    obtain ⟨hlSl,hpositive,hfloor⟩ := Finset.mem_filter.mp hl
    have hcur : 0 < shadedClassNativeMass a ν flat width E l := by
      by_contra hn
      have hz : shadedClassNativeMass a ν flat width E l = 0 := le_antisymm (le_of_not_gt hn) bot_le
      exact (ne_of_gt hpositive) (by dsimp only [current]; rw [hz,mul_zero])
    have hw : 0 < ω (p.world (a.original l.1)) := by
      by_contra hn
      have hz : ENNReal.ofReal (ω (p.world (a.original l.1))) = 0 := ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hn)
      exact (ne_of_gt hpositive) (by dsimp only [current,classClockWeight]; rw [hz,zero_mul,zero_mul])
    have hweight0 : classClockWeight a ω l ≠ 0 := by
      unfold classClockWeight
      exact mul_ne_zero (ne_of_gt (ENNReal.ofReal_pos.mpr hw))
        (ne_of_gt (ENNReal.ofReal_pos.mpr a.clockLength_pos))
    have hweightTop : classClockWeight a ω l ≠ ⊤ := by unfold classClockWeight; finiteness
    have hratio : ENNReal.ofReal ε * a.oldNativeClassLaw ν width l univ ≤
        shadedClassNativeMass a ν flat width E l := by
      apply (ENNReal.mul_le_mul_iff_right hweight0 hweightTop).mp
      convert hfloor using 1 <;> dsimp only [current,old] <;> ring
    have hcurOld : shadedClassNativeMass a ν flat width E l ≤ a.oldNativeClassLaw ν width l univ :=
      shadedClassSection_mass_le_old hp ha hν hE hcounted l (shadedClassPrior a ν flat l)
        (shadedClassPrior_le a ν hflat l)
    haveI : IsFiniteMeasure (a.oldNativeClassLaw ν width l) :=
      OriginalSource.isFiniteMeasure_oldNativeClassLaw a ν width l
    have hcurTop : shadedClassNativeMass a ν flat width E l ≠ ⊤ :=
      ne_of_lt (hcurOld.trans_lt (measure_lt_top _ _))
    have hold0 : 0 < a.oldNativeClassLaw ν width l univ := hcur.trans_le hcurOld
    have hr := ENNReal.toReal_mono hcurTop hratio
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hε] at hr
    exact ⟨hw,ENNReal.toReal_pos (ne_of_gt hold0) (measure_ne_top _ _),
      ENNReal.toReal_pos (ne_of_gt hcur) hcurTop,hr⟩

end Actual
end
end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
