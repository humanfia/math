import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.ActualClassPruning
import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.NativeShadedCells

/-! Mass bookkeeping for the actual unweighted class prior. -/
namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
open MeasureTheory Set
open Submission.Lib.K4ChartLifting (Trajectory)
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
  (OriginalPath AtlasData Incidence)
open scoped ENNReal
noncomputable section
set_option autoImplicit false

theorem shadedClassNativeMass_le_lines {W : ℕ} {p : OriginalPath W} (a : AtlasData p)
    (ν : Fin W → Measure Trajectory) (flat width : ℝ)
    {S : Set (Fin a.n × Trajectory)} {E : Set ((Fin a.n × Trajectory) × ℝ)}
    (hunit : E ⊆ S ×ˢ Icc (0 : ℝ) 1) (l : Fin a.n × ℤ) :
    shadedClassNativeMass a ν flat width E l ≤
      shadedClassPrior a ν flat l (shadedClassLines a width S l) := by
  calc _ ≤ ((shadedClassPrior a ν flat l).prod volume)
          (shadedClassLines a width S l ×ˢ Icc (0 : ℝ) 1) :=
         measure_mono (shadedClassSection_unit a width hunit l)
       _ = _ := by rw [Measure.prod_prod,Real.volume_Icc]; norm_num

theorem shadedClassNativeMass_real_le_lines {W : ℕ} {p : OriginalPath W} (a : AtlasData p)
    (ν : Fin W → Measure Trajectory) [hν : ∀ w, IsFiniteMeasure (ν w)] (flat width : ℝ)
    {S : Set (Fin a.n × Trajectory)} {E : Set ((Fin a.n × Trajectory) × ℝ)}
    (hunit : E ⊆ S ×ˢ Icc (0 : ℝ) 1) (l : Fin a.n × ℤ) :
    (shadedClassNativeMass a ν flat width E l).toReal ≤
      ((shadedClassPrior a ν flat l).restrict (shadedClassLines a width S l)).real univ := by
  haveI : IsFiniteMeasure (shadedClassPrior a ν flat l) := by
    unfold shadedClassPrior
    exact Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hh := ENNReal.toReal_mono (measure_ne_top (shadedClassPrior a ν flat l) _)
    (shadedClassNativeMass_le_lines a ν flat width hunit l)
  simpa only [Measure.real,Measure.restrict_apply_univ] using hh

theorem shadedClassPrior_lines_real_le_one {W : ℕ} {p : OriginalPath W} (a : AtlasData p)
    (ν : Fin W → Measure Trajectory) (hν : ∀ w, IsProbabilityMeasure (ν w))
    {flat width : ℝ} (hflat : flat ≤ 1) (S : Set (Fin a.n × Trajectory)) (l : Fin a.n × ℤ) :
    ((shadedClassPrior a ν flat l).restrict (shadedClassLines a width S l)).real univ ≤ 1 := by
  haveI := hν (p.world (a.original l.1))
  have hh : (shadedClassPrior a ν flat l) (shadedClassLines a width S l) ≤ 1 :=
    ((shadedClassPrior_le a ν hflat l) _).trans (prob_le_one)
  have ht := ENNReal.toReal_mono (by simp : (1 : ENNReal) ≠ ⊤) hh
  simpa only [Measure.real,Measure.restrict_apply_univ,ENNReal.toReal_one] using ht

end
end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
