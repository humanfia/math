import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.ShadedClassMeasure
import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.ActualPlankIncidences

/-! Summing the original physical plank masses loses no class count or clock. -/
namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
open MeasureTheory Set
open Submission.Lib.K4ChartLifting (Trajectory)
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
  (OriginalPath AtlasData Incidence)
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem mass_floor_after_class_pruning {global retained loss mass : ENNReal}
    (hloss : loss ≠ ⊤) (hglobal : global ≤ retained + loss)
    (hmass : mass + loss ≤ global) : mass ≤ retained :=
  ENNReal.le_of_add_le_add_right hloss (hmass.trans hglobal)

/-- Sum the actual per-class T1 totals in unchanged ORIGINAL incidence laws.
The original clock length in each class is exactly the one used in the
shading's tagged reference, so the factor outside the sum is only `θ / 2`. -/
theorem global_original_plank_mass {W : ℕ} {p : OriginalPath W} (a : AtlasData p)
    (ω : Fin W → ℝ) (ν : Fin W → Measure Trajectory)
    (hν : ∀ w, IsFiniteMeasure (ν w)) {flat width θ : ℝ} (hθ : 0 ≤ θ)
    {S : Set (Fin a.n × Trajectory)} {E : Set ((Fin a.n × Trajectory) × ℝ)}
    (hunit : E ⊆ S ×ˢ Icc (0 : ℝ) 1) {D : ℕ} (Sl : Finset (Fin a.n × ℤ))
    (family : (l : Sl) → ClassPlankGeometry p a width D l.val.1 l.val.2)
    (htotal : ∀ l : Sl, ENNReal.ofReal
        (a.clockLength * (θ * ((shadedClassNativeMass a ν flat width E l.val).toReal / 2))) ≤
      ∑ j, ((ν (p.world (a.original l.val.1))).prod volume)
        (classPlankOriginalEvent (family l) (shadedClassSection a width E l.val) j)) :
    ENNReal.ofReal (θ / 2) *
      (∑ l ∈ Sl, classClockWeight a ω l * shadedClassNativeMass a ν flat width E l) ≤
    ∑ i : ClassPlankLabel Sl family, ENNReal.ofReal (ω (p.world (a.original i.1.val.1))) *
      ((ν (p.world (a.original i.1.val.1))).prod volume)
        (classPlankOriginalEvent (family i.1) (shadedClassSection a width E i.1.val) i.2) := by
  classical
  letI : ∀ w, IsFiniteMeasure (ν w) := hν
  have hfinite (l : Sl) : shadedClassNativeMass a ν flat width E l.val ≠ ⊤ := by
    haveI : IsFiniteMeasure (shadedClassPrior a ν flat l.val) := by
      unfold shadedClassPrior
      exact Measure.smul_finite _ ENNReal.ofReal_ne_top
    exact ne_of_lt ((shadedClassNativeMass_le_lines a ν flat width hunit l.val).trans_lt
      (measure_lt_top _ _))
  have heq (l : Sl) :
      ENNReal.ofReal (θ / 2) * (classClockWeight a ω l.val * shadedClassNativeMass a ν flat width E l.val) =
      ENNReal.ofReal (ω (p.world (a.original l.val.1))) *
        ENNReal.ofReal (a.clockLength * (θ * ((shadedClassNativeMass a ν flat width E l.val).toReal / 2))) := by
    have hh := ENNReal.ofReal_toReal (hfinite l)
    conv_lhs => rw [← hh]
    rw [ENNReal.ofReal_mul a.clockLength_pos.le, ENNReal.ofReal_mul hθ,
      ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
    unfold classClockWeight
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
    simp only [div_eq_mul_inv]
    ring
  have hsum := Finset.sum_coe_sort Sl
    (fun l => classClockWeight a ω l * shadedClassNativeMass a ν flat width E l)
  calc _ = ∑ l : Sl, ENNReal.ofReal (ω (p.world (a.original l.val.1))) *
          ENNReal.ofReal (a.clockLength * (θ * ((shadedClassNativeMass a ν flat width E l.val).toReal / 2))) := by
          rw [← hsum,Finset.mul_sum]
          exact Finset.sum_congr rfl (fun l _ => heq l)
       _ ≤ ∑ l : Sl, ENNReal.ofReal (ω (p.world (a.original l.val.1))) *
          ∑ j, ((ν (p.world (a.original l.val.1))).prod volume)
            (classPlankOriginalEvent (family l) (shadedClassSection a width E l.val) j) :=
          Finset.sum_le_sum (fun l _ => mul_le_mul' le_rfl (htotal l))
       _ = _ := by rw [Fintype.sum_sigma]; simp_rw [Finset.mul_sum]

end
end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
