import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.ActualClassPlanks
import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.ClockedPlankMass

/-! The actual native shading supplies original per-plank incidence sets and floors. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow

open MeasureTheory Set
open Submission.Lib.K4ChartLifting (Trajectory)
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
  (OriginalPath AtlasData Incidence nativeClockEncoding originalClockLength originalPlankFrame originalClockLength_pos)
open scoped ENNReal

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

def classPlankNativeEvent {W : ℕ} {p : OriginalPath W} {a : AtlasData p} {width : ℝ} {D : ℕ}
    {v : Fin a.n} {code : ℤ} (family : ClassPlankGeometry p a width D v code)
    (E : Set Incidence) (j : Fin family.n) : Set Incidence :=
  E ∩ (plankClassAssignment a v width code (originalPlankFrame p (a.original v)) family.plank j ×ˢ univ)

def classPlankOriginalEvent {W : ℕ} {p : OriginalPath W} {a : AtlasData p} {width : ℝ} {D : ℕ}
    {v : Fin a.n} {code : ℤ} (family : ClassPlankGeometry p a width D v code)
    (E : Set Incidence) (j : Fin family.n) : Set Incidence :=
  nativeClockEncoding p (a.original v) ⁻¹' classPlankNativeEvent family E j

section Actual

variable {W m Mp Dp : ℕ} {p : OriginalPath W} {N L κ₁ δ₀ σ : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {Ev : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 N L ω ν Ev B f κ₁ m s δ₀ Mp Dp σ)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df : ℕ} {α e : ℝ}
    {H : Fin W → Set Incidence}
    (ha : a.Valid N L ω ν Ev B m s Ξ Mf Df 2 α e H)
    {width : ℝ} {D : ℕ} {v : Fin a.n} {code : ℤ}
    (family : ClassPlankGeometry p a width D v code) {E : Set Incidence}

include ha in
theorem measurableSet_classPlankNativeEvent (hE : MeasurableSet E) (j : Fin family.n) :
    MeasurableSet (classPlankNativeEvent family E j) :=
  hE.inter ((measurableSet_plankClassAssignment ha _ _ _ _ _ _).prod MeasurableSet.univ)

include ha in
theorem measurableSet_classPlankOriginalEvent (hE : MeasurableSet E) (j : Fin family.n) :
    MeasurableSet (classPlankOriginalEvent family E j) :=
  (measurableSet_classPlankNativeEvent ha family hE j).preimage (nativeClockEncoding p (a.original v)).measurable

theorem classPlankOriginalEvent_mem_native (j : Fin family.n) (z : Incidence)
    (hz : z ∈ classPlankOriginalEvent family E j) : nativeClockEncoding p (a.original v) z ∈ E := hz.1

theorem classPlankOriginalEvent_subset_counted
    (hcounted : ∀ z ∈ E, (nativeClockEncoding p (a.original v)).symm z ∈ a.counted v)
    (j : Fin family.n) : classPlankOriginalEvent family E j ⊆
      plankClassIncidences a v width code (originalPlankFrame p (a.original v)) family.plank j := by
  intro z hz
  refine ⟨?_,hz.2.1⟩
  have hh := hcounted _ hz.1
  simpa only [MeasurableEquiv.symm_apply_apply] using hh

include hp in
theorem originalPlankFrame_det_ne_zero (b : Fin p.C) : (originalPlankFrame p b).D.det ≠ 0 := by
  change (((4 * p.κ) • p.frame b).det) ≠ 0
  rw [Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ (by linarith [hp.one_le_slack] : 4 * p.κ ≠ 0)) (hp.chart b).1

include hp ha in
/-- A native priority incidence floor gives the actual ORIGINAL incidence floor
per determinant. The parent determinant cancels as an exact identity. -/
theorem classPlankOriginalEvent_mass_floor (hE : MeasurableSet E)
    (μ : Measure Trajectory) [SFinite (ν (p.world (a.original v)))]
    (hμ : μ ≤ ν (p.world (a.original v))) {θ density ρ : ℝ}
    (hmass : ∀ j, (θ * density / 4) * |(family.matrix j).det| ≤
      (μ.prod volume).real (classPlankNativeEvent family E j))
    (hρ : ρ ≤ θ * density / (4 * |(originalPlankFrame p (a.original v)).D.det|))
    (j : Fin family.n) :
    ENNReal.ofReal (ρ * |((originalPlankFrame p (a.original v)).D * family.matrix j).det| * a.clockLength) ≤
      ((ν (p.world (a.original v))).prod volume) (classPlankOriginalEvent family E j) := by
  let F := originalPlankFrame p (a.original v)
  have hF : F.D.det ≠ 0 := originalPlankFrame_det_ne_zero hp _
  have hclock : originalClockLength p (a.original v) = a.clockLength := by
    unfold originalClockLength AtlasData.clockLength
    rw [(ha.2.2.2.2.2.2.2.2.1 v).1]
  have heq : (θ * density / (4 * |F.D.det|)) * |(F.D * family.matrix j).det| * a.clockLength =
      originalClockLength p (a.original v) * ((θ * density / 4) * |(family.matrix j).det|) := by
    rw [Matrix.det_mul,abs_mul,hclock]
    field_simp
    <;> ring
  have hreal : ρ * |(F.D * family.matrix j).det| * a.clockLength ≤
      originalClockLength p (a.original v) * ((θ * density / 4) * |(family.matrix j).det|) := by
    rw [← heq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hρ (abs_nonneg _)) a.clockLength_pos.le
  exact (ENNReal.ofReal_le_ofReal hreal).trans
    (clocked_original_real_floor p (a.original v) μ _ hμ _
      (measurableSet_classPlankNativeEvent ha family hE j) (hmass j))

include ha in
theorem classPlankOriginalEvent_total_floor (hE : MeasurableSet E)
    (μ : Measure Trajectory) [SFinite (ν (p.world (a.original v)))]
    (hμ : μ ≤ ν (p.world (a.original v))) {θ mass : ℝ}
    (htotal : θ * (mass / 2) ≤ ∑ j, (μ.prod volume).real (classPlankNativeEvent family E j)) :
    ENNReal.ofReal (a.clockLength * (θ * (mass / 2))) ≤
      ∑ j, ((ν (p.world (a.original v))).prod volume) (classPlankOriginalEvent family E j) := by
  have hclock : originalClockLength p (a.original v) = a.clockLength := by
    unfold originalClockLength AtlasData.clockLength
    rw [(ha.2.2.2.2.2.2.2.2.1 v).1]
  simpa only [hclock,classPlankOriginalEvent] using clocked_original_sum_floor p (a.original v) μ _ hμ
    (classPlankNativeEvent family E) (measurableSet_classPlankNativeEvent ha family hE) htotal

end Actual
end
end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
