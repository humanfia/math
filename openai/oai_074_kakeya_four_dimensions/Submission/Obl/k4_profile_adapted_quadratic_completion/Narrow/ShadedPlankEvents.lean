import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.ActualPlankWidth
import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.ActualPlankIncidences
import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.ShadedClassData
import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.PinnedShading

/-! The actual original events carry the pointwise prepared source properties. -/
namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
open MeasureTheory Set
open Submission.Lib.K4ChartLifting (Trajectory)
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
  (OriginalPath AtlasData ProblemData Incidence nativeClockEncoding)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

def shadedPlankOriginalEvent {W : ℕ} {p : OriginalPath W} {a : AtlasData p} {width : ℝ} {D : ℕ}
    {Sl : Finset (Fin a.n × ℤ)}
    (family : (l : Sl) → ClassPlankGeometry p a width D l.val.1 l.val.2)
    (E : Set ((Fin a.n × Trajectory) × ℝ)) (i : ClassPlankLabel Sl family) : Set Incidence :=
  classPlankOriginalEvent (family i.1) (shadedClassSection a width E i.1.val) i.2

section Generic
variable {W m : ℕ} {p : OriginalPath W} {N L : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {Ev : Fin W → Set Incidence} {B : Fin W → ℝ} {s : ℕ → ℝ}
    {a : AtlasData p} {Ξ : ℝ} {Mf Df : ℕ} {α e : ℝ}
    {H : Fin W → Set Incidence}
    (ha : a.Valid N L ω ν Ev B m s Ξ Mf Df 2 α e H)
    {width : ℝ} {D : ℕ} {Sl : Finset (Fin a.n × ℤ)}
    (family : (l : Sl) → ClassPlankGeometry p a width D l.val.1 l.val.2)
    {E : Set ((Fin a.n × Trajectory) × ℝ)}
include ha in
theorem measurableSet_shadedPlankOriginalEvent (hE : MeasurableSet E) (i : ClassPlankLabel Sl family) :
    MeasurableSet (shadedPlankOriginalEvent family E i) :=
  measurableSet_classPlankOriginalEvent ha (family i.1) (measurableSet_shadedClassSection a width hE i.1.val) i.2

include ha in
theorem shadedPlankOriginalEvent_mem_good {Good : Set (Fin a.n × Incidence)}
    (hgood : E ⊆ a.clockEncoding.symm ⁻¹' Good)
    (i : ClassPlankLabel Sl family) (z : Incidence) (hz : z ∈ shadedPlankOriginalEvent family E i) :
    (i.1.val.1,z) ∈ Good := by
  have hg := hgood hz.1.1
  have he : a.clockEncoding.symm ((i.1.val.1,(nativeClockEncoding p (a.original i.1.val.1) z).1),
      (nativeClockEncoding p (a.original i.1.val.1) z).2) = (i.1.val.1,z) := by
    apply Prod.ext
    · rfl
    · rw [← class_clock_inverse ha]
      exact MeasurableEquiv.symm_apply_apply _ _
  change a.clockEncoding.symm _ ∈ Good at hg
  rw [he] at hg
  exact hg

include ha in
theorem shadedPlankOriginalEvent_subset_incidence
    (hcounted : ∀ z ∈ E, (a.clockEncoding.symm z).2 ∈ a.counted z.1.1)
    (i : ClassPlankLabel Sl family) :
    shadedPlankOriginalEvent family E i ⊆ classPlankIncidences family i := by
  apply classPlankOriginalEvent_subset_counted (family i.1) ?_ i.2
  intro z hz
  have hh := hcounted _ hz.1
  rw [← class_clock_inverse ha] at hh
  exact hh
end Generic

section Actual
variable {d : ProblemData} {k m Mp Dp : ℕ} {p : OriginalPath (d.W k)}
    {κ₁ δ₀ σ : ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σ)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df : ℕ} {α e : ℝ}
    {H : Fin (d.W k) → Set Incidence}
    (ha : a.Valid (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) m s Ξ Mf Df 2 α e H)
    {width : ℝ} {D : ℕ} {Sl : Finset (Fin a.n × ℤ)}
    (family : (l : Sl) → ClassPlankGeometry p a width D l.val.1 l.val.2)
    {E : Set ((Fin a.n × Trajectory) × ℝ)}
include hp ha in
theorem shadedPlankOriginalEvent_incidenceMeasure_eq (hE : MeasurableSet E)
    (hcounted : ∀ z ∈ E, (a.clockEncoding.symm z).2 ∈ a.counted z.1.1)
    (i : ClassPlankLabel Sl family) :
    d.incidenceMeasure k (p.world (a.original i.1.val.1)) (shadedPlankOriginalEvent family E i) =
      ((d.ν k (p.world (a.original i.1.val.1))).prod volume) (shadedPlankOriginalEvent family E i) := by
  change (((d.ν k (p.world (a.original i.1.val.1))).prod volume).restrict
    (d.E k (p.world (a.original i.1.val.1)))) (shadedPlankOriginalEvent family E i) = _
  rw [Measure.restrict_apply (measurableSet_shadedPlankOriginalEvent ha family hE i)]
  congr 1
  apply inter_eq_left.mpr
  intro z hz
  have hh := (shadedPlankOriginalEvent_subset_incidence ha family hcounted i) hz
  exact (hp.counted_support (a.original i.1.val.1) z
    ((ha.2.2.2.2.2.2.2.2.1 i.1.val.1).2.2.2.1 hh.1)).1

include ha in
theorem shadedPlankOriginalEvent_pure_ceiling {rc τ : ℝ}
    (hgood : E ⊆ a.clockEncoding.symm ⁻¹' pureCeilingSet d k a rc τ)
    (i : ClassPlankLabel Sl family) (z : Incidence) (hz : z ∈ shadedPlankOriginalEvent family E i) :
    d.g k (p.world (a.original i.1.val.1)) rc
      (Submission.Lib.K4XInterface.gobs (d.B k (p.world (a.original i.1.val.1)))
        (Submission.Lib.K4XInterface.gδ (d.N k) rc) z) ≤ ENNReal.ofReal (d.N k ^ (-d.f rc + τ)) :=
  shadedPlankOriginalEvent_mem_good ha family hgood i z hz
end Actual
end
end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
