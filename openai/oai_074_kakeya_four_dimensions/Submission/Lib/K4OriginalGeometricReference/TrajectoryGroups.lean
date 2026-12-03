/-
Adapted from: here:o204
Original o204 sources and file-level provenance are recorded below.
-/
/- Original provenance: here:o204, session x0706, commit d013eb32;
   OriginalInterceptGroups.lean, independent trajectory restriction lemmas. -/
import Mathlib

/-!
Canonical intercept groups restrict trajectories only. They therefore
preserve the original ordinary-time witnesses and the product ceiling
against their OWN unchanged trajectory marginal.
-/

namespace Submission.Lib.K4OriginalGeometricReference

open Set MeasureTheory
open scoped ENNReal

noncomputable section

/-- A trajectory restriction preserves a product ceiling against the
restricted incidence law's own trajectory marginal, with the SAME factor. -/
theorem trajectory_group_product_ceiling
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (inc : Measure (X × Y)) [IsFiniteMeasure inc] (time : Measure Y) [SFinite time]
    (C : ENNReal)
    (hceiling : inc ≤ C • (inc.map Prod.fst).prod time)
    (A : Set X) (hA : MeasurableSet A) :
    inc.restrict (A ×ˢ univ) ≤
      C • ((inc.restrict (A ×ˢ univ)).map Prod.fst).prod time := by
  have hmarg : (inc.restrict (A ×ˢ univ)).map Prod.fst = (inc.map Prod.fst).restrict A := by
    have hpre : (Prod.fst : X × Y → X) ⁻¹' A = A ×ˢ univ := by ext p; simp
    rw [← hpre, ← Measure.restrict_map measurable_fst hA]
  calc
    _ ≤ (C • (inc.map Prod.fst).prod time).restrict (A ×ˢ univ) :=
      Measure.restrict_mono_measure hceiling _
    _ = C • ((inc.map Prod.fst).restrict A).prod time := by
      rw [Measure.restrict_smul, ← Measure.restrict_prod_eq_prod_univ]
    _ = _ := by rw [hmarg]

/-- Trajectory-only groups preserve every ordinary-time witness already
present on the SAME original set. -/
theorem trajectory_group_ordinary_time_floor
    {X : Type*} (J : Set (X × ℝ)) (A : Set X) (timeFloor : ENNReal)
    (htimes : ∀ p ∈ J, timeFloor ≤ volume (Prod.mk p.1 ⁻¹' J)) :
    ∀ p ∈ J ∩ (A ×ˢ univ),
      timeFloor ≤ volume (Prod.mk p.1 ⁻¹' (J ∩ (A ×ˢ univ))) := by
  intro p hp
  have heq : Prod.mk p.1 ⁻¹' (J ∩ (A ×ˢ univ)) = Prod.mk p.1 ⁻¹' J := by
    ext t
    simp only [mem_preimage, mem_inter_iff, mem_prod, mem_univ, and_true]
    exact and_iff_left hp.2.1
  rw [heq]
  exact htimes p hp.1

end

end Submission.Lib.K4OriginalGeometricReference
