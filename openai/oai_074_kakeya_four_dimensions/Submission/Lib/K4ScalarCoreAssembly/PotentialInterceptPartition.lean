/-
Adapted from: here:o062
Original source: o062/x0511, f33e26edad65d54b0bd0ac11eb7bf1698e49a2a4, Submission/Obl/k4_scalar_mesh_projection/PotentialInterceptPartition.lean.
Uses the unchanged general CoreTools primitives; no pending proof is treated as accepted.
-/

import Submission.Lib.K4ScalarCoreTools.Finalization.InterceptAssignments
import Submission.Lib.K4ScalarCoreAssembly.Support

namespace Submission.Lib.K4ScalarCoreAssembly


open Submission.Lib.K4ScalarCoreTools.Finalization
open Submission.Lib.K4ScalarCoreTools.Simulation.Switching
open Submission.Lib.K4ScalarCoreTools.HeavyGroups.Switching
open Submission.Lib.K4ScalarActualSwitching
open Submission.Lib.K4ScalarSwitching.Switching

open Set MeasureTheory MvPolynomial
open Submission.Lib.K4ScalarSwitching.PolynomialDegree
open Submission.Lib.K4ScalarCoreTools.Finalization
open Submission.Lib.K4ChartLifting

noncomputable section

/-- A general potential is linear in the trajectory's visible coefficients
at a fixed time, composed with a polynomial of the given fixed degree. -/
theorem scalarErrorPolynomial_degree_bound (P : MvPolynomial (Fin 2) ℝ)
    {D : ℕ} (hP : P.totalDegree ≤ D) (t : ℝ) :
    (scalarErrorPolynomial P t).totalDegree ≤ max 1 D := by
  apply degree_sub_le
  · apply (show (X 2 + C t * X 3 + C (t ^ 2) * X 4 :
        MvPolynomial (Fin 5) ℝ).totalDegree ≤ 1 from ?_).trans (le_max_left _ _)
    apply degree_add_le
    · exact degree_add_le (by simp) ((degree_C_mul_le _ _).trans (by simp))
    · exact (degree_C_mul_le _ _).trans (by simp)
  · apply (degree_aeval_le _ _ ?_).trans (hP.trans (le_max_right _ _))
    intro i
    fin_cases i
    · change (C t : MvPolynomial (Fin 5) ℝ).totalDegree ≤ 1
      simp
    · apply degree_add_le (by simp) ((degree_C_mul_le _ _).trans (by simp))

/-- The intercept is fixed once per original trajectory at one common time. -/
def potentialInterceptGroup (U : Set (Fin 5 → ℝ)) (P : MvPolynomial (Fin 2) ℝ)
    (time scale : ℝ) (C : ℤ) : Set (Fin 5 → ℝ) :=
  U ∩ {b | ⌊eval b (scalarErrorPolynomial P time) / scale⌋ = C}

theorem potentialInterceptGroup_disjoint (U : Set (Fin 5 → ℝ))
    (P : MvPolynomial (Fin 2) ℝ) (time scale : ℝ) :
    Pairwise (fun C C' : ℤ => Disjoint (potentialInterceptGroup U P time scale C)
      (potentialInterceptGroup U P time scale C')) := by
  intro C C' hCC'
  apply Set.disjoint_left.mpr
  intro b hb hb'
  exact hCC' (hb.2.symm.trans hb'.2)

theorem measurableSet_potentialInterceptGroup (U : Set (Fin 5 → ℝ))
    (hU : MeasurableSet U) (P : MvPolynomial (Fin 2) ℝ)
    (time scale : ℝ) (C : ℤ) : MeasurableSet (potentialInterceptGroup U P time scale C) :=
  hU.inter (measurableSet_eq_fun
    (((scalarErrorPolynomial P time).continuous_eval.measurable.div_const scale).floor)
    measurable_const)

/-- The midpoint bin adds only half a bin to the actual residual variation;
the potential may have any degree. -/
theorem potentialInterceptGroup_fit (U : Set (Fin 5 → ℝ))
    (P : MvPolynomial (Fin 2) ℝ) (time scale : ℝ) (hscale : 0 < scale)
    (C : ℤ) {b : Fin 5 → ℝ} (hb : b ∈ potentialInterceptGroup U P time scale C)
    (t E : ℝ)
    (hvariation : |eval b (scalarErrorPolynomial P t) -
      eval b (scalarErrorPolynomial P time)| ≤ E) :
    |scalarX b t - eval ![t, scalarY b t] P - interceptCenter scale C| ≤ E + scale / 2 := by
  rw [← eval_scalarErrorPolynomial]
  have hcenter := interceptCenter_sub_bound hscale C hb.2
  exact (abs_sub_le _ (eval b (scalarErrorPolynomial P time)) _).trans
    (add_le_add hvariation (by simpa only [abs_sub_comm] using hcenter))

theorem potentialInterceptGroup_label_mem (U : Set (Fin 5 → ℝ))
    (P : MvPolynomial (Fin 2) ℝ) (time scale R : ℝ) (hscale : 0 < scale)
    (hbound : ∀ b ∈ U, |eval b (scalarErrorPolynomial P time)| ≤ R)
    (C : ℤ) (hC : (potentialInterceptGroup U P time scale C).Nonempty) :
    C ∈ Finset.Icc ⌊-R / scale⌋ ⌊R / scale⌋ := by
  obtain ⟨b, hb⟩ := hC
  obtain ⟨hl, hu⟩ := abs_le.mp (hbound b hb.1)
  rw [Finset.mem_Icc, ← hb.2]
  exact ⟨Int.floor_mono (div_le_div_of_nonneg_right hl hscale.le),
    Int.floor_mono (div_le_div_of_nonneg_right hu hscale.le)⟩

/-- An explicit finite interval of intercept labels covers the original
trajectory set exactly, before any mass pruning or degree restoration. -/
theorem biUnion_potentialInterceptGroup (U : Set (Fin 5 → ℝ))
    (P : MvPolynomial (Fin 2) ℝ) (time scale R : ℝ) (hscale : 0 < scale)
    (hbound : ∀ b ∈ U, |eval b (scalarErrorPolynomial P time)| ≤ R) :
    (⋃ C ∈ Finset.Icc ⌊-R / scale⌋ ⌊R / scale⌋,
      potentialInterceptGroup U P time scale C) = U := by
  apply Set.Subset.antisymm
  · intro b hb
    obtain ⟨C, _, hC⟩ := Set.mem_iUnion₂.mp hb
    exact hC.1
  · intro b hb
    let C : ℤ := ⌊eval b (scalarErrorPolynomial P time) / scale⌋
    have hgroup : b ∈ potentialInterceptGroup U P time scale C := ⟨hb, rfl⟩
    exact Set.mem_iUnion₂.mpr ⟨C,
      potentialInterceptGroup_label_mem U P time scale R hscale hbound C ⟨b, hgroup⟩, hgroup⟩

/-- Finite intercept enumeration preserves the unchanged original prior. -/
theorem sum_original_potentialInterceptGroup_mass (ν : Measure (Fin 5 → ℝ))
    (U : Set (Fin 5 → ℝ)) (hU : MeasurableSet U) (P : MvPolynomial (Fin 2) ℝ)
    (time scale R : ℝ) (hscale : 0 < scale)
    (hbound : ∀ b ∈ U, |eval b (scalarErrorPolynomial P time)| ≤ R) :
    (∑ C ∈ Finset.Icc ⌊-R / scale⌋ ⌊R / scale⌋,
      ν (potentialInterceptGroup U P time scale C)) = ν U := by
  rw [← measure_biUnion_finset, biUnion_potentialInterceptGroup U P time scale R hscale hbound]
  · intro C _ C' _ hne
    exact potentialInterceptGroup_disjoint U P time scale hne
  · intro C _
    exact measurableSet_potentialInterceptGroup U hU P time scale C

theorem potentialInterceptGroup_format (U : Set (Fin 5 → ℝ)) {H : ℝ} {D₀ D : ℕ}
    (hU : Fmt H D₀ U) (P : MvPolynomial (Fin 2) ℝ) (hP : P.totalDegree ≤ D)
    (time scale : ℝ) (C : ℤ) :
    Fmt (H + 2) (max D₀ (max 1 D)) (potentialInterceptGroup U P time scale C) := by
  have hfloor : Fmt 2 (max 1 D) {b : Fin 5 → ℝ |
      ⌊eval b (scalarErrorPolynomial P time) / scale⌋ = C} := by
    have hf : Fmt 2 (max 1 D) {b : Fin 5 → ℝ |
        ⌊eval b (MvPolynomial.C scale⁻¹ * scalarErrorPolynomial P time)⌋ = C} :=
      Submission.Lib.K4ScalarCoreTools.Finalization.fmt_floor_eq
        (MvPolynomial.C scale⁻¹ * scalarErrorPolynomial P time)
        ((degree_C_mul_le _ _).trans (scalarErrorPolynomial_degree_bound P hP time)) C
    exact hf.congr (by ext b; simp [div_eq_mul_inv, mul_comm])
  exact hU.inter hfloor

end
end Submission.Lib.K4ScalarCoreAssembly
