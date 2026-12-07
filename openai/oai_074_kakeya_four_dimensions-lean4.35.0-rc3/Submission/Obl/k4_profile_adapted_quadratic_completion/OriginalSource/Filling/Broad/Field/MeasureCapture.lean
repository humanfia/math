/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/Filling/Broad/Field/MeasureCapture.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1015, commit 2dc55c9aa24de2b53dd248fb781998584b975e84.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/Filling/Broad/Field/MeasureCapture.lean.
   Concrete original-law construction; no completion end theorem is used. -/
-- Adapted from this LOT tree, o267, session x1028, commit 4316121bf6f0e665480e4dc793a0b157f9e74aeb,
-- file Submission/Obl/k4_original_potential_reference_completion/Broad/Field/MeasureCapture.lean. Existing attributions are retained below.
/- Adapted from this LOT tree, obligation o204, session x0706, branch x0706, commit
   7d685445d6f7737c24b290b9e94f6556b575e750, file Submission/Obl/k4_uniform_sampled_isotropic_branches/Field/MeasureCapture.lean
   (namespace renamed to Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Filling.Broad; Native.* read as x0945's adapted Narrowing.*).
   The attributions that file carries are kept below. -/
-- Adapted from this LOT tree, o106, session x0352, branch x0352,
-- commit 4068f3c7080511495f27660be41fee579e1655e1.
-- Original file: Submission/Obl/k4_isotropic_path_improvement/MeasureCapture.lean
-- Earlier source attributions below are retained.

import Submission.Lib.K4ContinuousPlanks.Discretization
import Submission.Obl.k4_adapted_oscillation_tests.Glue

/-!
Finite capture of a continuous line law. A finite code records exact tube
membership at the tested cells and approximates only the direction. Its
weights are masses under the unchanged original measure.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Filling.Broad.Field

open MeasureTheory Set
open scoped BigOperators

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

def codeWeight {n : ℕ} (μ : Measure Ω) (code : Ω → Fin n) (i : Fin n) : ℝ :=
  μ.real (code ⁻¹' {i})

theorem sum_codeWeight {n : ℕ} (μ : Measure Ω) [IsFiniteMeasure μ]
    (code : Ω → Fin n) (hcode : Measurable code) :
    (∑ i, codeWeight μ code i) = μ.real univ := by
  simpa only [codeWeight, Finset.coe_univ, preimage_univ] using
    sum_measureReal_preimage_singleton (μ := μ) Finset.univ
      (fun i _ => hcode (measurableSet_singleton i))

theorem sum_codeWeight_predicate {n : ℕ} (μ : Measure Ω) [IsFiniteMeasure μ]
    (code : Ω → Fin n) (hcode : Measurable code) (P : Fin n → Prop) [DecidablePred P] :
    (∑ i, if P i then codeWeight μ code i else 0) = μ.real {x | P (code x)} := by
  classical
  rw [← Finset.sum_filter]
  have h := sum_measureReal_preimage_singleton (μ := μ) (Finset.univ.filter P)
    (fun i _ => hcode (measurableSet_singleton i))
  have hset : code ⁻¹' (↑(Finset.univ.filter P) : Set (Fin n)) = {x | P (code x)} := by
    ext x
    simp
  rw [hset] at h
  exact h

/-- Exact event information in the code preserves its original measure. -/
theorem sum_codeWeight_indicator {n : ℕ} (μ : Measure Ω) [IsFiniteMeasure μ]
    (code : Ω → Fin n) (hcode : Measurable code) (rep : Fin n → Ω) (S : Set Ω)
    (hS : ∀ x, rep (code x) ∈ S ↔ x ∈ S) :
    (∑ i, codeWeight μ code i * S.indicator (fun _ => (1 : ℝ)) (rep i)) = μ.real S := by
  classical
  simp only [Set.indicator_apply, mul_ite, mul_one, mul_zero]
  rw [sum_codeWeight_predicate μ code hcode]
  congr 1
  ext x
  exact hS x

omit [MeasurableSpace Ω] in
/-- Direction error costs an additive amount in distance from every subspace. -/
theorem infDist_representative_lower {d : ℕ}
    (e : Ω → EuclideanSpace ℝ (Fin d)) {n : ℕ} (code : Ω → Fin n) (rep : Fin n → Ω)
    (ε : ℝ) (herr : ∀ x, dist (e x) (e (rep (code x))) ≤ ε)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (x : Ω) (ρ : ℝ)
    (hx : ρ ≤ Metric.infDist (e x) (V : Set _)) :
    ρ - ε ≤ Metric.infDist (e (rep (code x))) (V : Set _) := by
  have h := Metric.infDist_le_infDist_add_dist
    (x := e x) (y := e (rep (code x))) (s := (V : Set _))
  linarith [herr x]

/-- Breadth survives finite capture, with the original cell mass as denominator. -/
theorem capture_breadth {d n : ℕ} (μ : Measure Ω) [IsFiniteMeasure μ]
    (code : Ω → Fin n) (hcode : Measurable code) (rep : Fin n → Ω)
    (e : Ω → EuclideanSpace ℝ (Fin d)) (S : Set Ω)
    (hS : ∀ x, rep (code x) ∈ S ↔ x ∈ S)
    (ρ ε c : ℝ) (herr : ∀ x, dist (e x) (e (rep (code x))) ≤ ε)
    (hbroad : ∀ V : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ V < d →
      c * μ.real S ≤ μ.real {x | x ∈ S ∧ ρ ≤ Metric.infDist (e x) (V : Set _)}) :
    ∀ V : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ V < d →
      c * (∑ i, codeWeight μ code i * S.indicator (fun _ => (1 : ℝ)) (rep i)) ≤
        ∑ i, if ρ - ε ≤ Metric.infDist (e (rep i)) (V : Set _) then
          codeWeight μ code i * S.indicator (fun _ => (1 : ℝ)) (rep i) else 0 := by
  classical
  intro V hV
  rw [sum_codeWeight_indicator μ code hcode rep S hS]
  refine (hbroad V hV).trans ?_
  have hsubset : {x | x ∈ S ∧ ρ ≤ Metric.infDist (e x) (V : Set _)} ⊆
      {x | rep (code x) ∈ S ∧ ρ - ε ≤ Metric.infDist (e (rep (code x))) (V : Set _)} := by
    intro x hx
    exact ⟨(hS x).mpr hx.1, infDist_representative_lower e code rep ε herr V x ρ hx.2⟩
  refine (measureReal_mono hsubset).trans_eq ?_
  rw [← sum_codeWeight_predicate μ code hcode
    (fun i => rep i ∈ S ∧ ρ - ε ≤ Metric.infDist (e (rep i)) (V : Set _))]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Set.indicator_apply]
  split_ifs <;> simp_all


/-- Capture finitely many exact events and approximate a bounded direction
map, using actual representatives from the original parameter space. -/
theorem exists_bounded_vector_event_capture {d : ℕ} (e : Ω → EuclideanSpace ℝ (Fin d))
    (he : Measurable e) (K : ℝ) (hbound : ∀ x, ‖e x‖ ≤ K)
    (m : ℕ) (S : Fin m → Set Ω) (hS : ∀ j, MeasurableSet (S j))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, ∃ code : Ω → Fin n, ∃ rep : Fin n → Ω,
      Measurable code ∧ (∀ i, code (rep i) = i) ∧
      (∀ x, dist (e x) (e (rep (code x))) ≤ ε) ∧
      ∀ j x, rep (code x) ∈ S j ↔ x ∈ S j := by
  classical
  let flags : Ω → Fin m → Bool := fun x j => decide (x ∈ S j)
  have hflags : Measurable flags := by
    apply Measurable.of_eval
    intro j
    apply measurable_to_bool
    convert hS j using 1
    ext x
    simp [flags]
  let flagCode : SimpleFunc Ω (Fin m → Bool) :=
    ⟨flags, fun z => hflags (measurableSet_singleton z), Set.toFinite _⟩
  have he' : Measurable (fun x j => e x j) :=
    (PiLp.continuous_ofLp 2 (fun _ : Fin d => ℝ)).measurable.comp he
  have hcoord : ∀ x j, |e x j| ≤ K := by
    intro x j
    have h := PiLp.norm_apply_le (e x) j
    simp only [Real.norm_eq_abs] at h
    exact h.trans (hbound x)
  let dirCode := Submission.Lib.K4ContinuousPlanks.boundedFloorCode
    (fun x j => e x j) he' K hcoord (ε / ((d : ℝ) + 1)) (by positivity)
  obtain ⟨n, code, rep, hcode, hrep, hsame⟩ :=
    Submission.Lib.K4ContinuousPlanks.finite_code_representatives (dirCode.pair flagCode)
  refine ⟨n, code, rep, hcode, hrep, ?_, ?_⟩
  · intro x
    have hdir (j : Fin d) : ⌊e (rep (code x)) j / (ε / ((d : ℝ) + 1))⌋ = ⌊e x j / (ε / ((d : ℝ) + 1))⌋ := by
      exact congrFun (congrArg Prod.fst (hsame x)) j
    have hdiff (j : Fin d) : |e x j - e (rep (code x)) j| ≤ ε / ((d : ℝ) + 1) := by
      have h := Int.abs_sub_lt_one_of_floor_eq_floor (hdir j).symm
      rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < ε / ((d : ℝ) + 1))] at h
      exact ((div_lt_one (by positivity : 0 < ε / ((d : ℝ) + 1))).mp h).le
    have hnorm := Submission.Obl.k4_adapted_oscillation_tests.norm_apply_le_sum_abs
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) (fun i => by simp)
      (e x - e (rep (code x)))
    change ‖e x - e (rep (code x))‖ ≤ _ at hnorm
    rw [dist_eq_norm]
    refine hnorm.trans ?_
    calc
      ∑ j : Fin d, |(e x - e (rep (code x))) j| ≤ ∑ _j : Fin d, ε / ((d : ℝ) + 1) :=
        Finset.sum_le_sum (fun j _ => hdiff j)
      _ = (d : ℝ) * (ε / ((d : ℝ) + 1)) := by simp
      _ ≤ ε := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < (d : ℝ) + 1)]
        nlinarith
  · intro j x
    have hh : decide (rep (code x) ∈ S j) = decide (x ∈ S j) :=
      congrFun (congrArg Prod.snd (hsame x)) j
    simpa only [decide_eq_decide] using hh

/-- Unit directions are a special case of bounded-vector capture. -/
theorem exists_direction_event_capture {d : ℕ} (e : Ω → EuclideanSpace ℝ (Fin d))
    (he : Measurable e) (hunit : ∀ x, ‖e x‖ = 1)
    (m : ℕ) (S : Fin m → Set Ω) (hS : ∀ j, MeasurableSet (S j))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, ∃ code : Ω → Fin n, ∃ rep : Fin n → Ω,
      Measurable code ∧ (∀ i, code (rep i) = i) ∧
      (∀ x, dist (e x) (e (rep (code x))) ≤ ε) ∧
      ∀ j x, rep (code x) ∈ S j ↔ x ∈ S j :=
  exists_bounded_vector_event_capture e he 1 (fun x => (hunit x).le) m S hS ε hε

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Filling.Broad.Field
