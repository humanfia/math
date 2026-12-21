/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/Filling/Broad/ContinuousBreadth.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1015, commit 2dc55c9aa24de2b53dd248fb781998584b975e84.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/Filling/Broad/ContinuousBreadth.lean.
   Concrete original-law construction; no completion end theorem is used. -/
-- Adapted from this LOT tree, o267, session x1028, commit 4316121bf6f0e665480e4dc793a0b157f9e74aeb,
-- file Submission/Obl/k4_original_potential_reference_completion/Broad/ContinuousBreadth.lean. Existing attributions are retained below.
/- Adapted from this LOT tree, obligation o204, session x0706, branch x0706, commit
   7d685445d6f7737c24b290b9e94f6556b575e750, file Submission/Obl/k4_uniform_sampled_isotropic_branches/ContinuousBreadth.lean
   (namespace renamed to Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Filling.Broad; Native.* read as x0945's adapted Narrowing.*).
   The attributions that file carries are kept below. -/
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Filling.Broad.BaseFilling
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Filling.Broad.Field.MeasureCapture
import Submission.Lib.K4DeterminantBreadth

/-!
A determinant moment floor follows from breadth of the SAME original
finite law. Finite capture changes only directions; its weights are exact
original cell masses, and its error is paid in that law's total mass.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Filling.Broad

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

/-- The determinant moment of a finite direction capture is exactly the
finite determinant sum with ORIGINAL code-fiber masses. -/
theorem finite_capture_determinant_moment
    {X : Type*} [MeasurableSpace X] {d n : ℕ}
    (μ : Measure X) [IsFiniteMeasure μ] (code : X → Fin n) (hcode : Measurable code)
    (rep : Fin n → X) (e : X → EuclideanSpace ℝ (Fin d)) :
    (∫⁻ l : Fin d → X, ENNReal.ofReal
      |Matrix.det (Matrix.of fun i j : Fin d => e (rep (code (l i))) j)|
      ∂Measure.pi (fun _ : Fin d => μ)).toReal =
    ∑ l : Fin d → Fin n,
      |Matrix.det (Matrix.of fun i j : Fin d => e (rep (l i)) j)| *
        ∏ i, Field.codeWeight μ code (l i) := by
  classical
  let C : (Fin d → X) → (Fin d → Fin n) := fun l i => code (l i)
  let F : (Fin d → Fin n) → ENNReal := fun l => ENNReal.ofReal
    |Matrix.det (Matrix.of fun i j : Fin d => e (rep (l i)) j)|
  have hC : Measurable C := measurable_pi_iff.mpr (fun i => hcode.comp (measurable_pi_apply i))
  have hmap : (Measure.pi (fun _ : Fin d => μ)).map C =
      Measure.pi (fun _ : Fin d => μ.map code) :=
    Measure.pi_map_pi (fun _ => hcode.aemeasurable)
  change (∫⁻ l, F (C l) ∂Measure.pi (fun _ : Fin d => μ)).toReal = _
  rw [← lintegral_map (measurable_of_finite F) hC, hmap, lintegral_fintype]
  rw [ENNReal.toReal_sum (fun l _ =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
  apply Finset.sum_congr rfl
  intro l _
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
    Measure.pi_singleton, ENNReal.toReal_prod, Measure.map_apply hcode (measurableSet_singleton _),
    Field.codeWeight, measureReal_def]


/-- Breadth of an ORIGINAL finite law gives its actual continuous
three-direction determinant moment. No normalization by a selected group
mass and no finite support assumption is needed. -/
theorem unit_three_determinant_moment_of_breadth
    {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ]
    (e : X → EuclideanSpace ℝ (Fin 3)) (he : Measurable e)
    (hunit : ∀ l, ‖e l‖ = 1) {ρ c : ℝ} (hρ : 0 < ρ) (hc : 0 < c)
    (hbroad : ∀ V : Submodule ℝ (EuclideanSpace ℝ (Fin 3)), Module.finrank ℝ V < 3 →
      c * μ.real univ ≤ μ.real {l | ρ ≤ Metric.infDist (e l) (V : Set _)}) :
    ENNReal.ofReal ((c * ρ / 2) ^ 3 / 2) * (μ univ) ^ 3 ≤
      ∫⁻ l : Fin 3 → X, ENNReal.ofReal
        |Matrix.det (Matrix.of fun i j : Fin 3 => e (l i) j)|
        ∂Measure.pi (fun _ : Fin 3 => μ) := by
  classical
  let A : ℝ := (c * ρ / 2) ^ 3
  let ε : ℝ := min (ρ / 2) (A / 36)
  have hA : 0 < A := by dsimp [A]; positivity
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hερ : ε ≤ ρ / 2 := min_le_left _ _
  have hεA : ε ≤ A / 36 := min_le_right _ _
  obtain ⟨n, code, rep, hcode, _, herror, _⟩ :=
    Field.exists_direction_event_capture e he hunit 0 (fun i => Fin.elim0 i)
      (fun i => Fin.elim0 i) ε hε
  let w : Fin n → ℝ := Field.codeWeight μ code
  have hw : ∀ i, 0 ≤ w i := fun _ => measureReal_nonneg
  have hcaptured : ∀ V : Submodule ℝ (EuclideanSpace ℝ (Fin 3)), Module.finrank ℝ V < 3 →
      c * ∑ i, w i ≤ ∑ i, if ρ - ε ≤ Metric.infDist (e (rep i)) (V : Set _) then w i else 0 := by
    intro V hV
    have hh := Field.capture_breadth μ code hcode rep e univ (by simp) ρ ε c herror
      (by intro V hV; simpa only [mem_univ, true_and] using hbroad V hV) V hV
    simpa only [Set.indicator_univ, mul_one, w] using hh
  have hfinite := Submission.Lib.K4DeterminantBreadth.det_weight_of_breadth
    (fun i => e (rep i)) w hw (ρ - ε) c (by linarith) hc.le hcaptured
  have hweights : (∑ i, w i) = μ.real univ := Field.sum_codeWeight μ code hcode
  rw [hweights] at hfinite
  have hfactor : A ≤ (c * (ρ - ε)) ^ 3 := by
    dsimp [A]
    gcongr
    nlinarith
  have hlower : A * (μ.real univ) ^ 3 ≤
      (∫⁻ l : Fin 3 → X, ENNReal.ofReal
        |Matrix.det (Matrix.of fun i j : Fin 3 => e (rep (code (l i))) j)|
        ∂Measure.pi (fun _ : Fin 3 => μ)).toReal := by
    rw [finite_capture_determinant_moment μ code hcode rep e]
    exact (mul_le_mul_of_nonneg_right hfactor (by positivity)).trans hfinite
  let moment : ENNReal := ∫⁻ l : Fin 3 → X, ENNReal.ofReal
    |Matrix.det (Matrix.of fun i j : Fin 3 => e (l i) j)|
    ∂Measure.pi (fun _ : Fin 3 => μ)
  have hmoment : moment ≠ ⊤ := unit_three_determinant_moment_finite μ e hunit
  have hpoint (l : Fin 3 → X) :
      ENNReal.ofReal |Matrix.det (Matrix.of fun i j : Fin 3 => e (rep (code (l i))) j)| ≤
        ENNReal.ofReal |Matrix.det (Matrix.of fun i j : Fin 3 => e (l i) j)| +
          ENNReal.ofReal (18 * ε) := by
    have hh := Submission.Lib.K4ContinuousKakeya.abs_det_sub_le
      (fun i => e (rep (code (l i)))) (fun i => e (l i)) ε
      (fun i => (hunit _).le) (fun i => (hunit _).le)
      (fun i => by simpa only [dist_eq_norm, norm_sub_rev] using herror (l i))
    norm_num at hh
    rw [← ENNReal.ofReal_add (abs_nonneg _) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = |(Matrix.det (Matrix.of fun i j : Fin 3 => e (rep (code (l i))) j) -
          Matrix.det (Matrix.of fun i j : Fin 3 => e (l i) j)) +
          Matrix.det (Matrix.of fun i j : Fin 3 => e (l i) j)| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)
  have hcomparison : (∫⁻ l : Fin 3 → X, ENNReal.ofReal
      |Matrix.det (Matrix.of fun i j : Fin 3 => e (rep (code (l i))) j)|
      ∂Measure.pi (fun _ : Fin 3 => μ)) ≤
      moment + ENNReal.ofReal (18 * ε) * (μ univ) ^ 3 := by
    refine (lintegral_mono hpoint).trans_eq ?_
    rw [lintegral_add_left (by fun_prop), lintegral_const, Measure.pi_univ]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, moment]
  have herrorfinite : ENNReal.ofReal (18 * ε) * (μ univ) ^ 3 ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top (measure_ne_top μ univ))
  have hcomparisonReal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨hmoment, herrorfinite⟩) hcomparison
  rw [ENNReal.toReal_add hmoment herrorfinite, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (show 0 ≤ 18 * ε by positivity), ENNReal.toReal_pow] at hcomparisonReal
  have hreal : A / 2 * (μ.real univ) ^ 3 ≤ moment.toReal := by
    have hE : 18 * ε ≤ A / 2 := by linarith
    have hnonneg : 0 ≤ (μ.real univ) ^ 3 := by positivity
    have hh := mul_le_mul_of_nonneg_right hE hnonneg
    change _ ≤ moment.toReal + 18 * ε * (μ.real univ) ^ 3 at hcomparisonReal
    linarith
  apply (ENNReal.toReal_le_toReal
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top (measure_ne_top μ univ)))
    hmoment).mp
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (show 0 ≤ A / 2 by positivity),
    ENNReal.toReal_pow, measureReal_def, A] using hreal

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Filling.Broad
