-- Adapted from this LOT tree o173/x0598, commit b7284666,
-- Submission/Obl/k4_quadratic_cover_to_analytical_atlas/OriginalPolynomialBounds.lean (namespace renamed).

import Submission.Obl.k4_clean_cover_graph_atlas.DiscriminantRemez
import Submission.Obl.k4_clean_cover_graph_atlas.PacketCoords
import Submission.Obl.k4_clean_cover_graph_atlas.LocalProjection

namespace Submission.Obl.k4_clean_cover_graph_atlas

open Set Metric MeasureTheory MvPolynomial Submission.Lib.K4QuadraticSheets

noncomputable def realDilatePolynomial (S : ℝ) (P : MvPolynomial (Fin 3) ℝ) :
    MvPolynomial (Fin 3) ℝ := eval₂ C (fun i => C S * X i) P

theorem eval_realDilatePolynomial (S : ℝ) (P : MvPolynomial (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    eval (fun j => x j) (realDilatePolynomial S P) = eval (fun j => (S • x) j) P := by
  rw [realDilatePolynomial, eval_eval₂]
  simp only [map_mul, eval_C, eval_X, PiLp.smul_apply, smul_eq_mul]
  simp only [MvPolynomial.eval]
  congr 1
  ext r
  simp

theorem totalDegree_realDilatePolynomial_le (S : ℝ) (P : MvPolynomial (Fin 3) ℝ) :
    (realDilatePolynomial S P).totalDegree ≤ P.totalDegree := by
  have hlin (i : Fin 3) : (C S * X i : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 1 := by
    apply (totalDegree_mul _ _).trans
    simp [totalDegree_X]
  simpa only [realDilatePolynomial, one_mul] using
    totalDegree_eval₂C_le (fun i => C S * X i) (s := 1) hlin P

/-- A coefficient bound from the unchanged original law, allowing an arbitrary
base ball of radius S/2. Only the canonical measurable polynomial sublevel set is
used. Dilation costs exactly S^3 in the density ceiling. -/
theorem exists_original_polynomial_coefficient_bound (h : algebraicRemez) (D : ℕ) :
    ∃ K C : ℝ, 0 < K ∧ 1 ≤ C ∧
      ∀ {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
        (base : Z → EuclideanSpace ℝ (Fin 3)), Measurable base →
      ∀ P : MvPolynomial (Fin 3) ℝ, P.totalDegree ≤ D →
      ∀ S H m θ V : ℝ, 1 ≤ S → 0 < H → 0 < θ → θ ≤ 1 → 0 ≤ V →
      μ.map base ≤ ENNReal.ofReal H • volume → ENNReal.ofReal m ≤ μ univ →
      ENNReal.ofReal θ * volume (closedBall (0 : EuclideanSpace ℝ (Fin 3)) (1 / 2)) ≤
        ENNReal.ofReal (m / (H * S ^ 3)) →
      (∀ᵐ z ∂μ, ‖base z‖ ≤ S / 2 ∧ |eval (fun i => (base z) i) P| ≤ V) →
      ∀ e, |P.coeff e| ≤ K * (C * θ ^ (-C) * V) := by
  obtain ⟨K, hK, hcoeff⟩ := exists_polynomial_coefficient_bound 3 D
  obtain ⟨C, hC, hremez⟩ := exists_real_polynomial_remez h 3 D
  refine ⟨K, C, hK, hC, ?_⟩
  intro Z _ μ base hbase P hP S H m θ V hS hH hθ hθ1 hV hcap hmass hθmass htrace e
  have hSpos : 0 < S := by linarith
  let b := (localComparisonBase (0 : EuclideanSpace ℝ (Fin 3)) S) ∘ base
  let ν := μ.map b
  let Q := realDilatePolynomial S P
  let E : Set (EuclideanSpace ℝ (Fin 3)) := closedBall 0 (1 / 2) ∩
    {x | |eval (fun i => x i) Q| ≤ V}
  have hb : Measurable b := (measurable_localComparisonBase _ _).comp hbase
  have heval : Continuous (fun x : EuclideanSpace ℝ (Fin 3) => eval (fun i => x i) Q) :=
    (MvPolynomial.continuous_eval Q).comp (PiLp.continuous_ofLp 2 _)
  have hE : MeasurableSet E := isClosed_closedBall.measurableSet.inter
    (measurableSet_le heval.abs.measurable measurable_const)
  have hνcap : ν ≤ ENNReal.ofReal (H * S ^ 3) • volume := by
    have hc := local_comparison_base_law_le (μ.map base) (ENNReal.ofReal H) hcap 0 hSpos
    rw [Measure.map_map (measurable_localComparisonBase _ _) hbase,
      ← ENNReal.ofReal_mul hH.le] at hc
    exact hc
  have hscale (z : Z) : S • b z = base z := by
    simp [b, localComparisonBase, smul_smul, hSpos.ne']
  have hsupport : ν Eᶜ = 0 := by
    dsimp only [ν]
    rw [Measure.map_apply hb hE.compl]
    apply ae_iff.mp
    filter_upwards [htrace] with z hz
    have hnorm : ‖b z‖ ≤ (1 : ℝ) / 2 := by
      calc
        _ = S⁻¹ * ‖base z‖ := by
          simp only [b, Function.comp_apply, localComparisonBase, sub_zero, norm_smul,
            Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hSpos)]
        _ ≤ S⁻¹ * (S / 2) := mul_le_mul_of_nonneg_left hz.1 (inv_nonneg.mpr hSpos.le)
        _ = 1 / 2 := by field_simp
    refine ⟨?_, ?_⟩
    · simpa only [mem_closedBall, dist_zero_right] using hnorm
    · change |eval (fun i => (b z) i) (realDilatePolynomial S P)| ≤ V
      rw [eval_realDilatePolynomial, hscale]
      exact hz.2
  have hνmass : ENNReal.ofReal m ≤ ν univ := by
    simpa only [ν, Measure.map_apply hb MeasurableSet.univ, preimage_univ] using hmass
  have hvol : ENNReal.ofReal θ * volume (closedBall (0 : EuclideanSpace ℝ (Fin 3)) (1 / 2)) ≤
      volume E := hθmass.trans (projection_volume_floor ν volume E hE (by positivity) hνcap hsupport hνmass)
  have hQdegree : Q.totalDegree ≤ D := (totalDegree_realDilatePolynomial_le S P).trans hP
  have hglobal (x : EuclideanSpace ℝ (Fin 3)) (hx : ‖x‖ ≤ (1 : ℝ) / 2) :
      |eval (fun i => x i) P| ≤ C * θ ^ (-C) * V := by
    have hSi : S⁻¹ ≤ 1 := (inv_le_one₀ hSpos).mpr hS
    have hnorm : ‖S⁻¹ • x‖ ≤ (1 : ℝ) / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hSpos)]
      calc
        _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hSi (norm_nonneg x)
        _ ≤ _ := by simpa only [one_mul] using hx
    have hh := hremez Q hQdegree E θ V hE inter_subset_left hθ hθ1 hV hvol
      (fun _ hx => hx.2) (S⁻¹ • x) hnorm
    rw [eval_realDilatePolynomial] at hh
    simpa only [smul_smul, mul_inv_cancel₀ hSpos.ne', one_smul] using hh
  exact hcoeff P hP _ (by positivity) hglobal e

/-- The normalized candidate and old tests obtain discriminant coefficient bounds
from original incidence mass and an original base cap, without a measurable image
hypothesis. The same constants work for both tests. -/
theorem exists_original_normalized_discriminant_bound (h : algebraicRemez) :
    ∃ K C : ℝ, 0 < K ∧ 1 ≤ C ∧
      ∀ {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
        (base : Z → EuclideanSpace ℝ (Fin 3)), Measurable base →
      ∀ (hidden : Z → ℝ) (P : MvPolynomial (Fin 4) ℝ), P.totalDegree ≤ 2 →
      ∀ S H m θ δ U : ℝ, 1 ≤ S → 0 < H → 0 < θ → θ ≤ 1 → 0 < δ → 0 ≤ U →
      μ.map base ≤ ENNReal.ofReal H • volume → ENNReal.ofReal m ≤ μ univ →
      ENNReal.ofReal θ * volume (closedBall (0 : EuclideanSpace ℝ (Fin 3)) (1 / 2)) ≤
        ENNReal.ofReal (m / (H * S ^ 3)) → |qc P| ≤ U / δ →
      (∀ᵐ z ∂μ, ‖base z‖ ≤ S / 2 ∧
        |eval (Fin.snoc (fun i => (base z) i) (hidden z) : Fin 4 → ℝ) P| ≤ U * δ ∧
        |eval (Fin.snoc (fun i => (base z) i) (hidden z) : Fin 4 → ℝ) (pderiv 3 P)| ≤ U) →
      ∀ e, |(qbPoly P * qbPoly P - MvPolynomial.C (2 * qc P) * qcPoly P).coeff e| ≤
        K * (C * θ ^ (-C) * (3 * U ^ 2)) := by
  obtain ⟨K, C, hK, hC, hbound⟩ := exists_original_polynomial_coefficient_bound h 2
  refine ⟨K, C, hK, hC, ?_⟩
  intro Z _ μ base hbase hidden P hP S H m θ δ U hS hH hθ hθ1 hδ hU hcap hmass hθmass hcurv htrace e
  have hb := totalDegree_qbPoly_le hP
  have hc := totalDegree_qcPoly_le hP
  have hdegree : (qbPoly P * qbPoly P - MvPolynomial.C (2 * qc P) * qcPoly P).totalDegree ≤ 2 := by
    apply (totalDegree_sub _ _).trans
    apply max_le
    · exact (totalDegree_mul _ _).trans (by omega)
    · apply (totalDegree_mul _ _).trans
      rw [totalDegree_C, zero_add]
      exact hc
  apply hbound μ base hbase _ hdegree S H m θ (3 * U ^ 2) hS hH hθ hθ1 (by positivity)
    hcap hmass hθmass
  filter_upwards [htrace] with z hz
  obtain ⟨hnorm, hvalue, hder⟩ := hz
  rw [eval_snoc_quadratic' hP] at hvalue
  rw [eval_snoc_pderiv' hP] at hder
  have hcurv' : |2 * (qc P / 2)| ≤ U / δ := by simpa only [show 2 * (qc P / 2) = qc P by ring] using hcurv
  have hd := quadratic_discriminant_point_bound hδ hU hvalue hder hcurv'
  refine ⟨hnorm, ?_⟩
  simpa only [map_sub, map_mul, eval_C, show 4 * (qc P / 2) = 2 * qc P by ring, pow_two] using hd

end Submission.Obl.k4_clean_cover_graph_atlas
