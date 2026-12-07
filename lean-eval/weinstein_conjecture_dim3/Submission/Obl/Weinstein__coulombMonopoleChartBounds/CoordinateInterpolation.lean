-- Adapted from this LOT tree, o008/x0023 at e7ce6a1, CoordinateInterpolation.lean.
import Submission.Obl.Weinstein__coulombMonopoleChartBounds.SobolevUniform
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Module.HahnBanach

/-! # Uniform interpolation in arbitrary real linear coordinates -/

noncomputable section

namespace Submission.Obl.Weinstein__coulombMonopoleChartBounds.SobolevUniform

open Set Metric MeasureTheory Module Real
open scoped Laplacian SchwartzMap ContDiff Topology

variable {X V W : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The root-mean-square integral without volume normalization. -/
def size₂ {Y Z : Type*} [MeasurableSpace Y] [NormedAddCommGroup Z] (μ : Measure Y) (f : Y → Z) :=
  √(∫ x, ‖f x‖^2 ∂μ)

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedSpace ℝ W] in
theorem integrable_sq (μ : Measure V) [IsFiniteMeasureOnCompacts μ] {v : V → W}
    (hv : Continuous v) (hs : HasCompactSupport v) : Integrable (fun y => ‖v y‖^2) μ := by
  have hv' : Continuous (fun y => ‖v y‖^2) := hv.norm.pow 2
  exact hv'.integrable_of_hasCompactSupport (hs.comp_left (g := fun w : W => ‖w‖^2) (by simp))

omit [MeasurableSpace X] [BorelSpace X] in
private theorem norm_laplacian_le (f : X → ℂ) (x : X) :
    ‖Δ f x‖ ≤ (finrank ℝ X : ℝ) * ‖iteratedFDeriv ℝ 2 f x‖ := by
  let b := stdOrthonormalBasis ℝ X
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  calc
    _ ≤ ∑ i, ‖iteratedFDeriv ℝ 2 f x ![b i,b i]‖ := norm_sum_le ..
    _ ≤ ∑ _i : Fin (finrank ℝ X), ‖iteratedFDeriv ℝ 2 f x‖ := Finset.sum_le_sum fun i _ => by
      simpa [Fin.prod_univ_two,b] using (iteratedFDeriv ℝ 2 f x).le_opNorm ![b i,b i]
    _ = _ := by simp

/-- Compare norms between coordinate spaces using one fixed Haar factor. -/
private theorem coordinate_size (e : X ≃L[ℝ] V) (μ : Measure V) [μ.IsAddHaarMeasure] :
    ∃ J ≥ (1:ℝ), ∀ (z : X → ℂ) (m : V → ℝ) (D : ℝ), 0 ≤ D → Integrable (fun y => m y ^ 2) μ →
      (∀ x, ‖z x‖ ≤ D * m (e x)) → size₂ volume z ≤ J * D * √(∫ y, m y^2 ∂μ) := by
  let η := (volume : Measure X).map e
  have he : MeasurableEmbedding (e : X → V) := e.toHomeomorph.measurableEmbedding
  have hm := Measure.isAddLeftInvariant_eq_smul η μ
  let j := Measure.addHaarScalarFactor η μ
  have hm' : η = j • μ := hm
  let J := max 1 (√(j:ℝ))
  refine ⟨J,le_max_left ..,fun z m D hD hi hz => ?_⟩
  have hI : Integrable (fun x : X => (m (e x))^2) := by
    change Integrable ((fun y => m y^2) ∘ e) volume
    apply he.integrable_map_iff.mp
    change Integrable (fun y => m y^2) η
    rw [hm']; exact hi.smul_measure_nnreal
  have measure_eq : (∫ x : X, (m (e x))^2) = (j:ℝ) * (∫ y, m y^2 ∂μ) := by
    change (∫ x : X, (fun y => m y^2) (e x)) = _
    rw [← he.integral_map (μ := volume) (fun y => m y^2)]; change (∫ y, m y ^ 2 ∂η) = _
    rw [hm',integral_smul_nnreal_measure]; rfl
  have hle : (∫ x, ‖z x‖^2) ≤ D^2 * ((j:ℝ)*(∫ y, m y^2 ∂μ)) := by
    rw [← measure_eq,← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ (fun _ => sq_nonneg _)) (hI.const_mul _) (ae_of_all _ fun x => ?_)
    change ‖z x‖^2 ≤ D^2 * (m (e x))^2
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hz x) 2
  unfold size₂
  apply (Real.sqrt_le_sqrt hle).trans
  rw [Real.sqrt_mul (sq_nonneg D), Real.sqrt_sq hD,Real.sqrt_mul j.coe_nonneg]
  calc
    _ = (√(j:ℝ))*D * √(∫ y, m y^2 ∂μ) := by ring
    _ ≤ _ := by gcongr; exact le_max_right ..

set_option maxHeartbeats 600000 in
/-- Evaluation of a compactly supported smooth function is bounded by its
zeroth and second derivatives in any finite-dimensional chart of dimension
at most three. The second derivative coefficient may be taken arbitrarily small. -/
theorem coordinate_sup_bound (e : X ≃L[ℝ] V) (hd : finrank ℝ X < 4) (μ : Measure V) [μ.IsAddHaarMeasure]
    {ε : ℝ} (hε : 0 < ε) : ∃ C ≥ (0:ℝ), ∀ (f : V → W), ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ x, ‖f x‖ ≤ C * size₂ μ f + ε * size₂ μ (iteratedFDeriv ℝ 2 f) := by
  obtain ⟨J,hJ,transfer⟩ := coordinate_size e μ
  let D := (finrank ℝ X : ℝ) * ‖e.toContinuousLinearMap‖^2
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let δ := ε / (1+J*D)
  have hJ' : 0 ≤ J := zero_le_one.trans hJ
  have hpos : 0 < 1+J*D := by positivity
  obtain ⟨C,hC,sup⟩ := sup_bound (F := ℂ) hd (ε := δ) (div_pos hε hpos)
  refine ⟨C*J,mul_nonneg hC hJ',fun f hf hc x => ?_⟩
  obtain ⟨l,hl,hlx⟩ := exists_dual_vector'' ℝ (f x)
  let T := Complex.ofRealCLM.comp l
  have hT : ‖T‖ ≤ 1 := T.opNorm_le_bound zero_le_one fun w => by
    change ‖((l w:ℝ):ℂ)‖ ≤ 1*‖w‖
    rw [Complex.norm_real,one_mul]
    simpa only [one_mul] using l.le_of_opNorm_le hl w
  let q := T ∘ f ∘ e
  have hq : ContDiff ℝ ∞ q := T.contDiff.comp (hf.comp e.contDiff)
  have hqc : HasCompactSupport q := (hc.comp_isClosedEmbedding e.toHomeomorph.isClosedEmbedding).comp_left (map_zero T)
  let z := hqc.toSchwartzMap hq
  have vmax := sup z (e.symm x)
  have value : ‖z (e.symm x)‖ = ‖f x‖ := by
    change ‖((l (f (e (e.symm x))) : ℝ):ℂ)‖ = _
    simp [e.apply_symm_apply,hlx,Complex.norm_real]
  rw [value] at vmax
  have zeroth := transfer q (fun y => ‖f y‖) 1 zero_le_one (integrable_sq μ hf.continuous hc) (fun y => by
    exact T.le_of_opNorm_le hT _)
  have hD2 := hf.continuous_iteratedFDeriv (m := 2) (by simp)
  have second := transfer (fun y => (Δ z) y) (fun y => ‖iteratedFDeriv ℝ 2 f y‖) D hD
    (integrable_sq μ hD2 (hc.iteratedFDeriv 2)) (fun y => by
      rw [SchwartzMap.laplacian_apply]
      apply (norm_laplacian_le q y).trans
      have h₁ := T.norm_iteratedFDeriv_comp_left ((hf.comp e.contDiff).contDiffAt (x := y)) (n := 2) (by simp)
      have h₂ := e.toContinuousLinearMap.iteratedFDeriv_comp_right hf y (i := 2) (by simp)
      have h₃ := (iteratedFDeriv ℝ 2 f (e y)).norm_compContinuousLinearMap_le (fun _ : Fin 2 => e.toContinuousLinearMap)
      change ‖iteratedFDeriv ℝ 2 q y‖ ≤ _ at h₁
      change iteratedFDeriv ℝ 2 (f ∘ e) y = _ at h₂
      rw [h₂] at h₁
      simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h₃
      calc
        _ ≤ (finrank ℝ X : ℝ) * (‖T‖ * (‖iteratedFDeriv ℝ 2 f (e y)‖ * ‖e.toContinuousLinearMap‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (h₁.trans (mul_le_mul_of_nonneg_left h₃ (norm_nonneg T))) (Nat.cast_nonneg _)
        _ ≤ (finrank ℝ X : ℝ) * (1 * (‖iteratedFDeriv ℝ 2 f (e y)‖ * ‖e.toContinuousLinearMap‖ ^ 2)) := by gcongr
        _ = D * ‖iteratedFDeriv ℝ 2 f (e y)‖ := by dsimp [D]; ring)
  have scale : δ * (J*D) ≤ ε := by
    have heq : δ * (1+J*D) = ε := div_mul_cancel₀ _ hpos.ne'
    nlinarith only [heq,(div_pos hε hpos).le]
  have z₀ : ‖z.toLp 2 (volume : Measure X)‖ ≤ J*1*size₂ μ f := by
    rw [norm_L2 z]
    exact zeroth
  have z₂ : ‖(Δ z).toLp 2 (volume : Measure X)‖ ≤ J*D*size₂ μ (iteratedFDeriv ℝ 2 f) := by
    rw [norm_L2 (Δ z)]
    exact second
  calc
    ‖f x‖ ≤ C*‖z.toLp 2 (volume : Measure X)‖ + δ*‖(Δ z).toLp 2 (volume : Measure X)‖ := vmax
    _ ≤ C*(J*1*size₂ μ f) + δ*(J*D*size₂ μ (iteratedFDeriv ℝ 2 f)) :=
      add_le_add (mul_le_mul_of_nonneg_left z₀ hC) (mul_le_mul_of_nonneg_left z₂ (div_pos hε hpos).le)
    _ ≤ _ := by
      rw [mul_one,← mul_assoc,← mul_assoc]
      exact add_le_add_right (mul_le_mul_of_nonneg_right scale (Real.sqrt_nonneg _)) _

end Submission.Obl.Weinstein__coulombMonopoleChartBounds.SobolevUniform
