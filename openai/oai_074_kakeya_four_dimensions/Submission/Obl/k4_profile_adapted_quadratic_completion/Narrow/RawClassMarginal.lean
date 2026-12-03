import Submission.Obl.k4_horizon_light_cell_mass.Observation
import Submission.Lib.K4MarginalAveraging.MarginalAE
import Submission.Obl.k4_native_base_flattening.AveragingBridge

/-!
Project full geometric class approximations to the actual original hidden-bin
observation. All hidden variables are integrated out before counting cells; the
L1 error has no factor counting hidden labels, and the same base mesh is kept.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow

open MeasureTheory Set
open scoped ENNReal
open Submission.Lib.K4MarginalAveraging
open Submission.Obl.k4_horizon_light_cell_mass
open Submission.Obl.k4_native_base_flattening (baseCoordinates)

noncomputable section

def rawClassFiber (F : Raw → ℝ) (w : Hidden) (z : Base) : ℝ :=
  F (rawSplit.symm (w, z))

theorem measurable_rawClassFiber {F : Raw → ℝ} (hF : Measurable F) :
    Measurable (Function.uncurry (rawClassFiber F)) :=
  hF.comp rawSplit.symm.measurable

def rawClassMarginal (B h : ℝ) (F : Raw → ℝ) : Observation → ℝ :=
  realCountedMarginal volume (rawClassFiber F) (fun q => hiddenLabel B h q.1)

theorem measurable_rawClassMarginal (B h : ℝ) {F : Raw → ℝ} (hF : Measurable F) :
    Measurable (rawClassMarginal B h F) :=
  realCountedMarginal_measurable volume _ (measurable_rawClassFiber hF) _
    ((hiddenLabel_measurable B h).comp measurable_fst)

theorem rawClassMarginal_nonneg (B h : ℝ) {F : Raw → ℝ} (hF : ∀ x, 0 ≤ F x)
    (o : Observation) : 0 ≤ rawClassMarginal B h F o := by
  classical
  apply integral_nonneg
  intro w
  dsimp [rawClassMarginal, realCountedMarginal]
  split_ifs
  · exact hF _
  · exact le_rfl

/-- This is a real measurable version of the actual observed law of the
unnormalized raw class. Divergent fibers form an observation-null set. -/
theorem map_rawObserve_classMarginal (B h : ℝ) {F : Raw → ℝ}
    (hF : Measurable F) (hFi : Integrable F volume) (hF0 : ∀ x, 0 ≤ F x) :
    (volume.withDensity (fun x => ENNReal.ofReal (F x))).map (rawObserve B h) =
      reference.withDensity (fun o => ENNReal.ofReal (rawClassMarginal B h F o)) := by
  have htransport := Submission.Obl.k4_native_shear_source_transport.map_withDensity_comp_equiv
    rawSplit.symm (rawSplit_measurePreserving.symm rawSplit)
    (fun x => ENNReal.ofReal (F x))
  rw [← htransport, Measure.map_map (rawObserve_measurable B h) rawSplit.symm.measurable]
  have hmap : rawObserve B h ∘ rawSplit.symm =
      fun q : Hidden × Base => (q.2, hiddenLabel B h q.1) := by
    funext q
    rw [Function.comp_apply, rawObserve_eq_split, MeasurableEquiv.apply_symm_apply]
  rw [hmap]
  exact map_counted_withDensity_real_of_integrable_product volume volume
    (rawClassFiber F) (measurable_rawClassFiber hF) _
    ((hiddenLabel_measurable B h).comp measurable_fst)
    ((rawSplit_measurePreserving.symm rawSplit).integrable_comp_of_integrable hFi)
    (fun w z => hF0 _)

/-- Exact raw class laws give exact ORIGINAL observation laws, without
changing the measure or dividing by the selected class mass. -/
theorem class_observation_density (μ : Measure State) (B h : ℝ)
    {F : Raw → ℝ} (hF : Measurable F) (hFi : Integrable F volume)
    (hF0 : ∀ x, 0 ≤ F x)
    (hlaw : μ.map rawChart = volume.withDensity (fun x => ENNReal.ofReal (F x))) :
    μ.map (pureMap B h) =
      reference.withDensity (fun o => ENNReal.ofReal (rawClassMarginal B h F o)) := by
  rw [pureMap_eq, ← Measure.map_map (rawObserve_measurable B h) rawChart_measurable,
    hlaw, map_rawObserve_classMarginal B h hF hFi hF0]

/-- Counted marginalization is an L1 contraction, even when the number
of original hidden bins grows polynomially with resolution. -/
theorem rawClassMarginal_error (B h : ℝ) {F g : Raw → ℝ}
    (hF : Measurable F) (hg : Measurable g) :
    (∫⁻ o, ENNReal.ofReal |rawClassMarginal B h F o - rawClassMarginal B h g o|
      ∂reference) ≤ Submission.Lib.K4ModelReduction.densityL1Distance volume F g := by
  apply (counted_marginal_lintegral_abs_sub_le_of_measurable volume volume
    (rawClassFiber F) (rawClassFiber g) (measurable_rawClassFiber hF)
    (measurable_rawClassFiber hg) _
    ((hiddenLabel_measurable B h).comp measurable_fst)).trans_eq
  exact (rawSplit_measurePreserving.symm rawSplit).lintegral_comp_emb
    rawSplit.symm.measurableEmbedding (fun x => ENNReal.ofReal |F x - g x|)

/-- Every original hidden label keeps the SAME base mesh after taking
the real observed marginal of an averaged geometric class. -/
theorem rawClassMarginal_same_cell (N B h : ℝ) (H : ℕ) {g : Raw → ℝ}
    (hg0 : ∀ x, 0 ≤ g x)
    (hcell : ∀ x y, (∀ i ∉ baseCoordinates, x i = y i) →
      (∀ i ∈ baseCoordinates, ⌊N ^ H * x i⌋ = ⌊N ^ H * y i⌋) → g x = g y)
    (z z' : Base) (hz : ∀ i, ⌊N ^ H * z i⌋ = ⌊N ^ H * z' i⌋) (code : ℤ) :
    rawClassMarginal B h g (z, code) = rawClassMarginal B h g (z', code) := by
  classical
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro w
  have hraw : g (rawSplit.symm (w, z)) = g (rawSplit.symm (w, z')) := by
    rw [rawSplit_symm_eq, rawSplit_symm_eq]
    apply (ENNReal.ofReal_eq_ofReal_iff (hg0 _) (hg0 _)).mp
    exact Submission.Obl.k4_native_base_flattening.joined_density_base_cells
      N H g hcell (WithLp.ofLp z) (WithLp.ofLp z') w hz
  dsimp [rawClassMarginal, realCountedMarginal, rawClassFiber]
  split_ifs <;> simp only [hraw]

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
