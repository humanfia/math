import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CutoffBoxes
import Submission.Lib.TetrahedronLocalization.Chambers

/- Adapted from this LOT tree, o003, x0008 at d9c9e16, PhysicalWeight.lean. -/

/-!
# A physical cutoff that vanishes on the pair diagonals

The ten factors depend only on the four positions. Extending their product
by zero when a scale vanishes gives a cutoff that is locally zero near
every collision. On regular configurations the weights eventually equal one.
-/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels

open Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors
open Submission.Lib.TetrahedronIntegral Submission.Lib.CubicalGraphStokes
open Submission.Lib.GraphCutoffFlux
open CylinderSector MeasureTheory Set Filter Function Topology
open scoped ContDiff

noncomputable section

def physicalWeight (m : ℕ) (x : Coord 19) : ℝ :=
  if ∀ k, 0 < cylinderScale k x then plainCutoff m x else 0

theorem weight_on_regular (m : ℕ) {x : Coord 19} (hx : x ∈ closedCylinder) :
    physicalWeight m =ᶠ[𝓝 x] plainCutoff m := by
  have hall := eventually_all.mpr (fun k : Fin 10 ↦ (continuous_cylinderScale k).continuousAt.eventually_const_lt (cylinderScale_pos hx k))
  exact hall.mono (fun y hy ↦ ite_eq_left hy)

theorem smoothAt_weight (m : ℕ) {x : Coord 19} (hx : x ∈ closedCylinder) : ContDiffAt ℝ ∞ (physicalWeight m) x :=
  (smoothAt_plainCutoff m hx).congr_of_eventuallyEq (weight_on_regular m hx)

theorem physicalWeight_spec : CylinderCutoffSpec physicalWeight where
  differentiable m x hx := (smoothAt_weight m (openCylinder_subset hx)).differentiableAt (by simp)
  value m x hx := (weight_on_regular m (openCylinder_subset hx)).self_of_nhds

theorem weight_zero_near_small (m : ℕ) {x : Coord 19} {j : Fin 10} (h : cylinderScale j x < Real.exp (-(m:ℝ))) :
    physicalWeight m =ᶠ[𝓝 x] 0 := by
  filter_upwards [(continuous_cylinderScale j).continuousAt.eventually_lt_const h] with y hy
  by_cases hp : ∀ k, 0 < cylinderScale k y
  · rw [physicalWeight,ite_eq_left hp]
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    apply Real.smoothTransition.zero_of_nonpos
    linarith [(Real.log_lt_iff_lt_exp (hp j)).mpr hy]
  · exact ite_eq_right hp

theorem weight_zero_near_collision (m : ℕ) {x : Coord 19} (h : ¬ Injective (vertex (cylinderSpace x))) :
    physicalWeight m =ᶠ[𝓝 x] 0 := by
  obtain ⟨i,j,hv,hij⟩ := not_injective_iff.mp h
  obtain ⟨e,he⟩ := connects hij
  apply weight_zero_near_small m (j := Fin.castAdd 4 e)
  rcases he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;>
    simpa only [cylinderScale,Fin.addCases_left,h₁,h₂,hv,sub_self,norm_zero] using Real.exp_pos (-(m:ℝ))

theorem physicalWeight_bounds (m : ℕ) (x : Coord 19) : physicalWeight m x ∈ Icc 0 1 := by
  unfold physicalWeight
  split
  · exact ⟨Finset.prod_nonneg (fun _ _ ↦ Real.smoothTransition.nonneg _),
      Finset.prod_le_one₀ (fun _ _ ↦ Real.smoothTransition.nonneg _) (fun _ _ ↦ Real.smoothTransition.le_one _)⟩
  · exact ⟨le_rfl,zero_le_one⟩

theorem weight_eventually_one {x : Coord 19} (hx : x ∈ closedCylinder) :
    ∀ᶠ m : ℕ in atTop, physicalWeight m x = 1 := by
  have each (k : Fin 10) : ∀ᶠ m : ℕ in atTop, 1 ≤ (m:ℝ) + Real.log (cylinderScale k x) := by
    obtain ⟨n,hn⟩ := exists_nat_ge (1 - Real.log (cylinderScale k x))
    filter_upwards [eventually_ge_atTop n] with m hm
    have hm' : (n:ℝ) ≤ m := by exact_mod_cast hm
    linarith
  filter_upwards [eventually_all.mpr each] with m hm
  rw [(weight_on_regular m hx).self_of_nhds]
  exact Finset.prod_eq_one (fun k _ ↦ Real.smoothTransition.one_of_one_le (hm k))

theorem pack_mem_closed {b : ℝ} (hb : b ∈ Icc 0 1) {z : Total} (hz : z ∈ configurations) :
    cylinderPack b z ∈ closedCylinder := ⟨hb,by simpa only [cylinderSpace_pack] using hz⟩

theorem tendsto_weighted_end {b : ℝ} (hb : b ∈ Icc 0 1) {f : Total → ℝ} (hf : IntegrableOn f configurations) :
    Tendsto (fun m ↦ ∫ z in configurations, physicalWeight m (cylinderPack b z) * f z) atTop (𝓝 (∫ z in configurations, f z)) := by
  apply tendsto_integral_of_dominated_convergence (fun z ↦ ‖f z‖)
  · intro m
    have hpack : Continuous (cylinderPack b) := smooth_cylinderPack.continuous.comp (continuous_const.prodMk continuous_id)
    have hweight : ContinuousOn (fun z ↦ physicalWeight m (cylinderPack b z)) configurations := fun z hz ↦
      ((smoothAt_weight m (pack_mem_closed hb hz)).continuousAt.comp hpack.continuousAt).continuousWithinAt
    exact (hweight.aestronglyMeasurable Submission.Lib.TetrahedronLocalization.measurableSet_configurations).mul hf.1
  · exact hf.norm
  · intro m
    apply Eventually.of_forall
    intro z
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (physicalWeight_bounds m _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (physicalWeight_bounds m _).2
  · filter_upwards [ae_restrict_mem (μ := volume) Submission.Lib.TetrahedronLocalization.measurableSet_configurations] with z hz
    apply tendsto_const_nhds.congr'
    filter_upwards [weight_eventually_one (pack_mem_closed hb hz)] with m hm using (by rw [hm,one_mul])

end

end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels
