-- Adapted from o008/x0024, 68e2e29, Submission/Lib/FramedSpectralEstimates/BoxGrid.lean.
import Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.Background
import Mathlib.Analysis.BoxIntegral.UnitPartition

namespace Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.BoxGrid

open Submission.Lib.MonopoleVortices
open MeasureTheory MeasureTheory.Measure Set Metric Filter
open scoped Topology

noncomputable section

local instance : (volume : Measure BoxSpace).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _

/-- Real coordinates for the product of the time axis and complex disk. -/
def coords : BoxSpace ≃L[ℝ] (Fin 3 → ℝ) := LinearEquiv.toContinuousLinearEquiv
  { toFun := fun p => ![p.1,p.2.re,p.2.im]
    invFun := fun z => (z 0,⟨z 1,z 2⟩)
    left_inv := fun _ => rfl
    right_inv := fun _ => funext fun i => by fin_cases i <;> rfl
    map_add' := fun _ _ => funext fun i => by fin_cases i <;> rfl
    map_smul' := fun _ _ => funext fun i => by fin_cases i <;> simp }

abbrev Index (n : ℕ) := Fin 3 → Fin (2*n)

def shift {n : ℕ} (j : Index n) (i : Fin 3) : ℤ := (j i : ℤ)-n

private theorem shift_injective (n : ℕ) : Function.Injective (@shift n) := by
  intro j k hj
  funext i
  apply Fin.ext
  have h := congrFun hj i
  simpa only [shift,sub_left_inj, Nat.cast_inj] using h

private def cube (n : ℕ) [NeZero n] (j : Index n) := BoxIntegral.unitPartition.box n (shift j)

/-- Compact convex cells fill the closed unitBall, up to Lebesgue-null faces. -/
def cell (n : ℕ) [NeZero n] (j : Index n) : Set BoxSpace :=
  closedBall 0 1 ∩ coords ⁻¹' BoxIntegral.Box.Icc (cube n j)

private def halfCell (n : ℕ) [NeZero n] (j : Index n) : Set BoxSpace :=
  unitBall ∩ coords ⁻¹' ((cube n j) : Set (Fin 3 → ℝ))

theorem cell_compact (n : ℕ) [NeZero n] (j : Index n) : IsCompact (cell n j) :=
  (isCompact_closedBall _ _).inter_right ((cube n j).isCompact_Icc.isClosed.preimage coords.continuous)

theorem cell_convex (n : ℕ) [NeZero n] (j : Index n) : Convex ℝ (cell n j) :=
  (convex_closedBall _ _).inter ((convex_Icc _ _).linear_preimage coords.toLinearMap)

theorem cell_subset (n : ℕ) [NeZero n] (j : Index n) : cell n j ⊆ closedBall 0 1 := inter_subset_left

def scale : ℝ := ‖coords.symm.toContinuousLinearMap‖

theorem scale_nonneg : 0 ≤ scale := norm_nonneg _

theorem cell_diameter (n : ℕ) [NeZero n] (j : Index n) {x y : BoxSpace}
    (hx : x ∈ cell n j) (hy : y ∈ cell n j) : ‖y-x‖ ≤ scale/n := by
  have hd := (Metric.dist_le_diam_of_mem (cube n j).isBounded_Icc hy.2 hx.2).trans
    (BoxIntegral.unitPartition.diam_boxIcc n (shift j))
  rw [dist_eq_norm] at hd
  calc
    _ = ‖coords.symm.toContinuousLinearMap (coords y-coords x)‖ := by simp
    _ ≤ scale*‖coords y-coords x‖ := coords.symm.toContinuousLinearMap.le_opNorm _
    _ ≤ scale*(1/n) := mul_le_mul_of_nonneg_left hd scale_nonneg
    _ = _ := by ring

private theorem box_ae_eq_closed : unitBall =ᵐ[volume] closedBall 0 1 := by
  rw [ae_eq_set,sdiff_eq_empty.mpr ball_subset_closedBall,measure_empty,closedBall_sdiff_ball]
  exact ⟨rfl,addHaar_sphere volume _ _⟩

private theorem halfCell_ae_eq_cell (n : ℕ) [NeZero n] (j : Index n) :
    halfCell n j =ᵐ[volume] cell n j := by
  apply box_ae_eq_closed.inter
  have h := (absolutelyContinuous_isAddHaarMeasure (volume.map coords) volume).ae_le ((cube n j).coe_ae_eq_Icc)
  exact (tendsto_ae_map coords.continuous.aemeasurable).eventually h

private theorem coords_bound {x : BoxSpace} (hx : x ∈ unitBall) (i : Fin 3) : |coords x i| < 1 := by
  have hnorm := mem_ball_zero_iff.mp hx
  rw [Prod.norm_def,max_lt_iff] at hnorm
  have ht := hnorm.1
  have hz := hnorm.2
  fin_cases i
  · exact ht
  · exact (Complex.abs_re_le_norm _).trans_lt hz
  · exact (Complex.abs_im_le_norm _).trans_lt hz

private theorem iUnion_halfCell (n : ℕ) [NeZero n] : ⋃ j : Index n, halfCell n j = unitBall := by
  apply Subset.antisymm (iUnion_subset fun _ => inter_subset_left)
  intro x hx
  let z := coords x
  let m := BoxIntegral.unitPartition.index n z
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr n.pos_of_neZero
  have hbound (i : Fin 3) : -(n:ℤ) ≤ m i ∧ m i < n := by
    obtain ⟨hl,hu⟩ := abs_lt.mp (coords_bound hx i)
    have h₁ : -(n:ℤ) < ⌈(n:ℝ)*z i⌉ := Int.lt_ceil.mpr (by
      push_cast; simpa [z] using mul_lt_mul_of_pos_left hl hn)
    have h₂ : ⌈(n:ℝ)*z i⌉ ≤ (n:ℤ) := Int.ceil_le.mpr (by
      push_cast; simpa [z] using mul_le_mul_of_nonneg_left hu.le hn.le)
    change -(n:ℤ) ≤ ⌈(n:ℝ)*z i⌉ - 1 ∧ ⌈(n:ℝ)*z i⌉ - 1 < n
    omega
  let j : Index n := fun i => ⟨(m i+n).toNat,by have := hbound i; omega⟩
  refine mem_iUnion.mpr ⟨j,hx,BoxIntegral.unitPartition.mem_box_iff_index.mpr ?_⟩
  funext i
  change m i = ((m i+n).toNat:ℤ)-n
  have := hbound i
  omega

private theorem halfCell_disjoint (n : ℕ) [NeZero n] : Pairwise (Function.onFun Disjoint (halfCell n)) := by
  intro j k hjk
  have hd := (BoxIntegral.unitPartition.disjoint (n := n)).mp ((shift_injective n).ne hjk)
  simpa only [Function.onFun,halfCell,cube,inter_comm unitBall] using ((hd.preimage coords).inter_left unitBall).inter_right unitBall

theorem integral_cells (n : ℕ) [NeZero n] {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : BoxSpace → Y} (hf : IntegrableOn f unitBall) :
    (∫ p in unitBall, f p) = ∑ j : Index n, ∫ p in cell n j, f p := by
  rw [← iUnion_halfCell n,integral_iUnion_fintype (s := halfCell n)
    (fun j => isOpen_ball.measurableSet.inter ((cube n j).measurableSet_coe.preimage coords.continuous.measurable))
    (halfCell_disjoint n) (fun _ => hf.mono_set inter_subset_left)]
  exact Finset.sum_congr rfl (fun j _ => setIntegral_congr_set (halfCell_ae_eq_cell n j))

theorem card_index (n : ℕ) : Fintype.card (Index n) = (2*n)^3 := by simp [Index]

end
end Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.BoxGrid
