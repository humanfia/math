/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/Filling/Broad/OriginalBaseCells.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1015, commit 2dc55c9aa24de2b53dd248fb781998584b975e84.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/Filling/Broad/OriginalBaseCells.lean.
   Concrete original-law construction; no completion end theorem is used. -/
-- Adapted from this LOT tree, o267, session x1028, commit 4316121bf6f0e665480e4dc793a0b157f9e74aeb,
-- file Submission/Obl/k4_original_potential_reference_completion/Broad/OriginalBaseCells.lean. Existing attributions are retained below.
/- Adapted from this LOT tree, obligation o204, session x0706, branch x0706, commit
   7d685445d6f7737c24b290b9e94f6556b575e750, file Submission/Obl/k4_uniform_sampled_isotropic_branches/OriginalBaseCells.lean
   (namespace renamed to Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Filling.Broad; Native.* read as x0945's adapted Narrowing.*).
   The attributions that file carries are kept below. -/
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Filling.Broad.ContinuousBreadth
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Filling.Broad.BaseFilling
import Submission.Lib.K4OriginalGeometricReference.JointSupport

/-!
The trajectory laws used in base filling are the marginals of actual
original cell restrictions. Their common domination follows from the
ordinary-time product ceiling, and their total mass is exactly preserved.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Filling.Broad

open MeasureTheory Set
open Submission.Lib.K4OriginalGeometricReference
open scoped ENNReal NNReal

noncomputable section

def originalCellTrajectoryLaw {X : Type*} [MeasurableSpace X]
    (inc : Measure (X × ℝ)) (S : Set (X × ℝ)) : Measure X :=
  (inc.restrict S).map Prod.fst

/-- Finite original cells preserve their OWN original trajectory marginal.
An ordinary-time ceiling and cell-duration bound give exactly the common
domination required by the continuous Kakeya estimate. -/
theorem original_cell_trajectory_laws
    {I X : Type*} [Fintype I] [MeasurableSpace X]
    (inc : Measure (X × ℝ)) [IsFiniteMeasure inc]
    (S : I → Set (X × ℝ)) (hS : ∀ i, MeasurableSet (S i))
    (hdisjoint : Pairwise (fun i j => Disjoint (S i) (S j)))
    (hcover : inc (⋃ i, S i)ᶜ = 0)
    (K b : ℝ≥0)
    (hceiling : inc ≤ K • (inc.map Prod.fst).prod volume)
    (hsections : ∀ i l, volume {t : ℝ | (l, t) ∈ S i} ≤ b) :
    (∀ i, IsFiniteMeasure (originalCellTrajectoryLaw inc (S i))) ∧
    (∀ i, originalCellTrajectoryLaw inc (S i) ≤ (K * b) • inc.map Prod.fst) ∧
    (∑ i, (originalCellTrajectoryLaw inc (S i)).real univ) =
      (inc.map Prod.fst).real univ := by
  refine ⟨fun i => by unfold originalCellTrajectoryLaw; infer_instance, ?_, ?_⟩
  · intro i
    have hh := Submission.Lib.K4ContinuousKakeya.map_fst_restrict_le
      (inc.map Prod.fst) inc K b hceiling (S i) (hS i) univ MeasurableSet.univ
      (fun _ _ => mem_univ _) (fun l _ => hsections i l)
    simpa only [Measure.restrict_univ, originalCellTrajectoryLaw] using hh
  · have hmass : inc (⋃ i, S i) = inc univ := by
      have hh := measure_add_measure_compl (μ := inc) (MeasurableSet.iUnion hS)
      simpa only [hcover, add_zero] using hh
    calc
      _ = ∑ i, inc.real (S i) := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [originalCellTrajectoryLaw, measureReal_def,
          Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ,
          Measure.restrict_apply_univ]
      _ = inc.real (⋃ i, S i) := (measureReal_iUnion_fintype hdisjoint hS).symm
      _ = inc.real univ := congrArg ENNReal.toReal hmass
      _ = _ := by
        simp only [measureReal_def, Measure.map_apply measurable_fst MeasurableSet.univ,
          preimage_univ]

/-- Pointwise geometric facts on the original cell restriction pass to
its actual trajectory marginal. -/
theorem original_cell_trajectory_law_ae
    {X : Type*} [MeasurableSpace X]
    (inc : Measure (X × ℝ)) (S : Set (X × ℝ)) (hS : MeasurableSet S)
    (P : X → Prop) (hP : MeasurableSet {l | P l})
    (hpoint : ∀ p ∈ S, P p.1) :
    ∀ᵐ l ∂originalCellTrajectoryLaw inc S, P l := by
  rw [originalCellTrajectoryLaw, ae_map_iff measurable_fst.aemeasurable hP]
  filter_upwards [ae_restrict_mem hS] with p hp
  exact hpoint p hp

/-- The time coordinate of an actual joint base cell confines every
trajectory section to an interval of length `baseMesh`. No spatial
velocity bound or selected mass enters this estimate. -/
theorem joint_base_cell_time_section_bound
    {X : Type*} (Z : X × ℝ → Fin 3 → ℝ) (signal : X × ℝ → ℝ)
    (htime : ∀ p, Z p 0 = p.2)
    {baseMesh signalMesh : ℝ} (hbase : 0 < baseMesh)
    (S : Set (X × ℝ)) (b : Fin 4 → ℤ)
    (hcode : ∀ p ∈ S, PhysicalGraphCells.jointCode baseMesh signalMesh
      (Z p) (signal p) = b) (l : X) :
    volume {t : ℝ | (l, t) ∈ S} ≤ ENNReal.ofReal baseMesh := by
  have hsub : {t : ℝ | (l, t) ∈ S} ⊆
      Ico ((b 0 : ℝ) * baseMesh) (((b 0 : ℝ) + 1) * baseMesh) := by
    intro t ht
    have hfloor : ⌊t / baseMesh⌋ = b 0 := by
      have hh := congrFun (hcode (l, t) ht) 0
      simpa only [PhysicalGraphCells.jointCode, PhysicalGraphCells.baseCode,
        Fin.snoc_apply_zero, htime] using hh
    have hlo := Int.floor_le (t / baseMesh)
    have hhi := Int.lt_floor_add_one (t / baseMesh)
    rw [hfloor] at hlo hhi
    exact ⟨(le_div_iff₀ hbase).mp hlo, (div_lt_iff₀ hbase).mp hhi⟩
  refine (measure_mono hsub).trans_eq ?_
  rw [Real.volume_Ico]
  congr 1
  ring


/-- The MK3 filling estimate specialized to ACTUAL original incidence
cell restrictions. All cell trajectory laws, their finiteness, their
common domination and their total mass are derived here. -/
theorem original_incidence_base_filling
    {X : Type*} [MeasurableSpace X] {m : ℕ}
    (inc : Measure (X × ℝ)) [IsFiniteMeasure inc]
    (S : Fin m → Set (X × ℝ)) (hS : ∀ i, MeasurableSet (S i))
    (hdisjointS : Pairwise (fun i j => Disjoint (S i) (S j)))
    (hcover : inc (⋃ i, S i)ᶜ = 0)
    (K b : ℝ≥0) (hK : 0 < K) (hb : 0 < b)
    (hceiling : inc ≤ K • (inc.map Prod.fst).prod volume)
    (hsections : ∀ i l, volume {t : ℝ | (l, t) ∈ S i} ≤ b)
    (a e : X → EuclideanSpace ℝ (Fin 3)) (ha : Measurable a) (he : Measurable e)
    (heunit : ∀ l, ‖e l‖ = 1) {B : ℝ} (hB : ∀ l, ‖a l‖ ≤ B)
    {C r R η : ℝ} (hC : 0 ≤ C)
    (hMK : Submission.Lib.K4ContinuousKakeya.FiniteMK 3 C)
    (hr : 0 < r) (hη : 0 ≤ η)
    (cell : Fin m → Set (EuclideanSpace ℝ (Fin 3)))
    (hcell : ∀ i, MeasurableSet (cell i))
    (hdisjoint : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint cell)
    (hball : ∀ i, cell i ⊆ Metric.closedBall 0 R)
    (hvolume : ∀ i, volume (cell i) = 1)
    (hgeometry : ∀ i x, x ∈ cell i → ∀ p ∈ S i,
      x ∈ Submission.Lib.K4ContinuousKakeya.tube r (a p.1) (e p.1))
    (hpositive : 0 < inc.real univ)
    (hbroad : ∀ i, ENNReal.ofReal η * (originalCellTrajectoryLaw inc (S i) univ) ^ 3 ≤
      ∫⁻ l : Fin 3 → X, ENNReal.ofReal
        |Matrix.det (Matrix.of fun j k : Fin 3 => e (l j) k)|
        ∂Measure.pi (fun _ : Fin 3 => originalCellTrajectoryLaw inc (S i))) :
    η ≤ (m : ℝ) * (8 * C * r ^ 3) ^ 2 * ((K : ℝ) * (b : ℝ)) ^ 3 := by
  obtain ⟨hfinite, hdom, htotal⟩ := original_cell_trajectory_laws
    inc S hS hdisjointS hcover K b hceiling hsections
  have hpositive' : 0 < (inc.map Prod.fst).real univ := by
    simpa only [measureReal_def, Measure.map_apply measurable_fst MeasurableSet.univ,
      preimage_univ] using hpositive
  have htube : ∀ i, ∀ x ∈ cell i, ∀ᵐ l ∂originalCellTrajectoryLaw inc (S i),
      x ∈ Submission.Lib.K4ContinuousKakeya.tube r (a l) (e l) := by
    intro i x hx
    exact original_cell_trajectory_law_ae inc (S i) (hS i) _
      (Submission.Lib.K4ContinuousKakeya.measurableSet_mem_tube r a e ha he heunit x)
      (hgeometry i x hx)
  simpa only [NNReal.coe_mul] using original_three_dimensional_base_filling
    (inc.map Prod.fst) (fun i => originalCellTrajectoryLaw inc (S i)) hfinite
    a e ha he heunit hB hC hMK hr hη cell hcell hdisjoint hball hvolume
    (K * b) (mul_pos hK hb) hdom htube hpositive' htotal hbroad


/-- Original incidence-cell breadth supplies the continuous determinant
moment of its ACTUAL trajectory occupation law. The mass in the breadth
test is this same unnormalized original cell mass. -/
theorem original_cell_determinant_moment_of_breadth
    {X : Type*} [MeasurableSpace X]
    (inc : Measure (X × ℝ)) [IsFiniteMeasure inc] (S : Set (X × ℝ))
    (e : X → EuclideanSpace ℝ (Fin 3)) (he : Measurable e)
    (hunit : ∀ l, ‖e l‖ = 1) {ρ c : ℝ} (hρ : 0 < ρ) (hc : 0 < c)
    (hbroad : ∀ V : Submodule ℝ (EuclideanSpace ℝ (Fin 3)), Module.finrank ℝ V < 3 →
      c * (inc.restrict S).real univ ≤
        (inc.restrict S).real {p | ρ ≤ Metric.infDist (e p.1) (V : Set _)}) :
    ENNReal.ofReal ((c * ρ / 2) ^ 3 / 2) * (originalCellTrajectoryLaw inc S univ) ^ 3 ≤
      ∫⁻ l : Fin 3 → X, ENNReal.ofReal
        |Matrix.det (Matrix.of fun i j : Fin 3 => e (l i) j)|
        ∂Measure.pi (fun _ : Fin 3 => originalCellTrajectoryLaw inc S) := by
  let : IsFiniteMeasure (originalCellTrajectoryLaw inc S) := by
    unfold originalCellTrajectoryLaw
    infer_instance
  apply unit_three_determinant_moment_of_breadth (originalCellTrajectoryLaw inc S)
    e he hunit hρ hc
  intro V hV
  have hset : MeasurableSet {l | ρ ≤ Metric.infDist (e l) (V : Set _)} :=
    measurableSet_le measurable_const ((Metric.continuous_infDist_pt _).measurable.comp he)
  change c * ((inc.restrict S).map Prod.fst).real univ ≤
    ((inc.restrict S).map Prod.fst).real {l | ρ ≤ Metric.infDist (e l) (V : Set _)}
  rw [map_measureReal_apply measurable_fst MeasurableSet.univ,
    map_measureReal_apply measurable_fst hset]
  simpa [Set.preimage] using hbroad V hV

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Filling.Broad
