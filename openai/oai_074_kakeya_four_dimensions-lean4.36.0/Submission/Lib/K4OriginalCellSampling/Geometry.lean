/- Adapted from: here:o204
   Session x0749, branch x0749, checked original-law sampling and geometry.
   Original source file and earlier provenance are retained below. -/
-- Generic coordinate cap from o204/x0747@6bac7a73, NativeCubeCap.lean.
-- Coefficient-bin distance from o143/x0487@36234c36 (x0491 contributions),
-- preserved through o204/Analytic/QuantitativeLocalization.lean.
-- Common mesh set from o204/x0749, OriginalCommonMeshSet.lean.
import Mathlib
import Submission.Lib.K4CommonLocalChoice
import Submission.Lib.K4AffineMeshCaps.Saturation

namespace Submission.Lib.K4OriginalCellSampling

open MeasureTheory Set Metric
open Submission.Lib.K4AffineMeshCaps
open scoped ENNReal

noncomputable section

abbrev Base := EuclideanSpace ℝ (Fin 3)

theorem original_base_cap_coordinate_preimages {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Z : Ω → EuclideanSpace ℝ (Fin 3)) (hZ : Measurable Z)
    (C : ENNReal) (hcap : μ.map Z ≤ C • volume)
    (U : Set (Fin 3 → ℝ)) (hU : MeasurableSet U) :
    μ ((fun x => WithLp.ofLp (Z x)) ⁻¹' U) ≤ C * volume U := by
  have hpre : MeasurableSet (WithLp.ofLp ⁻¹' U : Set (EuclideanSpace ℝ (Fin 3))) :=
    (PiLp.volume_preserving_ofLp (Fin 3)).measurable hU
  have hh := hcap (WithLp.ofLp ⁻¹' U)
  rw [Measure.map_apply hZ hpre, Measure.smul_apply,
    (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage hU.nullMeasurableSet] at hh
  exact hh

theorem coefficient_bin_dist_le {p : ℝ} (hp : 0 < p)
    {x y : EuclideanSpace ℝ (Fin 3)}
    (hbin : ∀ i, ⌊x i / p⌋ = ⌊y i / p⌋) : dist x y ≤ 2 * p := by
  have hcell : Submission.Lib.K4CommonLocalChoice.cell p (fun i => x i) =
      Submission.Lib.K4CommonLocalChoice.cell p (fun i => y i) := by
    funext i
    exact hbin i
  have hsup := Submission.Lib.K4CommonLocalChoice.norm_sub_lt_of_cell_eq hp hcell
  have hcoord (i : Fin 3) : |x i - y i| ≤ p := by
    have hh := (norm_le_pi_norm ((fun j => x j) - (fun j => y j)) i).trans hsup.le
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using hh
  have hsq : ‖x - y‖ ^ 2 ≤ 3 * p ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _i : Fin 3, p ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        have hh := (sq_le_sq₀ (abs_nonneg (x i - y i)) hp.le).mpr (hcoord i)
        simpa only [sq_abs, PiLp.sub_apply] using hh
      _ = 3 * p ^ 2 := by simp
  rw [dist_eq_norm]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 2 * p)).mp
  nlinarith [sq_nonneg p]


theorem exists_original_common_mesh_set {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Z : Ω → Base) (hZ : Measurable Z) (G : Set Ω)
    {delta beta A : ℝ} (hdelta : 0 < delta) (hdelta8 : delta ≤ 1 / 8)
    (hbeta : 0 < beta)
    (hcap : μ.map Z ≤ ENNReal.ofReal beta • volume)
    (hmass : ENNReal.ofReal (beta / A) ≤ μ G)
    (hcore : ∀ q ∈ G, Z q ∈ closedBall (0 : Base) (1 / 4))
    (W : Fin 7 → Ω → Prop)
    (hwitness : ∀ q ∈ G, ∀ i : Fin 7, ∃ q' ∈ G,
      baseMesh delta (WithLp.ofLp (Z q')) = baseMesh delta (WithLp.ofLp (Z q)) ∧ W i q') :
    ∃ E : Set Base, MeasurableSet E ∧ E ⊆ closedBall (0 : Base) (1 / 2) ∧
      ENNReal.ofReal A⁻¹ ≤ volume E ∧
      (∀ x ∈ E, ∀ i : Fin 7, ∃ q ∈ G, ‖x - Z q‖ ≤ 2 * delta ∧ W i q) ∧
      (∀ q ∈ G, Z q ∈ E) := by
  classical
  let S := (fun q => WithLp.ofLp (Z q)) '' G
  let E : Set Base := WithLp.ofLp ⁻¹' meshSaturation delta S
  have hEm : MeasurableSet E :=
    (PiLp.volume_preserving_ofLp (Fin 3)).measurable (measurableSet_meshSaturation delta S)
  have hsource : {q | WithLp.ofLp (Z q) ∈ S ∧ q ∈ G} = G := by
    ext q
    exact ⟨And.right, fun hq => ⟨⟨q, hq, rfl⟩, hq⟩⟩
  have hmeshcap (c : Fin 3 → ℤ) :
      μ {q | baseMesh delta (WithLp.ofLp (Z q)) = c ∧ q ∈ G} ≤
        ENNReal.ofReal (beta * delta ^ 3) := by
    have hc := original_base_cap_coordinate_preimages μ Z hZ _ hcap
      (meshBox delta c) (measurableSet_meshBox delta c)
    rw [volume_meshBox hdelta, ← ENNReal.ofReal_mul hbeta.le] at hc
    exact (measure_mono (μ := μ)
      (s := {q | baseMesh delta (WithLp.ofLp (Z q)) = c ∧ q ∈ G})
      (t := (fun q => WithLp.ofLp (Z q)) ⁻¹' meshBox delta c) (fun q hq => hq.1)).trans hc
  have hmass' : ENNReal.ofReal (beta * A⁻¹) ≤
      μ {q | WithLp.ofLp (Z q) ∈ S ∧ q ∈ G} := by
    rw [hsource, ← div_eq_mul_inv]
    exact hmass
  have hvolume := ofReal_le_meshSaturation_volume μ (fun q => WithLp.ofLp (Z q))
    (fun q => q ∈ G) hdelta hbeta hmeshcap S hmass'
  have hEvolume : ENNReal.ofReal A⁻¹ ≤ volume E := by
    rw [(PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
      (measurableSet_meshSaturation delta S).nullMeasurableSet]
    exact hvolume
  have hoccupied (x : Base) (hx : x ∈ E) :
      ∃ q ∈ G, baseMesh delta (WithLp.ofLp (Z q)) = baseMesh delta (WithLp.ofLp x) := by
    obtain ⟨c, hc⟩ := mem_iUnion.mp hx
    unfold selectedMeshCell at hc
    split_ifs at hc with hocc
    · obtain ⟨z, ⟨q, hq, rfl⟩, hcode⟩ := hocc
      exact ⟨q, hq, hcode.trans hc.symm⟩
    · exact hc.elim
  have hclose (x : Base) (q : Ω)
      (hc : baseMesh delta (WithLp.ofLp (Z q)) = baseMesh delta (WithLp.ofLp x)) :
      ‖x - Z q‖ ≤ 2 * delta := by
    have hdist := coefficient_bin_dist_le hdelta
      (x := x) (y := Z q) (fun i => (congrFun hc i).symm)
    exact hdist
  refine ⟨E, hEm, ?_, hEvolume, ?_, ?_⟩
  · intro x hx
    obtain ⟨q, hq, hc⟩ := hoccupied x hx
    have hqcore : ‖Z q‖ ≤ (1 : ℝ) / 4 := by
      simpa only [mem_closedBall, dist_zero_right] using hcore q hq
    have hnorm : ‖x‖ ≤ ‖x - Z q‖ + ‖Z q‖ := by
      have heq : x - Z q + Z q = x := by abel
      simpa only [heq] using norm_add_le (x - Z q) (Z q)
    rw [mem_closedBall, dist_zero_right]
    linarith [hclose x q hc]
  · intro x hx i
    obtain ⟨q, hq, hc⟩ := hoccupied x hx
    obtain ⟨q', hq', hcode, hW⟩ := hwitness q hq i
    exact ⟨q', hq', hclose x q' (hcode.trans hc), hW⟩
  · intro q hq
    exact subset_meshSaturation delta S ⟨q, hq, rfl⟩


end

end Submission.Lib.K4OriginalCellSampling
