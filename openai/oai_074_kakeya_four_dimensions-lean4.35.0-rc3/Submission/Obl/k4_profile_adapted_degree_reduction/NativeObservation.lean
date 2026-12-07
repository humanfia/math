import Submission.Obl.k4_profile_adapted_degree_reduction.NativeBaseLines
import Submission.Obl.k4_profile_adapted_degree_reduction.CompactGridCensus
import Submission.Lib.K4NativeNormalProjection

namespace Submission.Obl.k4_profile_adapted_degree_reduction.NativeObservation

open Set MeasureTheory
open Submission.Lib.K4ChartLifting

noncomputable section

/-- The original hidden bin is unchanged. Only the continuous base is
sent to the actual current atlas frame. -/
def transform (Fr : Frame) (o : P3 × ℤ) : CompactGridCensus.Observation :=
  (WithLp.ofLp (Fr.obsBase o.1),o.2)

theorem continuous_transform (Fr : Frame) : Continuous (transform Fr) := by
  have hbase : Continuous (fun u : P3 => WithLp.ofLp (Fr.obsBase u)) := by
    have heq : (fun u : P3 => WithLp.ofLp (Fr.obsBase u)) =
        fun u => Fr.obsMatrix.mulVec (WithLp.ofLp u)+WithLp.ofLp (Fr.obsBase 0) := by
      funext u
      rw [Fr.obsBase_eq]
    rw [heq]
    exact ((LinearMap.continuous_on_pi (Matrix.toLin' Fr.obsMatrix)).comp
      (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ))).add continuous_const
  exact (hbase.comp continuous_fst).prodMk continuous_snd

theorem injective_transform (Fr : Frame) (hq : Fr.q ≠ 0) (hD : IsUnit Fr.D.det) :
    Function.Injective (transform Fr) := by
  intro x y hxy
  have hb := congrArg Prod.fst hxy
  have heq u : WithLp.ofLp (Fr.obsBase u) =
      Fr.obsMatrix.mulVec (WithLp.ofLp u)+WithLp.ofLp (Fr.obsBase 0) := by
    rw [Fr.obsBase_eq]
  change WithLp.ofLp (Fr.obsBase x.1) = WithLp.ofLp (Fr.obsBase y.1) at hb
  rw [heq x.1,heq y.1] at hb
  have hb' := add_right_cancel hb
  have hu := Matrix.mulVec_injective_of_det_ne_zero (Fr.det_obsMatrix_ne_zero hq hD) hb'
  exact Prod.ext ((WithLp.ofLp_injective 2) hu) (congrArg (fun o : CompactGridCensus.Observation => o.2) hxy)

/-- Exact original duration-times-area Jacobian for the full original
observation, including its unchanged discrete hidden bin. -/
theorem map_transform_reference (Fr : Frame) (hq : Fr.q ≠ 0) (hD : IsUnit Fr.D.det) :
    (volume.prod Measure.count).map (transform Fr) =
      ENNReal.ofReal (|Fr.q| * |Fr.D.det|) •
        ((volume : Measure (Fin 3 → ℝ)).prod Measure.count) := by
  have hbase : (volume : Measure P3).map (WithLp.ofLp ∘ Fr.obsBase) =
      ENNReal.ofReal (|Fr.q| * |Fr.D.det|) • (volume : Measure (Fin 3 → ℝ)) := by
    rw [← Measure.map_map (PiLp.volume_preserving_ofLp (Fin 3)).measurable Fr.measurable_obsBase,
      Fr.map_obsBase_volume hq hD,Measure.map_smul,(PiLp.volume_preserving_ofLp (Fin 3)).map_eq,
      Submission.Lib.K4NativeNormalProjection.frame_jacobian]
    exact (PiLp.volume_preserving_ofLp (Fin 3)).measurable.aemeasurable
  have hh := Measure.map_prod_map (volume : Measure P3) (Measure.count : Measure ℤ)
    ((PiLp.volume_preserving_ofLp (Fin 3)).measurable.comp Fr.measurable_obsBase) measurable_id
  rw [hbase,Measure.map_id,Measure.prod_smul_left] at hh
  have heq : transform Fr = Prod.map (WithLp.ofLp ∘ Fr.obsBase) id := by
    funext o
    rfl
  rw [heq]
  exact hh.symm

/-- A real coarse-query lower density transforms with this exact
Jacobian, for the same observed set and the same selected-source law. -/
theorem lower_on_image (Fr : Frame) (hq : Fr.q ≠ 0) (hD : IsUnit Fr.D.det)
    (ρ : Measure (P3 × ℤ)) (C : Set (P3 × ℤ)) (hC : MeasurableSet C) (density : ENNReal)
    (hlo : density • (volume.prod Measure.count).restrict C ≤ ρ) :
    (density*ENNReal.ofReal (|Fr.q| * |Fr.D.det|)) •
      ((volume : Measure (Fin 3 → ℝ)).prod Measure.count).restrict (transform Fr '' C) ≤
        ρ.map (transform Fr) := by
  have he := (continuous_transform Fr).measurableEmbedding (injective_transform Fr hq hD)
  have hh := Measure.map_mono hlo he.measurable
  rw [Measure.map_smul] at hh
  have hrestrict : ((volume.prod Measure.count).restrict C).map (transform Fr) =
      ((volume.prod Measure.count).map (transform Fr)).restrict (transform Fr '' C) := by
    rw [he.restrict_map,preimage_image_eq _ he.injective]
  rw [hrestrict,map_transform_reference Fr hq hD,Measure.restrict_smul,smul_smul] at hh
  exact hh
  exact he.measurable.aemeasurable

/-- These are the SAME actual original native base cells, with the
coarse original hidden bin appended. No new base state is introduced. -/
theorem query_code_eq (Fr : Frame) (Bv width mesh : ℝ) (p : Ev) :
    CompactGridCensus.code mesh (transform Fr (obs Bv width p)) =
      ((fun i => ⌊NativeBaseLines.base Fr p i/mesh⌋),⌊Bv*graphPoint p.1 p.2 3/width⌋) := by
  apply Prod.ext
  · exact Submission.Lib.K4PotentialStripAtlas.NativeBaseCells.obsCode_eq_actual Fr mesh Bv width p
  · rfl

end
end Submission.Obl.k4_profile_adapted_degree_reduction.NativeObservation
