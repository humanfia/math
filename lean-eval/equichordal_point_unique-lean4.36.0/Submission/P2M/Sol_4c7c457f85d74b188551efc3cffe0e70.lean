import Submission.P2M.Context_4822940816f74fb68364a3ee4adbbad9
import Submission.Definitions.Def_Topology_JordanBrouwer_CubeFixedPointData
                                                                

open Set

namespace Topology.JordanBrouwer

@[simp]
private theorem GridVertex.point_apply {d N : ℕ} (hN : 0 < N) (v : GridVertex d N) (i : Fin d) :
    v.point hN i = (v.coord i : ℝ) / N :=
  rfl

private theorem GridVertex.point_mem_unitCube {d N : ℕ} (hN : 0 < N) (v : GridVertex d N) :
    v.point hN ∈ unitCube d := by
  intro i
  constructor
  · simp only [GridVertex.point_apply]
    positivity
  · simp only [GridVertex.point_apply]
    rw [div_le_one (by positivity : (0 : ℝ) < N)]
    exact_mod_cast Nat.le_of_lt_succ (v.coord i).isLt

private theorem fixedPointLabel_admissible {d N : ℕ} (hN : 0 < N)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    SpernerAdmissible (fixedPointLabel hN g) := by
  constructor
  · intro v hv i
    have hupper : ¬∃ j, (v.coord j).val = N := by
      intro h
      rw [fixedPointLabel, dif_pos h] at hv
      simp at hv
    have hle : (v.coord i).val ≤ N := Nat.le_of_lt_succ (v.coord i).isLt
    exact lt_of_le_of_ne hle fun hi => hupper ⟨i, hi⟩
  · intro v i hv
    by_cases hupper : ∃ j, (v.coord j).val = N
    · have hi : Classical.choose hupper = i := by
        rw [fixedPointLabel, dif_pos hupper] at hv
        exact Option.some.inj hv
      rw [← hi]
      rw [(Classical.choose_spec hupper)]
      exact hN
    · by_cases hsign : ∃ j, 0 < (v.coord j).val ∧
          0 ≤ v.point hN j - g (v.point hN) j
      · have hi : Classical.choose hsign = i := by
          rw [fixedPointLabel, dif_neg hupper, dif_pos hsign] at hv
          exact Option.some.inj hv
        rw [← hi]
        exact (Classical.choose_spec hsign).1
      · rw [fixedPointLabel, dif_neg hupper, dif_neg hsign] at hv
        simp at hv

private theorem fixedPointLabel_none_displacement_nonpos {d N : ℕ} (hN : 0 < N)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hg_maps : MapsTo g (unitCube d) (unitCube d)) (v : GridVertex d N)
    (hv : fixedPointLabel hN g v = none) (i : Fin d) :
    v.point hN i - g (v.point hN) i ≤ 0 := by
  have hupper : ¬∃ j, (v.coord j).val = N := by
    intro h
    rw [fixedPointLabel, dif_pos h] at hv
    simp at hv
  have hsign : ¬∃ j, 0 < (v.coord j).val ∧
      0 ≤ v.point hN j - g (v.point hN) j := by
    intro h
    rw [fixedPointLabel, dif_neg hupper, dif_pos h] at hv
    simp at hv
  by_cases hi : (v.coord i).val = 0
  · have hg_nonneg := (hg_maps (v.point_mem_unitCube hN) i).1
    simp [GridVertex.point_apply, hi] at hg_nonneg ⊢
    exact hg_nonneg
  · have hcoord : 0 < (v.coord i).val := Nat.pos_of_ne_zero hi
    exact le_of_not_ge fun hnonneg => hsign ⟨i, hcoord, hnonneg⟩

private theorem fixedPointLabel_some_displacement_nonneg {d N : ℕ} (hN : 0 < N)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hg_maps : MapsTo g (unitCube d) (unitCube d)) (v : GridVertex d N) (i : Fin d)
    (hv : fixedPointLabel hN g v = some i) :
    0 ≤ v.point hN i - g (v.point hN) i := by
  by_cases hupper : ∃ j, (v.coord j).val = N
  · have hi : Classical.choose hupper = i := by
      rw [fixedPointLabel, dif_pos hupper] at hv
      exact Option.some.inj hv
    have hcoord : (v.coord i).val = N := by
      rw [← hi]
      exact Classical.choose_spec hupper
    have hg_le_one := (hg_maps (v.point_mem_unitCube hN) i).2
    have hpoint : v.point hN i = 1 := by
      rw [GridVertex.point_apply, hcoord]
      exact div_self (Nat.cast_ne_zero.mpr hN.ne')
    rw [hpoint]
    linarith
  · by_cases hsign : ∃ j, 0 < (v.coord j).val ∧
        0 ≤ v.point hN j - g (v.point hN) j
    · have hi : Classical.choose hsign = i := by
        rw [fixedPointLabel, dif_neg hupper, dif_pos hsign] at hv
        exact Option.some.inj hv
      rw [← hi]
      exact (Classical.choose_spec hsign).2
    · rw [fixedPointLabel, dif_neg hupper, dif_neg hsign] at hv
      simp at hv

end Topology.JordanBrouwer

open Topology.JordanBrouwer

theorem _root_.P2M_Sol_4c7c457f85d74b188551efc3cffe0e70.solution {d N : ℕ} (hN : 0 < N)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hg_maps : MapsTo g (unitCube d) (unitCube d)) :
    SpernerAdmissible (fixedPointLabel hN g) ∧
      (∀ v : GridVertex d N, fixedPointLabel hN g v = none →
        ∀ i : Fin d, v.point hN i - g (v.point hN) i ≤ 0) ∧
      (∀ (v : GridVertex d N) (i : Fin d), fixedPointLabel hN g v = some i →
        0 ≤ v.point hN i - g (v.point hN) i) := by
  refine ⟨fixedPointLabel_admissible hN g, ?_, ?_⟩
  · intro v hv i
    exact fixedPointLabel_none_displacement_nonpos hN g hg_maps v hv i
  · intro v i hv
    exact fixedPointLabel_some_displacement_nonneg hN g hg_maps v i hv

