import Submission.P2M.Context_9c578578db974884a3ba4518827a2c72
import Submission.Theorems.Thm_Geometry_Equichordal_fanWord_centered_append
import Submission.Theorems.Thm_Geometry_Equichordal_fanWordCharacteristic_product_bounds
import Mathlib.Tactic
                                                                
                                                                             
                     

open Geometry.Equichordal Set

theorem _root_.P2M_Sol_698e5b5ec2494249af6bfd0a613e2882.solution (b : ℝ) (hb : 0 < b) (hb' : b < 1 / 2) :
    1 ∈ fanCharacteristicSet b ∧
    (∀ ν ∈ fanCharacteristicSet b, 0 < ν ∧ ν ≤ 1) ∧
    (∀ ν ∈ fanCharacteristicSet b, ∀ η ∈ fanCharacteristicSet b,
      ν * η ∈ fanCharacteristicSet b) ∧
    fanWordCharacteristic b [true, true] ∈ fanCharacteristicSet b ∧
    0 < fanWordCharacteristic b [true, true] ∧
    fanWordCharacteristic b [true, true] < 1 := by
  obtain ⟨hq0, hq1, hword⟩ := fanWordCharacteristic_product_bounds b hb hb'
  have hbound : ∀ w : List Bool, fanWordCharacteristic b w ≤ 1 := by
    intro w
    exact (hword w).2.2.1.trans (pow_le_one₀ hq0.le hq1.le)
  refine ⟨?_, ?_, ?_, ?_, (hword [true, true]).2.1, ?_⟩
  · exact ⟨[], by simp [fanWordIndex], by simp [fanWordCharacteristic, fanWordTrace]⟩
  · rintro ν ⟨w, _, rfl⟩
    exact ⟨(hword w).2.1, hbound w⟩
  · rintro ν ⟨u, hu, rfl⟩ η ⟨v, hv, rfl⟩
    obtain ⟨hi, _, hc⟩ := fanWord_centered_append b u v hv
    exact ⟨u ++ v, hi.trans hu, hc⟩
  · exact ⟨[true, true], by norm_num [fanWordIndex, fanNextIndex], rfl⟩
  · apply lt_of_le_of_ne (hbound [true, true])
    intro heq
    have hnil := (hword [true, true]).2.2.2.mp heq
    norm_num [fanWordActiveTrace, fanWordTrace, fanWordIndex, fanNextIndex] at hnil

