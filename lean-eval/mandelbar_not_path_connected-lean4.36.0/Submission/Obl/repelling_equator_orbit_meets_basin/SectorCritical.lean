import Submission.Port.RealIrreducible
import Submission.Obl.repelling_equator_orbit_meets_basin.SectorAlgebra

/-! The critical point lies only in a long sector between two landing rays. -/

open Complex Set Filter Topology
open LeanEval.ComplexAnalysis

namespace Submission.Obl.repelling_equator_orbit_meets_basin

open root_essential_loop_component_classification
open root_essential_loop_component_classification.SectorsAux

lemma secInd_zero_short {c p : ℂ} {b : OpenPartialHomeomorph ℂ ℂ} {α β : ℝ}
    (hB : BoettcherHyp c b) (hα : RayLands b α p) (hβ : RayLands b β p)
    (hαβ : α < β) (hsmall : β - α < 1 / 2)
    (h0 : (0 : ℂ) ∉ rayCl b p α ∪ rayCl b p β) : secInd c b p α β 0 = 0 := by
  have hβα : β ≤ α + 1 := by linarith
  have hn0 : -(0 : ℂ) ∉ rayCl b p α ∪ rayCl b p β := by simpa using h0
  have himg : Tantibar c 0 ∉
      rayCl b (Tantibar c p) (-2 * β) ∪ rayCl b (Tantibar c p) (-2 * α) := by
    rintro (h | h)
    · exact tantibar_not_mem_rayS hB (fun h => h0 (Or.inr h))
        (fun h => hn0 (Or.inr h)) h
    · exact tantibar_not_mem_rayS hB (fun h => h0 (Or.inl h))
        (fun h => hn0 (Or.inl h)) h
  have heq := secInd_tantibar_short hB hα hβ hαβ hβα hsmall h0 hn0
  have hval := secInd_zero_or_one hB (rayLands_tantibar hB hβ)
    (rayLands_tantibar hB hα) (by linarith) (by linarith) himg
  simp only [neg_zero] at heq
  omega

lemma landing_gap_ne_half {c p : ℂ} {b : OpenPartialHomeomorph ℂ ℂ} {α β : ℝ}
    (hB : BoettcherHyp c b) (hα : RayLands b α p) (hβ : RayLands b β p)
    (h0 : (0 : ℂ) ∉ rayCl b p α ∪ rayCl b p β) : β - α ≠ 1 / 2 := by
  intro heq
  have hαβ : α < β := by linarith
  have hβα : β ≤ α + 1 := by linarith
  have hn0 : -(0 : ℂ) ∉ rayCl b p α ∪ rayCl b p β := by simpa using h0
  have h := secInd_half hB hα hβ hαβ hβα heq h0 hn0
  simp only [neg_zero] at h
  omega

lemma landing_three_has_long_gap {c p : ℂ} {b : OpenPartialHomeomorph ℂ ℂ} {α β γ : ℝ}
    (hB : BoettcherHyp c b) (hα : RayLands b α p) (hβ : RayLands b β p)
    (hγ : RayLands b γ p) (hαβ : α < β) (hβγ : β < γ) (hγα : γ < α + 1)
    (h0α : (0 : ℂ) ∉ rayCl b p α) (h0β : (0 : ℂ) ∉ rayCl b p β)
    (h0γ : (0 : ℂ) ∉ rayCl b p γ) :
    1 / 2 < β - α ∨ 1 / 2 < γ - β ∨ 1 / 2 < α + 1 - γ := by
  have hα1 : RayLands b (α + 1) p := by simpa using rayLands_add_int hα 1
  have h0α1 : (0 : ℂ) ∉ rayCl b p (α + 1) := by
    simpa using (show (0 : ℂ) ∉ rayCl b p (α + (1 : ℤ)) by rwa [rayCl_add_int])
  have h0αβ : (0 : ℂ) ∉ rayCl b p α ∪ rayCl b p β := by simp [h0α, h0β]
  have h0βγ : (0 : ℂ) ∉ rayCl b p β ∪ rayCl b p γ := by simp [h0β, h0γ]
  have h0γα : (0 : ℂ) ∉ rayCl b p γ ∪ rayCl b p (α + 1) := by simp [h0γ, h0α1]
  by_contra h
  push_neg at h
  have hshort₁ : β - α < 1 / 2 :=
    lt_of_le_of_ne h.1 (landing_gap_ne_half hB hα hβ h0αβ)
  have hshort₂ : γ - β < 1 / 2 :=
    lt_of_le_of_ne h.2.1 (landing_gap_ne_half hB hβ hγ h0βγ)
  have hshort₃ : α + 1 - γ < 1 / 2 :=
    lt_of_le_of_ne h.2.2 (landing_gap_ne_half hB hγ hα1 h0γα)
  have hsum := secInd_three_sum hB hα hβ hγ h0α h0β h0γ
  rw [secInd_zero_short hB hα hβ hαβ hshort₁ h0αβ,
    secInd_zero_short hB hβ hγ hβγ hshort₂ h0βγ,
    secInd_zero_short hB hγ hα1 hγα hshort₃ h0γα] at hsum
  norm_num at hsum

end Submission.Obl.repelling_equator_orbit_meets_basin
