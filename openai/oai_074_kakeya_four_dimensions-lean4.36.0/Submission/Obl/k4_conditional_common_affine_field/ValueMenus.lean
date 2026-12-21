import Submission.Lib.K4ScalarCoreAssembly.NeighborhoodPalettes

namespace Submission.Obl.k4_conditional_common_affine_field

open Set
open Submission.Lib.K4ScalarCoreAssembly

/-- A local predictor menu gives a local menu of value bins. The number of observations
does not enter its bound. No measurable selection of predictor witnesses is needed. -/
theorem exists_output_bin_lists {Ω I β : Type*} (d : ℕ)
    (A : Set Ω) (obs : Ω → I) (F : Ω → Fin d → ℝ)
    (L : I → Finset β) (prediction : I → β → Fin d → ℝ)
    (e R K : ℝ) (he : 0 < e) (hR : 0 ≤ R)
    (hcard : ∀ i, ((L i).card : ℝ) ≤ K)
    (hfit : ∀ ω ∈ A, ∃ a ∈ L (obs ω),
      ∀ j, |F ω j - prediction (obs ω) a j| ≤ R*e) :
    ∃ B : I → Finset (Fin d → ℤ),
      (∀ i, ((B i).card : ℝ) ≤ K*(4*R+11)^d) ∧
      ∀ ω ∈ A, (fun j => ⌊F ω j/e⌋) ∈ B (obs ω) := by
  classical
  let D : Set (Ω × β) := {z | z.1 ∈ A ∧ z.2 ∈ L (obs z.1) ∧
    ∀ j, |F z.1 j - prediction (obs z.1) z.2 j| ≤ R*e}
  obtain ⟨M, hMcard, hMknown⟩ := exists_neighborhood_field_palettes d D
    (fun z : Ω × β => (obs z.1,z.2)) (fun z => F z.1)
    (fun ia => prediction ia.1 ia.2) (fun z j => ⌊F z.1 j/e⌋)
    e R 1 he hR (by norm_num) (fun q => {q}) (fun _ => by simp)
    (fun _ _ => by simp) (fun z hz => hz.2.2)
  let B (i : I) := (L i).biUnion fun a => M (i,a)
  refine ⟨B, ?_, ?_⟩
  · intro i
    calc
      ((B i).card : ℝ) ≤ ∑ a ∈ L i, ((M (i,a)).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ L i, (4*R+11)^d := Finset.sum_le_sum fun a _ => by
        simpa only [mul_one] using hMcard (i,a)
      _ = ((L i).card : ℝ)*(4*R+11)^d := by simp
      _ ≤ K*(4*R+11)^d := mul_le_mul_of_nonneg_right (hcard i) (by positivity)
  · intro ω hω
    obtain ⟨a, ha, hfit⟩ := hfit ω hω
    apply Finset.mem_biUnion.mpr
    exact ⟨a, ha, hMknown (ω,a) ⟨hω,ha,hfit⟩⟩

end Submission.Obl.k4_conditional_common_affine_field
