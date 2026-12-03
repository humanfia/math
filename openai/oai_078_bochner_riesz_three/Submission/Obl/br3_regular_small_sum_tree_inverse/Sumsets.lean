import Mathlib

namespace Submission.Obl.br3_regular_small_sum_tree_inverse

open Finset
open scoped Pointwise

/-- The scope-free tuple description is the usual iterated sumset. -/
theorem tuple_sumset_eq (t : ℕ) (B : Finset ℤ) :
    (Fintype.piFinset (fun _ : Fin t => B)).image
      (fun w => ∑ i : Fin t, w i) = t • B := by
  classical
  ext z
  simp only [mem_image, Fintype.mem_piFinset, mem_nsmul]
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨fun i => ⟨f i, hf i⟩, ?_⟩
    exact List.sum_ofFn
  · rintro ⟨f, hf⟩
    refine ⟨fun i => (f i : ℤ), fun i => (f i).property, ?_⟩
    simpa only [List.sum_ofFn] using hf

/-- Pluennecke bounds the scope-free iterated sumset in real cardinalities. -/
theorem tuple_sumset_card_le (A B : Finset ℤ) (hA : A.Nonempty) (t : ℕ)
    {K : ℝ}
    (hsmall : (((A.product B).image (fun p => p.1 + p.2)).card : ℝ) ≤ K * A.card) :
    (((Fintype.piFinset (fun _ : Fin t => B)).image
      (fun w => ∑ i : Fin t, w i)).card : ℝ) ≤ K ^ t * A.card := by
  have hApos : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA.card_pos
  have hpl := Finset.pluennecke_ruzsa_inequality_nsmul_add hA B t
  have hplR : ((t • B).card : ℝ) ≤
      (((A + B).card : ℝ) / A.card) ^ t * A.card := by
    have h := (NNRat.cast_le (K := ℝ)).mpr hpl
    push_cast at h
    exact h
  have hadd : (A.product B).image (fun p => p.1 + p.2) = A + B := Finset.add_def.symm
  have hratio : ((A + B).card : ℝ) / A.card ≤ K := by
    apply (div_le_iff₀ hApos).mpr
    simpa only [hadd] using hsmall
  rw [tuple_sumset_eq]
  exact hplR.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hratio t) (by positivity))

/-- Divide the sumset upper bound from its saturation lower bound. -/
theorem saturation_budget {e : ℝ} (m l t : ℕ) (A B : Finset ℤ)
    (hA : A.Nonempty) (ht : 0 < t) (H : Finset ℕ)
    (hsmall : (((A.product B).image (fun p => p.1 + p.2)).card : ℝ) ≤
      (2 : ℝ) ^ ((e / t) * (m * l)) * A.card)
    (hsat : (2 : ℝ) ^ ((1-e)*m*H.card-e*m*l) ≤
      (((Fintype.piFinset (fun _ : Fin t => B)).image
        (fun w => ∑ i : Fin t, w i)).card : ℝ)) :
    (2 : ℝ) ^ ((1-e)*m*H.card-2*e*m*l) ≤ A.card := by
  have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ht)
  have hu := tuple_sumset_card_le A B hA t hsmall
  have hexp : ((e / t) * ((m : ℝ) * l)) * t = e * m * l := by
    field_simp
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), hexp] at hu
  have h := hsat.trans hu
  have hp : (0 : ℝ) < (2 : ℝ) ^ (e * m * l) := Real.rpow_pos_of_pos (by norm_num) _
  apply (mul_le_mul_iff_left₀ hp).mp
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  have heq : ((1-e)*m*H.card-2*e*m*l)+e*m*l =
      (1-e)*m*H.card-e*m*l := by ring
  rw [heq]
  simpa only [mul_comm] using h

end Submission.Obl.br3_regular_small_sum_tree_inverse
