import Submission.Lib.BR3SpatialTrees
import Submission.Obl.br3_regular_rounded_affine_bit_capture.Profile

namespace Submission.Obl.br3_regular_rounded_affine_bit_capture

open scoped BigOperators

/-- A retained product gives the spatial entropy budget. Windows before the
shift have identical source endpoints and contribute exactly zero. -/
theorem source_entropy_le_of_product {r m l p : ℕ} (B : Finset ℝ) (J : Finset ℕ)
    {σ L : ℝ} (hσ : 0 ≤ σ) (hL : 0 ≤ L) (F : ℕ → ℝ)
    (hF0 : ∀ j ∈ Finset.range l, 0 ≤ F j)
    (hF1 : ∀ j ∈ Finset.range l, F j ≤ 1)
    (hret : (2 : ℝ)^(-σ*(m*l)) ≤ ∏ j ∈ Finset.range l, F j)
    (hfactor : ∀ j ∈ Finset.range l \ J, p < m*(j+1) →
      F j ≤ (2 : ℝ)^(σ*m+L-
        (sourceProfile r B ((m*(j+1)-p)/r) - sourceProfile r B ((m*j-p)/r)))) :
    (∑ j ∈ Finset.range l \ J,
      (sourceProfile r B ((m*(j+1)-p)/r) - sourceProfile r B ((m*j-p)/r))) ≤
        2*σ*(m*l)+L*l := by
  classical
  let A := Finset.range l \ J
  let G := A.filter (fun j => p < m*(j+1))
  let d := fun j => sourceProfile r B ((m*(j+1)-p)/r) - sourceProfile r B ((m*j-p)/r)
  have hGA : G ⊆ A := Finset.filter_subset _ _
  have hGl : G ⊆ Finset.range l := hGA.trans Finset.sdiff_subset
  have hsum : (∑ j ∈ G, d j) = ∑ j ∈ A, d j := by
    apply Finset.sum_subset hGA
    intro j hj hjG
    have hbefore : m*(j+1) ≤ p := by
      by_contra h
      exact hjG (Finset.mem_filter.mpr ⟨hj, by omega⟩)
    have hbefore' : m*j ≤ p := (Nat.mul_le_mul_left m (Nat.le_succ j)).trans hbefore
    simp only [d, Nat.sub_eq_zero_of_le hbefore, Nat.sub_eq_zero_of_le hbefore',
      Nat.zero_div, sub_self]
  have hret' : (2 : ℝ)^(-(σ*(m*l))) ≤ ∏ j ∈ Finset.range l, F j := by
    convert hret using 1 <;> congr 1 <;> ring
  have hexp := Submission.Lib.BR3SpatialTrees.product_exponent_budget
    (Finset.range l) G hGl F (fun _ => σ*m+L) d hF0 hF1 (by norm_num : (1 : ℝ) < 2)
    hret' (fun j hj => hfactor j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2)
  have hcard : G.card ≤ l := (Finset.card_le_card hGl).trans_eq (Finset.card_range l)
  have hq : 0 ≤ σ*(m : ℝ)+L := by positivity
  have hcost : (∑ j ∈ G, (σ*(m : ℝ)+L)) ≤ (σ*m+L)*l := by
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_comm] using
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard : (G.card : ℝ) ≤ l) hq
  rw [hsum] at hexp
  change (∑ j ∈ A, d j) ≤ 2*σ*(m*l)+L*l
  nlinarith

end Submission.Obl.br3_regular_rounded_affine_bit_capture
