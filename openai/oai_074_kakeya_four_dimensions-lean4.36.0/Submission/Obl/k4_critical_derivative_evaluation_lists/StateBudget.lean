import Submission.Lib.K4QuadraticSublevel

namespace Submission.Obl.k4_critical_derivative_evaluation_lists

open MeasureTheory Set Finset
open scoped ENNReal Classical

noncomputable section

def subbinStateTable {Γ Q : Type*} [DecidableEq Γ] [DecidableEq Q]
    (G : Finset Γ) (T : Finset ℤ) (C : Γ → Finset Q) : Finset (Γ × ℤ × Q) :=
  G.biUnion (fun g => (T.product (C g)).image (fun z => (g, z.1, z.2)))

theorem mem_subbinStateTable {Γ Q : Type*} [DecidableEq Γ] [DecidableEq Q]
    (G : Finset Γ) (T : Finset ℤ) (C : Γ → Finset Q) (g : Γ) (u : ℤ) (q : Q) :
    (g, u, q) ∈ subbinStateTable G T C ↔ g ∈ G ∧ u ∈ T ∧ q ∈ C g := by
  constructor
  · intro h
    obtain ⟨g', hg', hz⟩ := Finset.mem_biUnion.mp h
    obtain ⟨⟨u', q'⟩, hz', heq⟩ := Finset.mem_image.mp hz
    have heq' := Prod.mk.inj heq
    obtain rfl := heq'.1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq'.2
    exact ⟨hg', Finset.mem_product.mp hz'⟩
  · rintro ⟨hg, hu, hq⟩
    exact Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_image.mpr
      ⟨(u, q), Finset.mem_product.mpr ⟨hu, hq⟩, rfl⟩⟩

theorem sum_subbinStateTable {Γ Q : Type*} [DecidableEq Γ] [DecidableEq Q]
    (G : Finset Γ) (T : Finset ℤ) (C : Γ → Finset Q) (θ : Γ → ℝ) :
    (∑ q ∈ subbinStateTable G T C, θ q.1) =
      ∑ g ∈ G, (T.card : ℝ) * ((C g).card : ℝ) * θ g := by
  rw [subbinStateTable, Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro g hg
    rw [Finset.sum_image (by
      intro z hz z' hz' heq
      exact Prod.ext (congrArg (fun q => q.2.1) heq) (congrArg (fun q => q.2.2) heq))]
    simp only [Finset.sum_const, nsmul_eq_mul]
    rw [Finset.product_eq_sprod, Finset.card_product]
    push_cast
    ring
  · intro g hg g' hg' hne
    apply Finset.disjoint_left.mpr
    intro q hq hq'
    obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp hq
    obtain ⟨z', hz', heq'⟩ := Finset.mem_image.mp hq'
    exact hne ((congrArg Prod.fst heq).trans (congrArg Prod.fst heq').symm)

/-- The time grid cancels from the sum of the unchanged group/coefficient
subbin floors. Only the earlier coefficient counts and reference budget remain. -/
theorem subbin_state_floor_budget {Γ Q : Type*} [DecidableEq Γ] [DecidableEq Q]
    (G : Finset Γ) (T : Finset ℤ) (C : Γ → Finset Q)
    (W : Γ → ℝ) (h q L A B V : ℝ)
    (hh : 0 ≤ h) (hq : 0 ≤ q) (hL : 0 < L) (hA : 0 ≤ A)
    (hW : ∀ g, 0 ≤ W g)
    (hC : ∀ g ∈ G, ((C g).card : ℝ) * q ≤ A)
    (hT : (T.card : ℝ) * h ≤ V) (hbudget : ∑ g ∈ G, W g ≤ B) :
    (∑ z ∈ subbinStateTable G T C, ENNReal.ofReal (h * W z.1 * q / L)) ≤
      ENNReal.ofReal (V * A * B / L) := by
  have hnonneg (g : Γ) : 0 ≤ h * W g * q / L :=
    div_nonneg (mul_nonneg (mul_nonneg hh (hW g)) hq) hL.le
  rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ => hnonneg z.1)]
  rw [sum_subbinStateTable G T C (fun g => h * W g * q / L)]
  apply ENNReal.ofReal_le_ofReal
  have hsum : (∑ g ∈ G, ((C g).card : ℝ) * q * W g) ≤ A * B := by
    calc
      _ ≤ ∑ g ∈ G, A * W g := Finset.sum_le_sum
        (fun g hg => mul_le_mul_of_nonneg_right (hC g hg) (hW g))
      _ = A * ∑ g ∈ G, W g := (Finset.mul_sum _ _ _).symm
      _ ≤ A * B := mul_le_mul_of_nonneg_left hbudget hA
  calc
    _ = ((T.card : ℝ) * h) * (∑ g ∈ G, ((C g).card : ℝ) * q * W g) / L := by
      rw [Finset.mul_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro g hg
      ring
    _ ≤ V * (A * B) / L := by
      apply div_le_div_of_nonneg_right _ hL.le
      apply mul_le_mul hT hsum
      · exact Finset.sum_nonneg (fun g _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hq) (hW g))
      · exact (mul_nonneg (Nat.cast_nonneg _) hh).trans hT
    _ = _ := by ring

/-- A unit time interval has a finite subbin table with a constant total
length budget, including its endpoints. -/
theorem unit_time_subbins {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) :
    ∃ T : Finset ℤ, (T.card : ℝ) * h ≤ 4 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ⌊t / h⌋ ∈ T := by
  have hg := Submission.Lib.K4QuadraticSublevel.grid_bins_of_pairwise_dist_le
    (Icc (0 : ℝ) 1) (show (0 : ℝ) ≤ 1 by norm_num) hh 0 (by
      intro x hx y hy
      rw [Real.dist_eq]
      exact abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hy.1, hx.2]⟩)
  refine ⟨hg.1.toFinset, ?_, ?_⟩
  · have hc : (hg.1.toFinset.card : ℝ) ≤ 2 / h + 2 := by
      have hc' := hg.2
      rw [Set.ncard_eq_toFinset_card _ hg.1] at hc'
      simpa only [mul_one] using hc' 
    have hmul := mul_le_mul_of_nonneg_right hc hh.le
    have heq : (2 / h + 2) * h = 2 + 2 * h := by field_simp
    rw [heq] at hmul
    linarith
  · intro t ht
    apply hg.1.mem_toFinset.mpr
    exact ⟨t, ht, by simp only [sub_zero]⟩

end
end Submission.Obl.k4_critical_derivative_evaluation_lists
