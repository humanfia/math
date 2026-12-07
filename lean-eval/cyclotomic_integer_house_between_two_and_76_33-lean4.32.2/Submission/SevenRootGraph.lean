import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Submission.LowMoment
import Submission.RootGeometry

namespace Submission.SevenRootGraph

open scoped ZMod

set_option maxHeartbeats 1000000

/-- If seven distinct algebraic integers have pairwise moments below the
squarefree budget, their root-of-unity difference graph would have too many
edges. Turán's theorem and planar root geometry rule this out. -/
theorem forty_seven_le_pairwise_sum
    {K : Type*} [Field K] [NumberField K]
    (coeff : ZMod 7 → K) (moment : ZMod 7 → ZMod 7 → ℝ)
    (hnonneg : ∀ r s, 0 ≤ moment r s)
    (hone : ∀ r s, r ≠ s → 1 ≤ moment r s)
    (hroot : ∀ r s, r ≠ s → moment r s < (3 : ℝ) / 2 →
      IsOfFinOrder (coeff r - coeff s)) :
    47 ≤ ∑ r : ZMod 7, ∑ s : ZMod 7, moment r s := by
  classical
  let G : SimpleGraph (ZMod 7) :=
    { Adj := fun r s => IsOfFinOrder (coeff r - coeff s)
      symm := ⟨by
        intro r s hrs
        have hneg := (Cassels.finOrder_neg_one (K := K)).mul hrs
        rw [show coeff s - coeff r =
          (-1 : K) * (coeff r - coeff s) by ring]
        exact hneg⟩
      loopless := ⟨by
        intro r hrr
        exact RootGeometry.ne_zero_of_isOfFinOrder hrr (sub_self (coeff r))⟩ }
  have hcliqueFree : G.CliqueFree 4 := by
    intro S hS
    obtain ⟨x₀, x₁, x₂, x₃, h₀₁, h₀₂, h₀₃, h₁₂, h₁₃, h₂₃, rfl⟩ :=
      Finset.card_eq_four.mp hS.card_eq
    apply RootGeometry.no_four_pairwise_root_differences
      (coeff x₀) (coeff x₁) (coeff x₂) (coeff x₃)
    · exact hS.isClique (by simp) (by simp) h₀₁.symm
    · exact hS.isClique (by simp) (by simp) h₀₂.symm
    · exact hS.isClique (by simp) (by simp) h₀₃.symm
    · exact hS.isClique (by simp) (by simp) h₁₂
    · exact hS.isClique (by simp) (by simp) h₁₃
    · exact hS.isClique (by simp) (by simp) h₂₃
  have hedge : G.edgeFinset.card ≤ 16 := by
    have h := SimpleGraph.CliqueFree.card_edgeFinset_le
      (G := G) (r := 3) (by simpa using hcliqueFree)
    norm_num [ZMod.card] at h
    exact h
  let A : Finset (ZMod 7 × ZMod 7) :=
    Finset.univ.filter fun z => G.Adj z.1 z.2
  let O : Finset (ZMod 7 × ZMod 7) :=
    Finset.univ.filter fun z => z.1 ≠ z.2
  let B : Finset (ZMod 7 × ZMod 7) := O \ A
  have hAcard : A.card = 2 * G.edgeFinset.card := by
    symm
    simpa only [A] using G.two_mul_card_edgeFinset
  have hAcard_le : A.card ≤ 32 := by omega
  have hOcard : O.card = 42 := by
    dsimp only [O]
    decide
  have hAO : A ⊆ O := by
    intro z hz
    have hzadj : G.Adj z.1 z.2 := (Finset.mem_filter.mp hz).2
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, G.ne_of_adj hzadj⟩
  have hBcard : B.card = 42 - A.card := by
    dsimp only [B]
    rw [Finset.card_sdiff_of_subset hAO, hOcard]
  have hA_lower :
      (A.card : ℝ) ≤ ∑ z ∈ A, moment z.1 z.2 := by
    calc
      (A.card : ℝ) = ∑ _z ∈ A, (1 : ℝ) := by simp
      _ ≤ ∑ z ∈ A, moment z.1 z.2 := by
        apply Finset.sum_le_sum
        intro z hz
        have hzadj : G.Adj z.1 z.2 := (Finset.mem_filter.mp hz).2
        exact hone z.1 z.2 (G.ne_of_adj hzadj)
  have hB_lower :
      (3 : ℝ) / 2 * B.card ≤ ∑ z ∈ B, moment z.1 z.2 := by
    calc
      (3 : ℝ) / 2 * B.card =
          ∑ _z ∈ B, ((3 : ℝ) / 2) := by simp [mul_comm]
      _ ≤ ∑ z ∈ B, moment z.1 z.2 := by
        apply Finset.sum_le_sum
        intro z hz
        have hzO : z ∈ O := (Finset.mem_sdiff.mp hz).1
        have hzne : z.1 ≠ z.2 := (Finset.mem_filter.mp hzO).2
        have hznot : ¬G.Adj z.1 z.2 := by
          intro hzadj
          exact (Finset.mem_sdiff.mp hz).2
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzadj⟩)
        apply le_of_not_gt
        intro hlt
        exact hznot (hroot z.1 z.2 hzne hlt)
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro z hzA hzB
    exact (Finset.mem_sdiff.mp hzB).2 hzA
  have hsum_le :
      (∑ z ∈ A, moment z.1 z.2) +
          ∑ z ∈ B, moment z.1 z.2 ≤
        ∑ r : ZMod 7, ∑ s : ZMod 7, moment r s := by
    calc
      (∑ z ∈ A, moment z.1 z.2) +
          ∑ z ∈ B, moment z.1 z.2 =
          ∑ z ∈ A ∪ B, moment z.1 z.2 :=
            (Finset.sum_union hAB).symm
      _ ≤ ∑ z ∈ (Finset.univ : Finset (ZMod 7 × ZMod 7)),
          moment z.1 z.2 := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.subset_univ _)
            intro z _ _
            exact hnonneg z.1 z.2
      _ = ∑ r : ZMod 7, ∑ s : ZMod 7, moment r s := by
        rw [Fintype.sum_prod_type]
  have hAcast : (A.card : ℝ) ≤ 32 := by exact_mod_cast hAcard_le
  have hBcast : (B.card : ℝ) = 42 - A.card := by
    rw [hBcard, Nat.cast_sub (by omega : A.card ≤ 42)]
    norm_num
  rw [hBcast] at hB_lower
  nlinarith [hA_lower, hB_lower, hsum_le]

end Submission.SevenRootGraph
