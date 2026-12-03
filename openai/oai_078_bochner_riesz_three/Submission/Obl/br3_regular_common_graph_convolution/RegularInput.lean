import Submission.Obl.br3_regular_common_graph_convolution.Assembly
import Submission.Obl.br3_regular_common_graph_convolution.ExtractionScale
import Submission.Obl.br3_abc_uniform_bad_relations.Partition
import Submission.Obl.br3_abc_uniform_bad_relations.DenseProduct
import Submission.Obl.br3_regular_time_mesh_transfer.Parameters

namespace Submission.Obl.br3_regular_common_graph_convolution

open Finset

/-- Exact equal occupied-cell populations at every block scale. -/
def AllRegular (r : ℕ) (B : Finset ℝ) : Prop :=
  ∀ k : ℕ, ∀ x ∈ B, ∀ y ∈ B,
    (B.filter (fun z => ⌊(2 : ℝ)^(r*k)*z⌋ = ⌊(2 : ℝ)^(r*k)*x⌋)).card =
    (B.filter (fun z => ⌊(2 : ℝ)^(r*k)*z⌋ = ⌊(2 : ℝ)^(r*k)*y⌋)).card

/-- Near-partition only the column set. The singleton menu on the row side
preserves relative graph density through the accepted product-selection API. -/
theorem regular_preparation : RegularPreparation AllRegular := by
  classical
  intro η hη
  obtain ⟨R,hR⟩ := uniform_regular_extraction (η/4) (by positivity)
  obtain ⟨d,hd,hsmall⟩ :=
    Submission.Obl.br3_regular_time_mesh_transfer.exists_rpow_threshold
      (d := η/2) (e := 1/4) (by positivity) (by norm_num)
  refine ⟨R,?_⟩
  intro r hr hRr
  obtain ⟨D,hD,hex⟩ := hR r hr hRr
  refine ⟨min D (min d 1),lt_min hD (lt_min hd one_pos),?_⟩
  intro δ hδ hδD θ hθlower hθ1 A B C H hB hboxB hsep hH
  have hδDext : δ < D := lt_of_lt_of_le hδD (min_le_left _ _)
  have hδd : δ < d := lt_of_lt_of_le hδD ((min_le_right _ _).trans (min_le_left _ _))
  have hδ1 : δ ≤ 1 := le_of_lt (lt_of_lt_of_le hδD ((min_le_right _ _).trans (min_le_right _ _)))
  let q : ℝ := δ^(η/4)
  let ε : ℝ := θ/4
  have hq : 0 < q := Real.rpow_pos_of_pos hδ _
  have hθ : 0 < θ := lt_of_lt_of_le hq hθlower
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε < 1 := by dsimp [ε]; linarith
  have hexB : ∀ U ⊆ B, U.Nonempty → ∃ X : Finset ℝ,
      X ⊆ U ∧ X.Nonempty ∧ AllRegular r X ∧ q*U.card ≤ (X.card : ℝ) := by
    intro U hUB hU
    exact hex δ hδ hδDext U hU
      (fun x hx y hy hne => hsep x (hUB hx) y (hUB hy) hne)
  obtain ⟨Q,hQne,hQ,hQdisj,hQrem,hQbound⟩ :=
    Submission.Obl.br3_abc_uniform_bad_relations.exists_extraction_menu B (AllRegular r) hB
      hq hε hε1 hexB
  have hpowhalf : δ^(η/2)=q*q := by
    dsimp [q]
    rw [← Real.rpow_add hδ]
    congr 1
    ring
  have hpowfull : δ^η=δ^(η/2)*δ^(η/2) := by
    rw [← Real.rpow_add hδ]
    congr 1
    ring
  have hpiece : δ^η ≤ q*ε := by
    have hsmall' := hsmall δ hδ hδd
    have h1 := mul_le_mul_of_nonneg_left hθlower hq.le
    have h2 := mul_le_mul_of_nonneg_left hsmall' (Real.rpow_nonneg hδ.le (η/2))
    dsimp [ε]
    rw [hpowfull]
    rw [hpowhalf] at h2
    nlinarith [h1,h2]
  have hgood (Y : Finset ℝ) (hY : Y ∈ Q) :
      Y ⊆ B ∧ Y.Nonempty ∧ AllRegular r Y ∧ δ^η*B.card ≤ (Y.card : ℝ) := by
    obtain ⟨hYB,hYne,hYreg,hYsize⟩ := hQ Y hY
    exact ⟨hYB,hYne,hYreg,(mul_le_mul_of_nonneg_right hpiece (Nat.cast_nonneg _)).trans hYsize⟩
  by_cases hC : C.Nonempty
  · obtain ⟨X,hXA,Y,hYQ,Z,hZC,hZne,hZsize,hZdense⟩ :=
      Submission.Obl.br3_abc_uniform_bad_relations.exists_common_dense_piece_product
        A B C {A} Q hC (singleton_nonempty _) hQne
        (fun X hX => (mem_singleton.mp hX) ▸ subset_refl A)
        (fun Y hY => (hQ Y hY).1) (by simp) hQdisj
        hθ.le (show 4*ε ≤ θ by dsimp [ε]; linarith) (mul_pos hq hε)
        (by simpa using hQbound) (by simp; positivity) hQrem H hH
    have hXA' : X=A := mem_singleton.mp hXA
    subst X
    obtain ⟨hYB,hYne,hYreg,hYsize⟩ := hgood Y hYQ
    refine ⟨Y,Z,hYB,hYne,hYreg,hYsize,hZC,?_,?_⟩
    · have hmon : δ^(η/2) ≤ q :=
        Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
      have hm := mul_le_mul_of_nonneg_left hmon hθ.le
      have hm' := mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg C.card : (0 : ℝ) ≤ C.card)
      dsimp [ε] at hZsize
      nlinarith [hZsize,hm']
    · intro c hc
      have heq : (H c) ∩ A.product Y = (H c).filter (fun p => p.2 ∈ Y) := by
        ext p
        constructor
        · intro hp
          exact mem_filter.mpr ⟨(mem_inter.mp hp).1,(mem_product.mp (mem_inter.mp hp).2).2⟩
        · intro hp
          exact mem_inter.mpr ⟨(mem_filter.mp hp).1,mem_product.mpr
            ⟨(mem_product.mp ((hH c (hZC hc)).1 (mem_filter.mp hp).1)).1,(mem_filter.mp hp).2⟩⟩
      have h := hZdense c hc
      rw [heq] at h
      linarith
  · obtain ⟨Y,hY⟩ := hQne
    obtain ⟨hYB,hYne,hYreg,hYsize⟩ := hgood Y hY
    have hCempty : C=∅ := not_nonempty_iff_eq_empty.mp hC
    exact ⟨Y,∅,hYB,hYne,hYreg,hYsize,empty_subset _,by simp [hCempty],by simp⟩

end Submission.Obl.br3_regular_common_graph_convolution
