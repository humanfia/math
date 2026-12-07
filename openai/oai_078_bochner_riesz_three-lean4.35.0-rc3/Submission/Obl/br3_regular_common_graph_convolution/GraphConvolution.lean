import Submission.Obl.br3_regular_common_graph_convolution.WeightedLaw
import Submission.Obl.br3_regular_common_graph_convolution.Rows
import Submission.Obl.br3_regular_common_graph_convolution.Shear

namespace Submission.Obl.br3_regular_common_graph_convolution

open Finset

private theorem rounded_dilate_bound {δ μ y : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hμ : |μ| ≤ 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |((ChainApp.rd δ μ y : ℤ) : ℝ)| ≤ 2/δ := by
  have hmy : |μ*y| ≤ 1 := by
    calc
      |μ*y| = |μ| * |y| := abs_mul _ _
      _ ≤ 1*1 := mul_le_mul hμ (by simpa [abs_of_nonneg hy.1] using hy.2)
        (abs_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  have ht : |μ*y/δ| ≤ 1/δ := by
    simpa [abs_div, abs_of_pos hδ] using div_le_div_of_nonneg_right hmy hδ.le
  have hinv : 1 ≤ 1/δ := (le_div_iff₀ hδ).mpr (by simpa using hδ1)
  have hfloor := Int.floor_le (μ*y/δ)
  have hceil := Int.lt_floor_add_one (μ*y/δ)
  obtain ⟨hlo,hhi⟩ := abs_le.mp ht
  unfold ChainApp.rd
  apply abs_le.mpr
  simp only [div_eq_mul_inv, one_mul] at hlo hhi hinv hfloor hceil ⊢
  constructor <;> linarith

/-- A common dense graph gives joint convolution energy for every bounded slope tuple.
All losses here are explicit finite constants. -/
theorem common_graph_convolution (K : ℕ) (hK : 0 < K)
    (δ ρ L : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hρ : 0 < ρ) (hL : 0 < L)
    (A B : Finset ℝ) (hA : A.Nonempty) (hB : B.Nonempty)
    (hboxA : ∀ x ∈ A, x ∈ Set.Icc (0 : ℝ) 1)
    (hboxB : ∀ y ∈ B, y ∈ Set.Icc (0 : ℝ) 1)
    (hsepA : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → δ ≤ |x-y|)
    (c₀ : ℝ) (hc₀ : c₀ ∈ Set.Icc (0 : ℝ) 1)
    (c : Fin K → ℝ) (hc : ∀ i, c i ∈ Set.Icc (0 : ℝ) 1)
    (H : Finset (ℝ × ℝ)) (hH : H ⊆ A.product B)
    (hdense : ρ*A.card*B.card ≤ (H.card : ℝ))
    (hbins₀ : ((H.image (slopeBin δ c₀)).card : ℝ) ≤ L*A.card)
    (hbins : ∀ i, ((H.image (slopeBin δ (c i))).card : ℝ) ≤ L*A.card) :
    ∃ X S : Finset ℤ, ∃ ν : ℤ → ℝ,
      X.Nonempty ∧ (X.card : ℝ) ≤ L*A.card ∧
      (∀ x ∈ X, |(x : ℝ)| ≤ 2/δ) ∧
      (∀ z ∈ S, |(z : ℝ)| ≤ 2*(K : ℝ)/δ) ∧
      (∀ z : ℤ, 0 ≤ ν z) ∧ (∑ z ∈ S, ν z)=1 ∧
      (∀ z : ℤ, ν z = ((Finset.univ.filter (fun y : Fin K → ↥B =>
        (∑ i : Fin K, ⌊(c i-c₀)*(y i : ℝ)/δ⌋)=z)).card : ℝ)/(B.card : ℝ)^K) ∧
      (X.card : ℝ)/2 * (ρ^3/(32*(K : ℝ)*L^3))^K ≤
        (∑ x ∈ X, ∑ y ∈ X, ∑ z ∈ S, ∑ w ∈ S,
          if x+z=y+w then ν z*ν w else 0) := by
  classical
  have hApos : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA.card_pos
  have hBpos : (0 : ℝ) < B.card := Nat.cast_pos.mpr hB.card_pos
  have hKR : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  let μ (j : ℕ) : ℝ := c ⟨j%K, Nat.mod_lt _ hK⟩-c₀
  have hμ (i : Fin K) : μ i = c i-c₀ := by
    dsimp [μ]
    congr 2
    exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
  let T := H.image (shearLabel δ c₀)
  let F := H.image (slopeBin δ c₀)
  have hTF : T ⊆ F.product B := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    exact mem_product.mpr ⟨mem_image_of_mem _ hp,(mem_product.mp (hH hp)).2⟩
  have hcardT : T.card = H.card := card_image_of_injOn
    (shearLabel_injOn hδ H (fun p hp q hq _ hne => hsepA p.1
      (mem_product.mp (hH hp)).1 q.1 (mem_product.mp (hH hq)).1 hne))
  let t : ℝ := ρ/(2*L)*B.card
  have ht : 0 < t := by dsimp [t]; positivity
  obtain ⟨U,G,hUF,hGT,hGUB,hret,hrich,hupper⟩ := rich_rows T F B hTF t ht.le
  have hrem : t*(F.card : ℝ) ≤ ρ/2*A.card*B.card := by
    calc
      _ ≤ t*(L*A.card) := mul_le_mul_of_nonneg_left hbins₀ ht.le
      _ = _ := by dsimp [t]; field_simp <;> ring
  have hGcard : ρ/2*A.card*B.card ≤ (G.card : ℝ) := by
    rw [hcardT] at hret
    linarith
  have hUlow : ρ/2*A.card ≤ (U.card : ℝ) := by nlinarith [hGcard,hupper]
  have hUne : U.Nonempty := card_pos.mp (Nat.cast_pos.mp
    (lt_of_lt_of_le (mul_pos (div_pos hρ (by norm_num)) hApos) hUlow))
  have hUupper : (U.card : ℝ) ≤ L*A.card :=
    (Nat.cast_le.mpr (card_le_card hUF)).trans hbins₀
  have hproj (j : ℕ) : ((G.image (ChainApp.proj δ (μ j))).card : ℝ) ≤
      (4*L/ρ)*U.card := by
    have himg : ((G.image (ChainApp.proj δ (μ j))).card : ℝ) ≤
        ((T.image (shearProj δ (μ j))).card : ℝ) := by
      exact_mod_cast card_le_card (image_subset_image hGT)
    have hshear : ((T.image (shearProj δ (μ j))).card : ℝ) ≤
        2*((H.image (slopeBin δ (c ⟨j%K, Nat.mod_lt _ hK⟩))).card : ℝ) := by
      exact_mod_cast card_image_shearProj_le (c := c₀)
        (c' := c ⟨j%K, Nat.mod_lt _ hK⟩) hδ H
    have hcompare : 2*L*A.card ≤ (4*L/ρ)*U.card := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hρ]
      nlinarith [hUlow]
    have hb : 2*((H.image (slopeBin δ (c ⟨j%K, Nat.mod_lt _ hK⟩))).card : ℝ) ≤
        2*L*A.card := by nlinarith [hbins ⟨j%K, Nat.mod_lt _ hK⟩]
    exact himg.trans (hshear.trans (hb.trans hcompare))
  have hchain := ChainApp.joint_collision_lower G U B δ μ (ρ/(2*L)) (4*L/ρ) K hK
    (by positivity) (by positivity) hB
    (fun p hp => (mem_product.mp (hGUB hp)).2) hrich hproj
  have hcoeff : (ρ/(2*L))^2*(B.card : ℝ)^2/(4*L/ρ)/(2*(K : ℝ)) =
      (ρ^3/(32*(K : ℝ)*L^3))*(B.card : ℝ)^2 := by field_simp <;> ring
  rw [hcoeff, mul_pow, ← pow_mul] at hchain
  have hpow : 0 < (B.card : ℝ)^(2*K) := pow_pos hBpos _
  refine ⟨U, WeightedLaw.support B δ μ K, WeightedLaw.law B δ μ K,
    hUne,hUupper,?_,?_,WeightedLaw.law_nonneg B δ μ K,
    WeightedLaw.law_mass B hB δ μ K,?_,?_⟩
  · intro u hu
    obtain ⟨p,hp,heq⟩ := mem_image.mp (hUF hu)
    have hpA := hboxA p.1 (mem_product.mp (hH hp)).1
    have hpB := hboxB p.2 (mem_product.mp (hH hp)).2
    have hprod : 0 ≤ c₀*p.2 ∧ c₀*p.2 ≤ 1 :=
      ⟨mul_nonneg hc₀.1 hpB.1, mul_le_one₀ hc₀.2 hpB.1 hpB.2⟩
    rw [← heq]
    have hnonneg : (0 : ℝ) ≤ (slopeBin δ c₀ p : ℝ) :=
      by exact_mod_cast (Int.floor_nonneg.mpr
        (div_nonneg (by linarith [hpA.1,hprod.1]) hδ.le))
    rw [abs_of_nonneg hnonneg]
    exact (Int.floor_le _).trans ((div_le_div_iff_of_pos_right hδ).mpr (by linarith [hpA.2,hprod.2]))
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    change |((∑ i : Fin K, ChainApp.rd δ (μ i) (y i : ℝ) : ℤ) : ℝ)| ≤ _
    rw [Int.cast_sum]
    calc
      _ ≤ ∑ i : Fin K, |((ChainApp.rd δ (μ i) (y i : ℝ) : ℤ) : ℝ)| :=
        abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin K, 2/δ := by
        apply sum_le_sum
        intro i hi
        apply rounded_dilate_bound hδ hδ1
        · rw [hμ i]
          exact abs_le.mpr ⟨by linarith [(hc i).1,hc₀.2], by linarith [(hc i).2,hc₀.1]⟩
        · exact hboxB _ (y i).property
      _ = _ := by simp; ring
  · intro z
    unfold WeightedLaw.law WeightedLaw.count WeightedLaw.value ChainApp.rd
    simp_rw [hμ]
  · rw [WeightedLaw.energy_eq]
    calc
      _ = ((U.card : ℝ)/2 * (ρ^3/(32*(K : ℝ)*L^3))^K * (B.card : ℝ)^(2*K)) /
          (B.card : ℝ)^(2*K) := (mul_div_cancel_right₀ _ hpow.ne').symm
      _ ≤ _ := div_le_div_of_nonneg_right (by simpa only [mul_assoc] using hchain) hpow.le

end Submission.Obl.br3_regular_common_graph_convolution
