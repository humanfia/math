import Submission.Obl.br3_cartesian_projection_chart.Packing

namespace Submission.Obl.br3_cartesian_projection_chart

open Finset

theorem bin_image_separated {δ a : ℝ} (hδ : 0 < δ) (R : Finset Plane) :
    ∀ x ∈ R.image (bin δ a), ∀ y ∈ R.image (bin δ a), x ≠ y → δ ≤ |x - y| := by
  classical
  intro x hx y hy hne
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
  obtain ⟨q, hq, rfl⟩ := mem_image.mp hy
  have hint : ⌊proj a p / δ⌋ ≠ ⌊proj a q / δ⌋ := by
    intro h
    exact hne (by simp [bin, h])
  have hi : (1 : ℝ) ≤ |(⌊proj a p / δ⌋ : ℝ) - (⌊proj a q / δ⌋ : ℝ)| := by
    exact_mod_cast (show (1 : ℤ) ≤ |⌊proj a p / δ⌋ - ⌊proj a q / δ⌋| from
      Int.one_le_abs (sub_ne_zero.mpr hint))
  calc
    δ = δ * 1 := (mul_one _).symm
    _ ≤ δ * |(⌊proj a p / δ⌋ : ℝ) - (⌊proj a q / δ⌋ : ℝ)| :=
      mul_le_mul_of_nonneg_left hi hδ.le
    _ = |bin δ a p - bin δ a q| := by rw [bin, bin, ← mul_sub, abs_mul, abs_of_pos hδ]

theorem grid_image_subset {δ a₀ a₁ : ℝ} {Q R : Finset Plane} (hQR : Q ⊆ R) :
    Q.image (gridMap δ a₀ a₁) ⊆ (R.image (bin δ a₀)).product (R.image (bin δ a₁)) := by
  classical
  intro e he
  obtain ⟨x, hx, rfl⟩ := mem_image.mp he
  exact mem_product.mpr ⟨mem_image_of_mem _ (hQR hx), mem_image_of_mem _ (hQR hx)⟩

/-- Absorb the absolute packing constant into one more small power. -/
theorem card_le_grid_image_power {δ σ a₀ a₁ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hσ : 0 ≤ σ) (hconst : 1024 ≤ δ ^ (-σ))
    (ha₀ : a₀ ∈ Set.Icc (0 : ℝ) 1) (htrans : δ ^ σ ≤ |a₁ - a₀|)
    (Q : Finset Plane) (hsep : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → δ ≤ dist x y) :
    (Q.card : ℝ) ≤ δ ^ (-3 * σ) * (Q.image (gridMap δ a₀ a₁)).card := by
  have hs : 0 < δ ^ σ := Real.rpow_pos_of_pos hδ _
  have hs1 : δ ^ σ ≤ 1 := Real.rpow_le_one hδ.le hδ1 hσ
  have hk : 1024 / (δ ^ σ) ^ 2 ≤ δ ^ (-3 * σ) := by
    apply (div_le_iff₀ (sq_pos_of_pos hs)).mpr
    convert hconst using 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le, ← Real.rpow_add hδ]
    congr 1
    ring
  exact (card_le_grid_image hδ hs hs1 ha₀ htrans Q hsep).trans
    (mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg _))

/-- Each rich point set gives a large set of distinct Cartesian edges. -/
theorem grid_image_card_lower {δ σ t a₀ a₁ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hσ : 0 ≤ σ) (hconst : 1024 ≤ δ ^ (-σ))
    (P Q : Finset Plane) (hsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → δ ≤ dist x y)
    (hQP : Q ⊆ P) (hsize : δ ^ (-t) ≤ (P.card : ℝ))
    (hrich : δ ^ σ * P.card ≤ (Q.card : ℝ))
    (ha₀ : a₀ ∈ Set.Icc (0 : ℝ) 1) (htrans : δ ^ σ ≤ |a₁ - a₀|) :
    δ ^ (4 * σ - t) ≤ ((Q.image (gridMap δ a₀ a₁)).card : ℝ) := by
  have hn : δ ^ (σ - t) ≤ (Q.card : ℝ) := by
    calc
      δ ^ (σ - t) = δ ^ σ * δ ^ (-t) := by rw [← Real.rpow_add hδ]; rfl
      _ ≤ δ ^ σ * P.card := mul_le_mul_of_nonneg_left hsize (Real.rpow_nonneg hδ.le _)
      _ ≤ (Q.card : ℝ) := hrich
  have hp := card_le_grid_image_power hδ hδ1 hσ hconst ha₀ htrans Q
    (fun x hx y hy hxy => hsep x (hQP hx) y (hQP hy) hxy)
  have hmul := mul_le_mul_of_nonneg_left (hn.trans hp) (Real.rpow_nonneg hδ.le (3 * σ))
  calc
    δ ^ (4 * σ - t) = δ ^ (3 * σ) * δ ^ (σ - t) := by
      rw [← Real.rpow_add hδ]; congr 1; ring
    _ ≤ δ ^ (3 * σ) * (δ ^ (-3 * σ) * (Q.image (gridMap δ a₀ a₁)).card) := hmul
    _ = (Q.image (gridMap δ a₀ a₁)).card := by
      rw [← mul_assoc, ← Real.rpow_add hδ]
      simp

theorem balanced_card_lower {δ σ t : ℝ} (hδ : 0 < δ) {A B : Finset ℝ}
    (hprod : δ ^ (4 * σ - t) ≤ (A.card : ℝ) * B.card)
    (hB : (B.card : ℝ) ≤ δ ^ (-t / 2 - σ)) :
    δ ^ (5 * σ - t / 2) ≤ (A.card : ℝ) := by
  have hp : δ ^ (4 * σ - t) ≤ (A.card : ℝ) * δ ^ (-t / 2 - σ) :=
    hprod.trans (mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _))
  have heq : δ ^ (4 * σ - t) = δ ^ (5 * σ - t / 2) * δ ^ (-t / 2 - σ) := by
    rw [← Real.rpow_add hδ]
    congr 1
    ring
  rw [heq] at hp
  exact (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hδ _)).mp hp

theorem grid_graph_density {δ σ t : ℝ} (hδ : 0 < δ) {A B : Finset ℝ}
    {E : Finset (ℝ × ℝ)} (hE : δ ^ (4 * σ - t) ≤ (E.card : ℝ))
    (hA : (A.card : ℝ) ≤ δ ^ (-t / 2 - σ))
    (hB : (B.card : ℝ) ≤ δ ^ (-t / 2 - σ)) :
    δ ^ (6 * σ) * A.card * B.card ≤ (E.card : ℝ) := by
  calc
    δ ^ (6 * σ) * A.card * B.card ≤
        δ ^ (6 * σ) * δ ^ (-t / 2 - σ) * δ ^ (-t / 2 - σ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hA (Real.rpow_nonneg hδ.le _)) hB
        (Nat.cast_nonneg _) (by positivity)
    _ = δ ^ (4 * σ - t) := by
      rw [← Real.rpow_add hδ, ← Real.rpow_add hδ]
      congr 1
      ring
    _ ≤ (E.card : ℝ) := hE

theorem factor_interval_normalize {δ σ t k : ℝ} (hδ : 0 < δ) {A : Finset ℝ}
    (hA : δ ^ (5 * σ - t / 2) ≤ (A.card : ℝ))
    (habs : ∀ y r : ℝ, δ ≤ r → r ≤ 1 →
      ((A.filter (fun x => |x - y| ≤ r)).card : ℝ) ≤ δ ^ (-t / 2 - σ) * r ^ (k / 16)) :
    ∀ y r : ℝ, δ ≤ r → r ≤ 1 →
      ((A.filter (fun x => |x - y| ≤ r)).card : ℝ) ≤
        δ ^ (-6 * σ) * r ^ (k / 16) * A.card := by
  intro y r hr hr1
  have hr0 : 0 < r := hδ.trans_le hr
  calc
    ((A.filter (fun x => |x - y| ≤ r)).card : ℝ) ≤
        δ ^ (-t / 2 - σ) * r ^ (k / 16) := habs y r hr hr1
    _ = δ ^ (-6 * σ) * r ^ (k / 16) * δ ^ (5 * σ - t / 2) := by
      have he : -t / 2 - σ = -6 * σ + (5 * σ - t / 2) := by ring
      rw [he, Real.rpow_add hδ]
      ring
    _ ≤ δ ^ (-6 * σ) * r ^ (k / 16) * A.card :=
      mul_le_mul_of_nonneg_left hA (by positivity)

theorem factor_nonempty {δ x : ℝ} (hδ : 0 < δ) {A : Finset ℝ}
    (hA : δ ^ x ≤ (A.card : ℝ)) : A.Nonempty := by
  exact card_pos.mp (by exact_mod_cast (Real.rpow_pos_of_pos hδ x).trans_le hA)

end Submission.Obl.br3_cartesian_projection_chart
