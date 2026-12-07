import Submission.Lib.BR3IntegerEnergy.Energy

namespace Submission.Lib.BR3IntegerEnergy

open Finset
open scoped Pointwise

/-- Large second moment forces many points to lie in fibers of appreciable size. -/
theorem popular_fiber_estimates {ι : Type*} (s : Finset ι) (m : ι → ℝ) (R ρ : ℝ)
    (hR : 0 < R) (hρ : 0 ≤ ρ) (hm0 : ∀ x ∈ s, 0 ≤ m x)
    (hmR : ∀ x ∈ s, m x ≤ R)
    (hE : ρ * R * (∑ x ∈ s, m x) ≤ ∑ x ∈ s, m x ^ 2) :
    (ρ / 2) * (∑ x ∈ s, m x) ≤ ∑ x ∈ s with ρ * R / 2 ≤ m x, m x ∧
      (ρ * R / 2) * ((s.filter (fun x => ρ * R / 2 ≤ m x)).card : ℝ) ≤
        ∑ x ∈ s, m x := by
  classical
  let H := s.filter (fun x => ρ * R / 2 ≤ m x)
  have hT : 0 ≤ ρ * R / 2 := by positivity
  have hpoint (x : ι) (hx : x ∈ s) :
      m x ^ 2 ≤ (ρ * R / 2) * m x + R * (if ρ * R / 2 ≤ m x then m x else 0) := by
    by_cases h : ρ * R / 2 ≤ m x
    · rw [ite_eq_left h]
      nlinarith [mul_nonneg hT (hm0 x hx), mul_nonneg (sub_nonneg.mpr (hmR x hx)) (hm0 x hx)]
    · rw [ite_eq_right h]
      nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_lt (lt_of_not_ge h))) (hm0 x hx)]
  have hsum : (∑ x ∈ s, m x ^ 2) ≤
      (ρ * R / 2) * (∑ x ∈ s, m x) + R * (∑ x ∈ H, m x) := by
    calc
      _ ≤ ∑ x ∈ s, ((ρ * R / 2) * m x + R *
          (if ρ * R / 2 ≤ m x then m x else 0)) := sum_le_sum hpoint
      _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_filter]
  constructor
  · apply (mul_le_mul_iff_left₀ hR).mp
    change (ρ / 2 * ∑ x ∈ s, m x) * R ≤ (∑ x ∈ H, m x) * R
    nlinarith
  · calc
      _ = ∑ _x ∈ H, ρ * R / 2 := by simp [H]; ring
      _ ≤ ∑ x ∈ H, m x := sum_le_sum (fun x hx => (mem_filter.mp hx).2)
      _ ≤ ∑ x ∈ s, m x := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun x hx _ => hm0 x hx)

/-- The sum of all representation multiplicities counts the product set. -/
theorem sum_addConvolution (A B : Finset ℤ) :
    (∑ z ∈ A + B, (A.addConvolution B z : ℝ)) = (A.card : ℝ) * B.card := by
  have hfilter : (A.product B).filter (fun p => p.1 + p.2 ∈ A + B) = A.product B := by
    apply filter_eq_self.mpr
    intro p hp
    exact add_mem_add (mem_product.mp hp).1 (mem_product.mp hp).2
  have hN := sum_card_fiberwise_eq_card_filter (A.product B) (A + B)
    (fun p : ℤ × ℤ => p.1 + p.2)
  rw [hfilter] at hN
  change (∑ z ∈ A + B, (((A.product B).filter (fun p => p.1 + p.2 = z)).card : ℝ)) = _
  rw [← Nat.cast_sum, hN]
  exact_mod_cast Finset.card_product A B

/-- Energy supplies a dense graph whose restricted sumset is small. -/
theorem popular_sumset_graph (A B : Finset ℤ) (hB : B.Nonempty) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hE : ρ * A.card * (B.card : ℝ) ^ 2 ≤ (A.addEnergy B : ℝ)) :
    ∃ S : Finset ℤ, S ⊆ A + B ∧
      (ρ / 2) * A.card * B.card ≤
        (((A.product B).filter (fun p => p.1 + p.2 ∈ S)).card : ℝ) ∧
      (ρ * B.card / 2) * S.card ≤ (A.card : ℝ) * B.card := by
  classical
  let m : ℤ → ℝ := fun z => A.addConvolution B z
  have hBpos : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  have hmass : (∑ z ∈ A + B, m z) = (A.card : ℝ) * B.card := sum_addConvolution A B
  have henergy : (A.addEnergy B : ℝ) = ∑ z ∈ A + B, m z ^ 2 := by
    dsimp only [m, Finset.addConvolution]
    exact_mod_cast addEnergy_eq_sum_sq' A B
  have henergy' : ρ * B.card * (∑ z ∈ A + B, m z) ≤ ∑ z ∈ A + B, m z ^ 2 := by
    rw [← henergy, hmass]
    nlinarith [hE]
  obtain ⟨hretain, hsize⟩ := popular_fiber_estimates (A + B) m B.card ρ hBpos hρ
    (fun z _ => by positivity)
    (fun z _ => by dsimp only [m]; exact_mod_cast (addConvolution_le_card_right (A := A) (B := B) (x := z)))
    henergy'
  let S := (A + B).filter (fun z => ρ * B.card / 2 ≤ m z)
  refine ⟨S, filter_subset _ _, ?_, ?_⟩
  · have hN := sum_card_fiberwise_eq_card_filter (A.product B) S
      (fun p : ℤ × ℤ => p.1 + p.2)
    have hNreal : (∑ z ∈ S, m z) =
        (((A.product B).filter (fun p => p.1 + p.2 ∈ S)).card : ℝ) := by
      dsimp only [m, Finset.addConvolution]
      exact_mod_cast hN
    change ρ / 2 * (∑ z ∈ A + B, m z) ≤ ∑ z ∈ S, m z at hretain
    rw [hmass, hNreal] at hretain
    simpa only [mul_assoc] using hretain
  · change (ρ * B.card / 2) * S.card ≤ ∑ z ∈ A + B, m z at hsize
    rw [hmass] at hsize
    exact hsize

/-- A graph formulation with the asymmetric sumset normalization retained exactly. -/
theorem dense_graph_of_energy (A B : Finset ℤ) (hA : A.Nonempty) (hB : B.Nonempty)
    (ρ : ℝ) (hρ : 0 < ρ)
    (hE : ρ * A.card * (B.card : ℝ) ^ 2 ≤ (A.addEnergy B : ℝ)) :
    ∃ G : Finset (ℤ × ℤ), G ⊆ A.product B ∧ G.Nonempty ∧
      (ρ / 2) * A.card * B.card ≤ (G.card : ℝ) ∧
      (ρ / 2) * ((G.image (fun p => p.1 + p.2)).card : ℝ) ≤ A.card := by
  classical
  obtain ⟨S, hS, hret, hsize⟩ := popular_sumset_graph A B hB ρ hρ.le hE
  let G := (A.product B).filter (fun p => p.1 + p.2 ∈ S)
  have hG : G ⊆ A.product B := filter_subset _ _
  have hApos : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hBpos : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  have hGpos : (0 : ℝ) < G.card := lt_of_lt_of_le (by positivity) hret
  have hGnon : G.Nonempty := card_pos.mp (by exact_mod_cast hGpos)
  have hSsize : (ρ / 2) * S.card ≤ (A.card : ℝ) := by
    apply (mul_le_mul_iff_left₀ hBpos).mp
    nlinarith [hsize]
  have hGsum : G.image (fun p => p.1 + p.2) ⊆ S := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
    exact (mem_filter.mp hp).2
  refine ⟨G, hG, hGnon, hret, ?_⟩
  apply le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hSsize
  exact_mod_cast card_le_card hGsum

/-- Absorb the factor two in the popular-graph estimates into an exponential loss. -/
theorem dense_graph_of_energy_pow (A B : Finset ℤ) (hA : A.Nonempty) (hB : B.Nonempty)
    (L : ℝ) (hL : 1 ≤ L)
    (hE : (2 : ℝ) ^ (-L) * A.card * (B.card : ℝ) ^ 2 ≤ (A.addEnergy B : ℝ)) :
    ∃ G : Finset (ℤ × ℤ), G ⊆ A.product B ∧ G.Nonempty ∧
      (2 : ℝ) ^ (-(2 * L)) * A.card * B.card ≤ (G.card : ℝ) ∧
      ((G.image (fun p => p.1 + p.2)).card : ℝ) ≤ (2 : ℝ) ^ (2 * L) * A.card := by
  obtain ⟨G, hG, hGnon, hret, hsum⟩ := dense_graph_of_energy A B hA hB
    ((2 : ℝ) ^ (-L)) (by positivity) hE
  have hp : (2 : ℝ) ^ (-(2 * L)) ≤ (2 : ℝ) ^ (-L) / 2 := by
    calc
      _ ≤ (2 : ℝ) ^ (-L - 1) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = _ := by rw [Real.rpow_sub (by norm_num), Real.rpow_one]
  refine ⟨G, hG, hGnon, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hp (by positivity)) (by positivity)).trans hret
  · have hs : (2 : ℝ) ^ (-(2 * L)) *
        ((G.image (fun p => p.1 + p.2)).card : ℝ) ≤ A.card :=
      (mul_le_mul_of_nonneg_right hp (by positivity)).trans hsum
    rw [Real.rpow_neg (by norm_num), inv_mul_eq_div] at hs
    have ht := (div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) (2 * L))).mp hs
    simpa only [mul_comm] using ht

end Submission.Lib.BR3IntegerEnergy
