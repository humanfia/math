import Mathlib
import Submission.Obl.br3_weighted_projection_of_ren_wang.Aggregation
import Submission.Obl.br3_weighted_projection_of_ren_wang.Regularization
import Submission.Obl.br3_weighted_projection_of_ren_wang.Scales

namespace Submission.Obl.br3_weighted_projection_of_ren_wang

open Finset

theorem weighted_graph_separation :
    ∀ d s ε : ℝ, 0 < d → d ≤ 2 → 0 < s → s ≤ 1 → 0 < ε →
    ∃ η ρ₀ : ℝ, 0 < η ∧ 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ →
    ∀ (X : Finset Plane) (μ : Plane → ℝ) (B : Finset ℕ) (ν a : ℕ → ℝ)
      (G : Finset (Plane × ℕ)),
      (∀ x ∈ X, 0 ≤ μ x ∧ |x 0| ≤ 1 ∧ |x 1| ≤ 1) → (∑ x ∈ X, μ x) = 1 →
      (∀ b ∈ B, 0 ≤ ν b ∧ |a b| ≤ 1) → (∑ b ∈ B, ν b) = 1 →
      (∀ z r, ρ ≤ r → r ≤ 1 →
        ∑ x ∈ X.filter (fun x => dist x z ≤ r), μ x ≤ ρ ^ (-η) * r ^ d) →
      (∀ t r, ρ ≤ r → r ≤ 1 →
        ∑ b ∈ B.filter (fun b => |a b - t| ≤ r), ν b ≤ ρ ^ (-η) * r ^ s) →
      ρ ^ η ≤ ∑ p ∈ G.filter (fun p => p.1 ∈ X ∧ p.2 ∈ B), μ p.1 * ν p.2 →
      ∃ (P : Finset Plane) (C : Finset ℕ), P ⊆ X ∧ C ⊆ B ∧ P.Nonempty ∧ C.Nonempty ∧
      (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) ∧
      (∀ b ∈ C, ∀ b' ∈ C, b ≠ b' → ρ ≤ |a b - a b'|) ∧
      (∀ z r, ρ ≤ r → r ≤ 1 →
        ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ ρ ^ (-ε) * r ^ d * P.card) ∧
      (∀ t r, ρ ≤ r → r ≤ 1 →
        ((C.filter (fun b => |a b - t| ≤ r)).card : ℝ) ≤ ρ ^ (-ε) * r ^ s * C.card) ∧
      ρ ^ ε * (P.card : ℝ) * C.card ≤ ((G.filter (fun p => p.1 ∈ P ∧ p.2 ∈ C)).card : ℝ) := by
  classical
  intro d s ε hd hd2 hs hs1 hε
  let η := min 1 (ε / 10)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηε : η ≤ ε / 10 := min_le_right _ _
  have hgap : 0 < ε - 3 * η := by linarith
  let N : ℕ := ⌈4 / η⌉₊
  have hN : 0 < N := Nat.ceil_pos.mpr (by positivity)
  have hηN : 4 ≤ η * (N : ℝ) := by
    have hh : 4 / η ≤ (N : ℝ) := Nat.le_ceil _
    have hh' := (div_le_iff₀ hη).mp hh
    nlinarith only [hh']
  let A : ℝ := 16 * (N : ℝ) ^ 2
  have hA : 0 < A := by dsimp [A]; positivity
  obtain ⟨ρ₂, hρ₂, hsmall⟩ := exists_small_power hgap (by positivity : 0 < 9 * A)
  refine ⟨η, min (1 / 320) ρ₂, hη, lt_min (by norm_num) hρ₂, ?_⟩
  intro ρ hρ hρsmall X μ B ν a G hX hμ hB hν hFX hFB hG
  have hρ320 : ρ ≤ 1 / 320 := (hρsmall.trans_le (min_le_left _ _)).le
  have hρ1 : ρ ≤ 1 := by linarith
  have hρlt1 : ρ < 1 := by linarith
  have hpowsmall : 9 * A * ρ ^ (ε - 3 * η) ≤ 1 :=
    hsmall ρ hρ (hρsmall.trans_le (min_le_right _ _))
  let R := fun x b => (x, b) ∈ G
  have hG' : ρ ^ η ≤ edgeMass X B μ ν R := by
    rw [edgeMass_of_graph]
    exact hG
  obtain ⟨P₀, B₀, w, u, hP₀X, hB₀B, hw, hw1, hu, hu1, hPsep, hBsep,
      hPcard, hBcard, hFw, hFu, hmass⟩ :=
    aggregate_graph hρ hρ1 hη.le hd.le hd2 hs.le (by linarith) X μ B ν a R
      hX hμ hB hν hFX hFB hG'
  let v := ρ ^ η
  let β := v / A
  have hv : 0 < v := Real.rpow_pos_of_pos hρ _
  have hv1 : v < 1 := Real.rpow_lt_one hρ.le hρlt1 hη
  have hβ : 0 < β := div_pos hv hA
  have hbudget : β * (N : ℝ) ^ 2 + v ^ N * ((P₀.card : ℝ) + B₀.card) ≤
      edgeMass P₀ B₀ w u R := by
    exact (regularization_budget hρ hρ320 hη hη1 hN hηN
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) hPcard hBcard).trans hmass
  obtain ⟨U, Q, V, m, E, w₀, u₀, hUP₀, hQU, hVB₀, hQnon, hVnon,
      hw₀, hu₀, hUw, hVu, hmassUV, hβw, hβu, hdensity, hQcard, hm, hE⟩ :=
    regularize_graph P₀ B₀ w u R hv hv1 hβ hN hw hu hw1 hu1 hbudget
  have hUX : U ⊆ X := hUP₀.trans hP₀X
  have hVB : V ⊆ B := hVB₀.trans hB₀B
  have hUnon : U.Nonempty := hQnon.mono hQU
  have hv3 : ρ ^ (3 * η) = v ^ 3 := by
    rw [show 3 * η = η * 3 by ring, Real.rpow_mul hρ.le]
    norm_num [v]
  have hdiff : ρ ^ (ε - 3 * η) = ρ ^ ε / v ^ 3 := by
    rw [Real.rpow_sub hρ, hv3]
  have hsmall' : 9 * A * ρ ^ ε ≤ v ^ 3 := by
    rw [hdiff, ← mul_div_assoc] at hpowsmall
    exact (div_le_one (pow_pos hv 3)).mp hpowsmall
  have hneg : ρ ^ (-η) = v⁻¹ := Real.rpow_neg hρ.le _
  have hnegε : ρ ^ (-ε) = (ρ ^ ε)⁻¹ := Real.rpow_neg hρ.le _
  have hcoefficient : 9 * ρ ^ (-η) / (v * β) ≤ ρ ^ (-ε) := by
    have heq : 9 * ρ ^ (-η) / (v * β) = 9 * A / v ^ 3 := by
      rw [hneg]
      dsimp [β]
      field_simp
    rw [heq, hnegε, ← one_div]
    exact (div_le_div_iff₀ (pow_pos hv 3) (Real.rpow_pos_of_pos hρ ε)).mpr (by simpa using hsmall')
  have hdensity_coeff : ρ ^ ε ≤ β * v ^ 2 := by
    have hAε : A * ρ ^ ε ≤ v ^ 3 := by
      have hp : 0 ≤ A * ρ ^ ε := by positivity
      nlinarith only [hsmall', hp]
    calc
      ρ ^ ε ≤ v ^ 3 / A := (le_div_iff₀ hA).mpr (by simpa only [mul_comm] using hAε)
      _ = β * v ^ 2 := by dsimp [β]; ring
  refine ⟨U, V, hUX, hVB, hUnon, hVnon, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun x hx y hy hxy => hPsep x (hUP₀ hx) y (hUP₀ hy) hxy
  · exact fun b hb b' hb' hbb' => hBsep b (hVB₀ hb) b' (hVB₀ hb') hbb'
  · intro z r hr hr1
    have hr0 : 0 ≤ r := hρ.le.trans hr
    have hbound : ∑ x ∈ U.filter (fun x => dist x z ≤ r), w x ≤
        9 * ρ ^ (-η) * r ^ d := by
      exact (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hUP₀)
        (fun x hx _ => hw x (mem_filter.mp hx).1)).trans (hFw z r hr)
    have hnorm : v * β ≤ (v * w₀) * U.card := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hβw hv.le
    have hc := count_le_of_weight_lower U (U.filter (fun x => dist x z ≤ r)) w
      (by positivity : 0 < v * w₀) (by positivity : 0 < v * β)
      (by positivity : 0 ≤ 9 * ρ ^ (-η) * r ^ d)
      (filter_subset _ _) (fun x hx => (hUw x hx).1) hnorm hbound
    calc
      _ ≤ (9 * ρ ^ (-η) * r ^ d / (v * β)) * U.card := hc
      _ = (9 * ρ ^ (-η) / (v * β)) * r ^ d * U.card := by ring
      _ ≤ ρ ^ (-ε) * r ^ d * U.card := by gcongr
  · intro t r hr hr1
    have hr0 : 0 ≤ r := hρ.le.trans hr
    have hbound : ∑ b ∈ V.filter (fun b => |a b - t| ≤ r), u b ≤
        9 * ρ ^ (-η) * r ^ s := by
      exact (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hVB₀)
        (fun b hb _ => hu b (mem_filter.mp hb).1)).trans (hFu t r hr)
    have hnorm : v * β ≤ (v * u₀) * V.card := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hβu hv.le
    have hc := count_le_of_weight_lower V (V.filter (fun b => |a b - t| ≤ r)) u
      (by positivity : 0 < v * u₀) (by positivity : 0 < v * β)
      (by positivity : 0 ≤ 9 * ρ ^ (-η) * r ^ s)
      (filter_subset _ _) (fun b hb => (hVu b hb).1) hnorm hbound
    calc
      _ ≤ (9 * ρ ^ (-η) * r ^ s / (v * β)) * V.card := hc
      _ = (9 * ρ ^ (-η) / (v * β)) * r ^ s * V.card := by ring
      _ ≤ ρ ^ (-ε) * r ^ s * V.card := by gcongr
  · have hcard : (∑ x ∈ U, ((V.filter (R x)).card : ℝ)) =
        ((G.filter (fun p => p.1 ∈ U ∧ p.2 ∈ V)).card : ℝ) := by
      calc
        _ = edgeMass U V (fun _ => 1) (fun _ => 1) R := by
          rw [edgeMass_eq]
          apply sum_congr rfl
          intro x hx
          simp only [mul_one]
          rw [← sum_filter]
          simp
        _ = _ := by rw [edgeMass_of_graph]; simp
    exact ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdensity_coeff
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)).trans hdensity).trans_eq hcard

end Submission.Obl.br3_weighted_projection_of_ren_wang
