import Submission.Obl.br3_high_low_gram_decay
import Submission.Obl.br3_high_low_box_duality
import Submission.Obl.br3_discrete_high_low.WeightedGram

namespace Submission.Obl.br3_discrete_high_low

open MeasureTheory
open scoped BigOperators

noncomputable def highPass (ρ K : ℝ) (l : Plane) (y : ℝ × ℝ) : ℝ :=
  (Set.Icc (-(2 * ρ)) (2 * ρ)).indicator (fun _ : ℝ => (1 : ℝ))
      (y.2 - l 0 * y.1 - l 1) -
    (2 * ρ / (K * ρ - ρ / 2)) *
      (Set.Icc (-(K * ρ - ρ / 2)) (K * ρ - ρ / 2)).indicator (fun _ : ℝ => (1 : ℝ))
        (y.2 - l 0 * y.1 - l 1)

noncomputable def countAt (r : ℝ) (P L : Finset Plane) : ℝ :=
  ∑ p ∈ P, ((L.filter (fun l => |p 1 - l 0 * p 0 - l 1| ≤ r)).card : ℝ)

theorem countAt_nonneg (r : ℝ) (P L : Finset Plane) : 0 ≤ countAt r P L := by
  exact Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)

theorem countAt_mono {r R : ℝ} (h : r ≤ R) (P L : Finset Plane) :
    countAt r P L ≤ countAt R P L := by
  classical
  apply Finset.sum_le_sum
  intro p hp
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro l hl
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hl).1,
    (Finset.mem_filter.mp hl).2.trans h⟩

/-- The only remaining algebra after the two analytic inputs and Gram summation. -/
theorem deficit_bound {A ρ K p l f g : ℝ} (hA : 1 ≤ A) (hρ : 0 < ρ)
    (hK : 2 ≤ K) (hp : 0 ≤ p) (hl : 0 ≤ l) (hg : 0 ≤ g)
    (hdef : (max (f - (4 / K) * g) 0) ^ 2 ≤ 3200 * A * K ^ 3 * (p * l / ρ)) :
    f ≤ (3200 * (A + 1)) * K ^ 2 * Real.sqrt (p * l / ρ) +
      ((3200 * (A + 1)) / K) * g := by
  have hq : 0 ≤ p * l / ρ := by positivity
  have hC : 0 ≤ 3200 * (A + 1) := by positivity
  have hKpos : 0 ≤ K := by linarith
  have hcoeff : 3200 * A ≤ (3200 * (A + 1)) ^ 2 := by
    nlinarith [sq_nonneg A]
  have hKpow : K ^ 3 ≤ (K ^ 2) ^ 2 := by
    have hh := mul_le_mul_of_nonneg_left (show K ≤ K ^ 2 by nlinarith) (sq_nonneg K)
    nlinarith
  have hsq : (max (f - (4 / K) * g) 0) ^ 2 ≤
      ((3200 * (A + 1)) * K ^ 2 * Real.sqrt (p * l / ρ)) ^ 2 := by
    calc
      _ ≤ 3200 * A * K ^ 3 * (p * l / ρ) := hdef
      _ ≤ ((3200 * (A + 1)) ^ 2 * (K ^ 2) ^ 2) * (p * l / ρ) := by
        apply mul_le_mul_of_nonneg_right _ hq
        exact mul_le_mul hcoeff hKpow (by positivity) (sq_nonneg _)
      _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt hq]; ring
  have hmax : max (f - (4 / K) * g) 0 ≤
      (3200 * (A + 1)) * K ^ 2 * Real.sqrt (p * l / ρ) :=
    (sq_le_sq₀ (le_max_right _ _) (by positivity)).mp hsq
  have hlow : (4 / K) * g ≤ ((3200 * (A + 1)) / K) * g := by
    apply mul_le_mul_of_nonneg_right _ hg
    apply div_le_div_of_nonneg_right _ (by linarith : 0 ≤ K)
    linarith
  have hd := le_max_left (f - (4 / K) * g) 0
  linarith

end Submission.Obl.br3_discrete_high_low

namespace Submission

open Obl.br3_discrete_high_low

/-- Absolute finite high-low bound, assembled from cancellation and point-box duality. -/
theorem br3_discrete_high_low :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ρ K : ℝ, 0 < ρ → 2 ≤ K → K * ρ ≤ 1 →
      ∀ P L : Finset (EuclideanSpace ℝ (Fin 2)),
      (∀ S ∈ ({P, L} : Finset (Finset (EuclideanSpace ℝ (Fin 2)))),
        (∀ x ∈ S, |x 0| ≤ 1 ∧ |x 1| ≤ 1) ∧
        (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ρ ≤ dist x y)) →
      (P.sum fun x => ((L.filter (fun l => |x 1 - l 0 * x 0 - l 1| ≤ ρ)).card : ℝ)) ≤
        C * K ^ 2 * Real.sqrt ((P.card : ℝ) * L.card / ρ) +
          C / K * (P.sum fun x =>
            ((L.filter (fun l => |x 1 - l 0 * x 0 - l 1| ≤ K * ρ)).card : ℝ)) := by
  classical
  obtain ⟨χ, A, hA, hχc, hχpos, hχone, hχzero, hgram⟩ := br3_high_low_gram_decay
  refine ⟨3200 * (A + 1), by linarith, ?_⟩
  intro ρ K hρ hK hKρ P L hPL
  change countAt ρ P L ≤ 3200 * (A + 1) * K ^ 2 *
    Real.sqrt ((P.card : ℝ) * L.card / ρ) +
      (3200 * (A + 1) / K) * countAt (K * ρ) P L
  have hρK : ρ ≤ K * ρ := le_mul_of_one_le_left hρ.le (by linarith)
  by_cases hK4 : 4 ≤ K
  · obtain ⟨hPbox, hPsep⟩ := hPL P (by simp)
    obtain ⟨hLbox, hLsep⟩ := hPL L (by simp)
    have hpair := hgram ρ K hρ hK4 hKρ (highPass ρ K) (fun _ _ => rfl)
    have henergy := weighted_energy_le hρ (by linarith : 1 ≤ K) (by linarith : 0 ≤ A)
      χ L hLsep (highPass ρ K)
      (fun l hl l' hl' => (hpair l l' (hLbox l hl) (hLbox l' hl')).1)
      (fun l hl l' hl' => (hpair l l' (hLbox l hl) (hLbox l' hl')).2)
    have hbox := br3_high_low_box_duality χ hχc hχpos hχone hχzero
      ρ K hρ hK4 hKρ P L hPbox hPsep hLbox (highPass ρ K) (fun _ _ => rfl)
    change (max (countAt ρ P L - (4 / K) * countAt (K * ρ) P L) 0) ^ 2 ≤
      (4 / ρ ^ 2) * (P.card : ℝ) *
        (∫ y : ℝ × ℝ, χ y.1 * (L.sum (fun l => highPass ρ K l y)) ^ 2) at hbox
    have hdef : (max (countAt ρ P L - (4 / K) * countAt (K * ρ) P L) 0) ^ 2 ≤
        3200 * A * K ^ 3 * ((P.card : ℝ) * L.card / ρ) := by
      calc
        _ ≤ _ := hbox
        _ ≤ (4 / ρ ^ 2) * (P.card : ℝ) * (800 * A * K ^ 3 * ρ * (L.card : ℝ)) :=
          mul_le_mul_of_nonneg_left henergy (by positivity)
        _ = _ := by field_simp; ring
    exact deficit_bound hA hρ hK (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (countAt_nonneg _ _ _) hdef
  · have hC : K ≤ 3200 * (A + 1) := by linarith
    have hcoef : 1 ≤ (3200 * (A + 1)) / K :=
      (le_div_iff₀ (by linarith : 0 < K)).mpr (by simpa using hC)
    calc
      _ ≤ countAt (K * ρ) P L := countAt_mono hρK P L
      _ ≤ ((3200 * (A + 1)) / K) * countAt (K * ρ) P L :=
        le_mul_of_one_le_left (countAt_nonneg _ _ _) hcoef
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

end Submission
