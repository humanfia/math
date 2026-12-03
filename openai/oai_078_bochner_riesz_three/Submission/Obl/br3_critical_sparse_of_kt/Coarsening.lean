import Submission.Obl.br3_critical_sparse_of_kt.Grid
import Submission.Obl.br3_critical_sparse_of_kt.Finite

namespace Submission.Obl.br3_critical_sparse_of_kt

open Finset
open scoped BigOperators

theorem uniform_mass {N n k : ℕ} {S : Finset Plane} (hS : S.Nonempty)
    (hu : Uniform N n S) (hk : k ≤ n) :
    ∃ M : ℕ, 0 < M ∧
      (∀ y ∈ S.image (cell N k), (S.filter (fun x => cell N k x = y)).card = M) ∧
      (∀ y ∈ S.image (roundPoint N k),
        (S.filter (fun x => roundPoint N k x = y)).card = M) ∧
      S.card = (S.image (roundPoint N k)).card * M := by
  classical
  obtain ⟨a, ha⟩ := hS
  let M := (S.filter (fun x => cell N k x = cell N k a)).card
  have hM : 0 < M := card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, rfl⟩⟩
  have hc : ∀ y ∈ S.image (cell N k),
      (S.filter (fun x => cell N k x = y)).card = M := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact hu k hk x hx a ha
  have hr : ∀ y ∈ S.image (roundPoint N k),
      (S.filter (fun x => roundPoint N k x = y)).card = M := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    simpa only [roundPoint_eq_iff] using hc (cell N k x) (mem_image_of_mem _ hx)
  exact ⟨M, hM, hc, hr, image_card_mul S (roundPoint N k) M hr⟩

theorem uniform_round_image {N n l : ℕ} {S : Finset Plane}
    (hu : Uniform N n S) (hl : l ≤ n) :
    Uniform N l (S.image (roundPoint N l)) := by
  classical
  intro k hk a ha b hb
  obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
  obtain ⟨M, hM, _, hm, _⟩ := uniform_mass ⟨x, hx⟩ hu hl
  have hcount (z : Plane) :
      (S.filter (fun t => cell N k t = cell N k z)).card =
        ((S.image (roundPoint N l)).filter
          (fun t => cell N k t = cell N k z)).card * M := by
    simpa only [cell_roundPoint N k l hk] using
      filter_image_card_mul S (roundPoint N l)
        (fun t => cell N k t = cell N k z) M hm
  rw [cell_roundPoint N k l hk, cell_roundPoint N k l hk]
  apply Nat.eq_of_mul_eq_mul_right hM
  rw [← hcount x, ← hcount y]
  exact hu k (hk.trans hl) x hx y hy

theorem counts_round_image {N n k : ℕ} {t H : ℝ} {S : Finset Plane}
    (hS : S.Nonempty) (hu : Uniform N n S) (hk : k ≤ n)
    (ht : 0 ≤ t) (ht2 : t ≤ 2) (hH : 0 ≤ H)
    (hc : Counts (scale N n) t H S) :
    Counts (scale N k) t (9 * H) (S.image (roundPoint N k)) := by
  classical
  obtain ⟨M, hM, _, hm, hcard⟩ := uniform_mass hS hu hk
  intro z r hRr
  have hr : 0 < r := (scale_pos N k).trans_le hRr
  have hδr : scale N n ≤ 3 * r := by
    have := scale_antitone N hk
    linarith
  have hpre : S.filter (fun x => dist (roundPoint N k x) z ≤ r) ⊆
      S.filter (fun x => dist x z ≤ 3 * r) := by
    intro x hx
    obtain ⟨hx, hd⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hx, ?_⟩
    have hh := dist_triangle x (roundPoint N k x) z
    have hc := roundPoint_dist N k x
    linarith
  have hprecard := filter_image_card_mul S (roundPoint N k)
    (fun x => dist x z ≤ r) M hm
  have hbound :
      (((S.image (roundPoint N k)).filter (fun x => dist x z ≤ r)).card : ℝ) * M ≤
        H * (3 * r) ^ t * S.card := by
    rw [← Nat.cast_mul, ← hprecard]
    exact (Nat.cast_le.mpr (card_le_card hpre)).trans (hc z (3 * r) hδr)
  have hthree : (3 : ℝ) ^ t ≤ 9 := by
    calc
      _ ≤ (3 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) ht2
      _ = 9 := by norm_num
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hr.le] at hbound
  have hB := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hthree hH) (by positivity : 0 ≤ r ^ t * (S.card : ℝ))
  have hfinal :
      (((S.image (roundPoint N k)).filter (fun x => dist x z ≤ r)).card : ℝ) * M ≤
        (9 * H) * r ^ t * ((S.image (roundPoint N k)).card : ℝ) * M := by
    have hcard' : (S.card : ℝ) = (S.image (roundPoint N k)).card * (M : ℝ) := by
      exact_mod_cast hcard
    calc
      _ ≤ H * ((3 : ℝ) ^ t * r ^ t) * (S.card : ℝ) := hbound
      _ ≤ (H * 9) * (r ^ t * (S.card : ℝ)) := by nlinarith only [hB]
      _ = _ := by rw [hcard']; ring
  exact (mul_le_mul_iff_left₀ (Nat.cast_pos.mpr hM)).mp hfinal

theorem card_cell_round_image (N k : ℕ) (S : Finset Plane) :
    (S.image (cell N k)).card = (S.image (roundPoint N k)).card := by
  classical
  have hf := fine_round_image N k S
  have he : (S.image (roundPoint N k)).image (cell N k) = S.image (cell N k) := by
    simp only [image_image, Function.comp_def, roundPoint_cell]
  rw [← he]
  exact card_image_iff.mpr hf

end Submission.Obl.br3_critical_sparse_of_kt
