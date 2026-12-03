import Submission.Obl.br3_critical_sparse_of_kt.Coarsening
import Submission.Obl.br3_discrete_high_low.Packing

namespace Submission.Obl.br3_critical_sparse_of_kt

open Finset
open scoped BigOperators

theorem cell_ball_card (N k : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (S : Finset Plane) (z : Plane) :
    (((S.filter (fun x => dist x z ≤ B * scale N k)).image (cell N k)).card : ℝ) ≤
      (2 * B + 2) ^ 2 := by
  classical
  let a : Fin 2 → ℝ := fun i => (2 : ℝ) ^ (N * k) * (z i - B * scale N k)
  let b : Fin 2 → ℝ := fun i => (2 : ℝ) ^ (N * k) * (z i + B * scale N k)
  let C := Fintype.piFinset (fun i : Fin 2 => Icc ⌊a i⌋ ⌊b i⌋)
  have hab (i : Fin 2) : a i ≤ b i := by
    dsimp [a, b]
    gcongr
    have hh : 0 ≤ B * scale N k := mul_nonneg hB (scale_pos N k).le
    linarith
  have hsub : (S.filter (fun x => dist x z ≤ B * scale N k)).image (cell N k) ⊆ C := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hc
    have hd := (mem_filter.mp hx).2
    apply Fintype.mem_piFinset.mpr
    intro i
    have hi := abs_le.mp ((Submission.Obl.br3_discrete_high_low.coordinate_dist_le x z i).trans hd)
    refine mem_Icc.mpr ⟨Int.floor_mono ?_, Int.floor_mono ?_⟩
    · change (2 : ℝ) ^ (N * k) * (z i - B * scale N k) ≤
        (2 : ℝ) ^ (N * k) * x i
      gcongr
      linarith [hi.1]
    · change (2 : ℝ) ^ (N * k) * x i ≤
        (2 : ℝ) ^ (N * k) * (z i + B * scale N k)
      gcongr
      linarith [hi.2]
  have hcoord (i : Fin 2) : ((Icc ⌊a i⌋ ⌊b i⌋).card : ℝ) ≤ 2 * B + 2 := by
    have hh := Submission.Obl.br3_discrete_high_low.cast_card_Icc_floor_le (hab i)
    have he : b i - a i + 2 = 2 * B + 2 := by
      dsimp [a, b, scale]
      field_simp
      ring
    simpa only [he] using hh
  calc
    _ ≤ (C.card : ℝ) := Nat.cast_le.mpr (card_le_card hsub)
    _ = ((Icc ⌊a 0⌋ ⌊b 0⌋).card : ℝ) * (Icc ⌊a 1⌋ ⌊b 1⌋).card := by
      simp only [C, Fintype.card_piFinset, Fin.prod_univ_two, Nat.cast_mul]
    _ ≤ (2 * B + 2) * (2 * B + 2) :=
      mul_le_mul (hcoord 0) (hcoord 1) (Nat.cast_nonneg _) (by positivity)
    _ = _ := by ring

theorem Fine.ball_card {N n : ℕ} {S : Finset Plane} (h : Fine N n S)
    (B : ℝ) (hB : 0 ≤ B) (z : Plane) :
    ((S.filter (fun x => dist x z ≤ B * scale N n)).card : ℝ) ≤ (2 * B + 2) ^ 2 := by
  classical
  have hi : Set.InjOn (cell N n)
      (↑(S.filter (fun x => dist x z ≤ B * scale N n)) : Set Plane) :=
    h.mono (filter_subset _ _)
  simpa only [card_image_of_injOn hi] using cell_ball_card N n B hB S z

theorem Uniform.ball_card {N n k : ℕ} {S : Finset Plane} (hS : S.Nonempty)
    (h : Uniform N n S) (hk : k ≤ n) (B : ℝ) (hB : 0 ≤ B) (z : Plane) :
    ((S.filter (fun x => dist x z ≤ B * scale N k)).card : ℝ) ≤
      (2 * B + 2) ^ 2 * (S.card : ℝ) / (S.image (roundPoint N k)).card := by
  classical
  obtain ⟨M, hM, hm, _, hcard⟩ := uniform_mass hS h hk
  have hN : 0 < ((S.image (roundPoint N k)).card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr (hS.image _))
  have hpre := card_filter_le_image_mul S (cell N k)
    (fun x => dist x z ≤ B * scale N k) M (fun y hy => (hm y hy).le)
  have hcount :
      ((S.filter (fun x => dist x z ≤ B * scale N k)).card : ℝ) ≤
        (2 * B + 2) ^ 2 * M := by
    exact (Nat.cast_le.mpr hpre).trans (by
      push_cast
      exact mul_le_mul_of_nonneg_right (cell_ball_card N k B hB S z) (Nat.cast_nonneg M))
  have hcard' : (S.card : ℝ) = (S.image (roundPoint N k)).card * (M : ℝ) := by
    exact_mod_cast hcard
  calc
    _ ≤ (2 * B + 2) ^ 2 * M := hcount
    _ = _ := by rw [hcard']; field_simp

end Submission.Obl.br3_critical_sparse_of_kt
