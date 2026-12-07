import Submission.Port.RealIrreducible
import Submission.Obl.localized_attachment_neutral_data.WideNeutralCertificate
import Submission.Seed.Mandelbar.CW

-- v4.36 port: noncomputable section
noncomputable section


open Submission.Seed.Mandelbar

namespace Submission.Obl.localized_attachment_neutral_data
namespace ExactIntervals

def Interval.ratSpan (a b d : ℤ) : Interval := ⟨(Interval.rat a d).lo, (Interval.rat b d).hi⟩

lemma Interval.mem_ratSpan {a b d : ℤ} {x : ℝ} (hd : 0 < d)
    (ha : (a : ℝ) / d ≤ x) (hb : x ≤ (b : ℝ) / d) :
    (Interval.ratSpan a b d).Mem x :=
  ⟨(Interval.mem_rat a hd).1.trans ha, hb.trans (Interval.mem_rat b hd).2⟩

def markedCoefficientCell (i j : Fin 8) : Rectangle :=
  ⟨.ratSpan (-23732 + 50 * (i : ℤ)) (-23682 + 50 * (i : ℤ)) 20000,
    .ratSpan (3376 + 50 * (j : ℤ)) (3426 + 50 * (j : ℤ)) 20000⟩

lemma exists_eighth_grid_cell {x : ℝ} (hx : |x| ≤ 1 / 100) :
    ∃ i : Fin 8, ((i : ℝ) - 4) / 400 ≤ x ∧ x ≤ ((i : ℝ) - 3) / 400 := by
  have hx' := abs_le.mp hx
  let n : ℕ := min ⌊400 * x + 4⌋₊ 7
  have hn : n < 8 := by dsimp [n]; omega
  refine ⟨⟨n, hn⟩, ?_, ?_⟩
  · have hf := Nat.floor_le (show 0 ≤ 400 * x + 4 by linarith [hx'.1])
    have hmin : (n : ℝ) ≤ ⌊400 * x + 4⌋₊ := by exact_mod_cast min_le_left _ _
    norm_num only [Fin.val_mk, Nat.cast_ofNat]
    linarith
  · rcases le_total ⌊400 * x + 4⌋₊ 7 with hf | hf
    · have hn' : n = ⌊400 * x + 4⌋₊ := min_eq_left hf
      have hf' := Nat.lt_floor_add_one (400 * x + 4)
      simp only [Fin.val_mk, hn']
      linarith
    · have hn' : n = 7 := min_eq_right hf
      simp only [Fin.val_mk, hn']
      norm_num
      linarith [hx'.2]

theorem exists_markedCoefficientCell {c : ℂ} (hc : ‖c - cW‖ ≤ 1 / 100) :
    ∃ i j : Fin 8, (markedCoefficientCell i j).Mem c := by
  have hre : |c.re - cW.re| ≤ 1 / 100 := by
    simpa only [Complex.sub_re] using (Complex.abs_re_le_norm (c - cW)).trans hc
  have him : |c.im - cW.im| ≤ 1 / 100 := by
    simpa only [Complex.sub_im] using (Complex.abs_im_le_norm (c - cW)).trans hc
  obtain ⟨i, hi1, hi2⟩ := exists_eighth_grid_cell hre
  obtain ⟨j, hj1, hj2⟩ := exists_eighth_grid_cell him
  refine ⟨i, j, ?_, ?_⟩
  · apply Interval.mem_ratSpan (by norm_num)
    · push_cast
      norm_num only [cW_re] at hi1
      linarith
    · push_cast
      norm_num only [cW_re] at hi2
      linarith
  · apply Interval.mem_ratSpan (by norm_num)
    · push_cast
      norm_num only [cW_im] at hj1
      linarith
    · push_cast
      norm_num only [cW_im] at hj2
      linarith

end ExactIntervals
end Submission.Obl.localized_attachment_neutral_data
