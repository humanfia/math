/- Adapted from: here:o161

Own o161/x0586 proofs, commits 5e7d0c8, d3c7ceb, 04eebc0, fe805bc, 1d8e738;
promoted from `Submission/Obl/br3_rw_saturated_small_slope_normalization/LocalCover.lean`.
-/

import Submission.Lib.BR3TwoSided.Repair

namespace Submission.Lib.BR3TwoSided

/-- Local covering counts use source balls around original witnesses. They
remain valid for arbitrary point subsets inside the selected source region. -/
theorem local_occupied_cells {ρ η d h R : ℝ} {P Q : Finset Plane} {z : Plane}
    (hρ : 0 < ρ) (hρh : ρ ≤ h) (hhR : h ≤ R) (hRh1 : R + h ≤ 1)
    (hP : P.Nonempty) (hU : Upper ρ η d P) (hL : Lower ρ η d P)
    (hQP : Q ⊆ P) (hQball : ∀ x ∈ Q, dist x z ≤ R) :
    ((Q.image (cells h)).card : ℝ) * (ρ ^ (2 * η) * h ^ d) ≤
      9 * (R + h) ^ d := by
  classical
  let B := Q.image (cells h)
  let rep := Submission.Lib.BR3TwoSided.Cells.cellRep Q h
  let A := B.image rep
  let S := P.filter (fun y => dist y z ≤ R + h)
  have hrep (c : ℤ × ℤ) (hc : c ∈ B) : rep c ∈ Q ∧ cells h (rep c) = c :=
    Submission.Lib.BR3TwoSided.Cells.cellRep_mem_image hc
  have hAQ : A ⊆ Q := by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
    exact (hrep c hc).1
  have hrepinj : Set.InjOn rep B := by
    intro c hc c' hc' heq
    rw [← (hrep c hc).2, ← (hrep c' hc').2, heq]
  have hAcard : A.card = B.card := Finset.card_image_of_injOn hrepinj
  have hinj : Set.InjOn (cells h) A := by
    intro x hx y hy heq
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hy
    rw [(hrep c hc).2, (hrep c' hc').2] at heq
    exact congrArg rep heq
  have hlocal (x : Plane) (hx : x ∈ A) :
      S.filter (fun y => dist y x ≤ h) = P.filter (fun y => dist y x ≤ h) := by
    ext y
    simp only [S, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hyP, _⟩, hyh⟩
      exact ⟨hyP, hyh⟩
    · rintro ⟨hyP, hyh⟩
      refine ⟨⟨hyP, ?_⟩, hyh⟩
      have ht := dist_triangle y x z
      have hxz := hQball x (hAQ hx)
      linarith
  have hcount := Finset.card_nsmul_le_card_nsmul
    (r := fun x y : Plane => dist y x ≤ h) (s := A) (t := S)
    (m := ρ ^ η * h ^ d * P.card) (n := (9 : ℝ)) (by
      intro x hx
      change ρ ^ η * h ^ d * P.card ≤
        ((S.filter (fun y => dist y x ≤ h)).card : ℝ)
      rw [hlocal x hx]
      exact hL x (hQP (hAQ hx)) h hρh (by linarith [hρ.trans_le hρh])) (by
      intro y hy
      have hc := Submission.Lib.BR3TwoSided.Cells.cells_of_ball_card
        (hρ.trans_le hρh) (A.filter (fun x => dist y x ≤ h)) y (by
          intro x hx
          simpa only [dist_comm] using (Finset.mem_filter.mp hx).2)
      have hf : Set.InjOn (cells h) (A.filter (fun x => dist y x ≤ h)) :=
        hinj.mono (Finset.filter_subset _ _)
      rw [Finset.card_image_of_injOn hf] at hc
      exact_mod_cast hc)
  have hc : (B.card : ℝ) * (ρ ^ η * h ^ d * P.card) ≤ (S.card : ℝ) * 9 := by
    simpa only [nsmul_eq_mul, hAcard] using hcount
  have hScard : (S.card : ℝ) ≤ ρ ^ (-η) * (R + h) ^ d * P.card :=
    hU z (R + h) (by linarith [hρ.trans_le hρh]) hRh1
  have hPpos : 0 < (P.card : ℝ) := Nat.cast_pos.mpr hP.card_pos
  have hbound : (B.card : ℝ) * (ρ ^ η * h ^ d) ≤ 9 * ρ ^ (-η) * (R + h) ^ d := by
    apply (mul_le_mul_iff_right₀ hPpos).mp
    calc
      _ = (B.card : ℝ) * (ρ ^ η * h ^ d * P.card) := by ring
      _ ≤ (S.card : ℝ) * 9 := hc
      _ ≤ (ρ ^ (-η) * (R + h) ^ d * P.card) * 9 := by linarith
      _ = _ := by ring
  calc
    _ = ρ ^ η * ((B.card : ℝ) * (ρ ^ η * h ^ d)) := by
      have he : ρ ^ (2 * η) = ρ ^ η * ρ ^ η := by
        rw [← Real.rpow_add hρ]
        congr 1
        ring
      rw [he]
      ring
    _ ≤ ρ ^ η * (9 * ρ ^ (-η) * (R + h) ^ d) :=
      mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg hρ.le _)
    _ = 9 * (R + h) ^ d := by
      calc
        _ = 9 * (ρ ^ η * ρ ^ (-η)) * (R + h) ^ d := by ring
        _ = _ := by rw [← Real.rpow_add hρ, add_neg_cancel, Real.rpow_zero, mul_one]

theorem local_population_upper {ρ η d R : ℝ} {P Q : Finset Plane} {z : Plane}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hρR : ρ ≤ R) (hR1 : R ≤ 1)
    (hP : P.Nonempty)
    (hsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y)
    (hU : Upper ρ η d P) (hL : Lower ρ η d P)
    (hQP : Q ⊆ P) (hQball : ∀ x ∈ Q, dist x z ≤ R) :
    (Q.card : ℝ) ≤ 100 * ρ ^ (-d - 2 * η) * R ^ d := by
  classical
  have hsub : Q ⊆ P.filter (fun x => dist x z ≤ R) := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨hQP hx, hQball x hx⟩
  calc
    (Q.card : ℝ) ≤ (P.filter (fun x => dist x z ≤ R)).card :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    _ ≤ ρ ^ (-η) * R ^ d * P.card := hU z R hρR hR1
    _ ≤ ρ ^ (-η) * R ^ d * (100 * ρ ^ (-d - η)) :=
      mul_le_mul_of_nonneg_left (population_bounds hρ hρ1 hP hsep hU hL).2
        (mul_nonneg (Real.rpow_nonneg hρ.le _) (Real.rpow_nonneg (hρ.le.trans hρR) _))
    _ = _ := by
      calc
        _ = 100 * (ρ ^ (-η) * ρ ^ (-d - η)) * R ^ d := by ring
        _ = _ := by
          rw [← Real.rpow_add hρ, show -η + (-d - η) = -d - 2 * η by ring]

end Submission.Lib.BR3TwoSided
