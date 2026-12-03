/- Adapted from: here:o161

Own o161/x0586 proofs, commits 5e7d0c8, d3c7ceb, 04eebc0, fe805bc, 1d8e738;
promoted from `Submission/Obl/br3_rw_saturated_small_slope_normalization/Repair.lean`.
-/

import Submission.Lib.BR3TwoSided.Basic
import Submission.Lib.BR3TwoSided.Cells
import Submission.Lib.BR3TwoSided.Finite
import Submission.Lib.BR3TwoSided.Tree.Retention
import Submission.Lib.BR3TwoSided.Tree.Scales

namespace Submission.Lib.BR3TwoSided

open scoped BigOperators

noncomputable abbrev cells := Submission.Lib.BR3TwoSided.Cells.cell

/-- Centered lower populations bound the TOTAL number of occupied cells.
No lower population is asserted for an arbitrary original floor cell. -/
theorem Lower.occupied_cells {ρ η d h : ℝ} {P : Finset Plane}
    (hL : Lower ρ η d P) (hP : P.Nonempty)
    (hρ : 0 < ρ) (hρh : ρ ≤ h) (hh1 : h ≤ 1) :
    ((P.image (cells h)).card : ℝ) * (ρ ^ η * h ^ d) ≤ 9 := by
  classical
  let B := P.image (cells h)
  let rep := Submission.Lib.BR3TwoSided.Cells.cellRep P h
  let Q := B.image rep
  have hrep (c : ℤ × ℤ) (hc : c ∈ B) : rep c ∈ P ∧ cells h (rep c) = c :=
    Submission.Lib.BR3TwoSided.Cells.cellRep_mem_image hc
  have hQP : Q ⊆ P := by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
    exact (hrep c hc).1
  have hrepinj : Set.InjOn rep B := by
    intro c hc c' hc' heq
    rw [← (hrep c hc).2, ← (hrep c' hc').2, heq]
  have hQcard : Q.card = B.card := Finset.card_image_of_injOn hrepinj
  have hinj : Set.InjOn (cells h) Q := by
    intro x hx y hy heq
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hy
    rw [(hrep c hc).2, (hrep c' hc').2] at heq
    exact congrArg rep heq
  have hcount := Finset.card_nsmul_le_card_nsmul
    (r := fun x y : Plane => dist y x ≤ h) (s := Q) (t := P)
    (m := ρ ^ η * h ^ d * P.card) (n := (9 : ℝ))
    (fun x hx => hL x (hQP hx) h hρh hh1) (by
      intro y hy
      have hc := Submission.Lib.BR3TwoSided.Cells.cells_of_ball_card
        (hρ.trans_le hρh) (Q.filter (fun x => dist y x ≤ h)) y (by
          intro x hx
          simpa only [dist_comm] using (Finset.mem_filter.mp hx).2)
      have hf : Set.InjOn (cells h) (Q.filter (fun x => dist y x ≤ h)) :=
        hinj.mono (Finset.filter_subset _ _)
      rw [Finset.card_image_of_injOn hf] at hc
      exact_mod_cast hc)
  have hc : (B.card : ℝ) * (ρ ^ η * h ^ d * P.card) ≤ (P.card : ℝ) * 9 := by
    simpa only [nsmul_eq_mul, hQcard] using hcount
  have hp : 0 < (P.card : ℝ) := Nat.cast_pos.mpr hP.card_pos
  apply (mul_le_mul_iff_right₀ hp).mp
  calc
    (P.card : ℝ) * ((B.card : ℝ) * (ρ ^ η * h ^ d)) =
      (B.card : ℝ) * (ρ ^ η * h ^ d * P.card) := by ring
    _ ≤ (P.card : ℝ) * 9 := hc

/-- Uniform occupied-cell populations repair centered lower bounds on a
retained subset, using only the source's total cell count. -/
theorem uniform_cell_population {ρ η d h : ℝ} {P Q : Finset Plane}
    (hL : Lower ρ η d P) (hP : P.Nonempty)
    (hρ : 0 < ρ) (hρh : ρ ≤ h) (hh1 : h ≤ 1) (hQP : Q ⊆ P)
    (hU : ∀ x ∈ Q, ∀ y ∈ Q,
      (Q.filter (fun z => cells h z = cells h x)).card =
        (Q.filter (fun z => cells h z = cells h y)).card)
    {x : Plane} (hx : x ∈ Q) :
    ρ ^ η * h ^ d * Q.card ≤
      9 * ((Q.filter (fun z => cells h z = cells h x)).card : ℝ) := by
  classical
  let M := (Q.filter (fun z => cells h z = cells h x)).card
  have hm : ∀ c ∈ Q.image (cells h),
      (Q.filter (fun z => cells h z = c)).card = M := by
    intro c hc
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hc
    exact hU y hy x hx
  have hcard := Submission.Lib.BR3TwoSided.Finite.image_card_mul Q (cells h) M hm
  have hsub : ((Q.image (cells h)).card : ℝ) ≤ (P.image (cells h)).card :=
    Nat.cast_le.mpr (Finset.card_le_card (Finset.image_subset_image hQP))
  have hbound := hL.occupied_cells hP hρ hρh hh1
  have hcard' : (Q.card : ℝ) = (Q.image (cells h)).card * (M : ℝ) := by
    exact_mod_cast hcard
  calc
    ρ ^ η * h ^ d * Q.card =
        ((Q.image (cells h)).card : ℝ) * (ρ ^ η * h ^ d) * M := by rw [hcard']; ring
    _ ≤ ((P.image (cells h)).card : ℝ) * (ρ ^ η * h ^ d) * M := by
      gcongr
      exact mul_nonneg (Real.rpow_nonneg hρ.le η)
        (Real.rpow_nonneg (hρ.trans_le hρh).le d)
    _ ≤ 9 * M := mul_le_mul_of_nonneg_right hbound (Nat.cast_nonneg M)

noncomputable abbrev mesh := Submission.Lib.BR3TwoSided.Finite.scale
noncomputable abbrev grid := Submission.Lib.BR3TwoSided.Tree.blockGrid

theorem cells_eq_grid (N k : ℕ) (x : Plane) :
    cells (mesh N k) x = (grid N k x 0, grid N k x 1) := by
  simp [cells, mesh, Submission.Lib.BR3TwoSided.Finite.scale,
    Submission.Lib.BR3TwoSided.Cells.cell,
    grid, Submission.Lib.BR3TwoSided.Tree.blockGrid, div_eq_mul_inv, mul_comm]

theorem cells_eq_iff_grid_eq (N k : ℕ) (x y : Plane) :
    cells (mesh N k) x = cells (mesh N k) y ↔ grid N k x = grid N k y := by
  rw [cells_eq_grid, cells_eq_grid]
  constructor
  · intro h
    apply funext
    intro i
    fin_cases i
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  · intro h
    rw [h]

/-- Every retained subset which is uniform on the block levels has the
original lower exponent, after paying only a fixed block constant. -/
theorem uniform_subset_lower {ρ η η' d : ℝ} {N n : ℕ} {P Q : Finset Plane}
    (hN : 0 < N) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hd : 0 ≤ d) (hd2 : d ≤ 2)
    (hP : P.Nonempty)
    (hsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y)
    (hU : Upper ρ η d P) (hL : Lower ρ η d P) (hQP : Q ⊆ P)
    (hscale : mesh N n ≤ ρ / 4)
    (hreg : ∀ k, k ≤ n → ∀ x ∈ Q, ∀ y ∈ Q,
      (Q.filter (fun z => grid N k z = grid N k x)).card =
        (Q.filter (fun z => grid N k z = grid N k y)).card)
    (hsmall : 100 * (4 * (2 : ℝ) ^ N) ^ 2 * ρ ^ (η' - η) ≤ 1) :
    Lower ρ η' d Q := by
  classical
  intro x hx R hρR hR1
  have hR : 0 < R := hρ.trans_le hρR
  let A : ℝ := 4 * (2 : ℝ) ^ N
  have hA : 1 ≤ A := by
    dsimp [A]
    have : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ (by norm_num)
    linarith
  have hA0 : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have hAd : A ^ d ≤ A ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hA hd2
  obtain ⟨k, hk, hklo, hkhi⟩ :=
    Submission.Lib.BR3TwoSided.Tree.exists_block_scale N hN R hR (by linarith)
  change mesh N k ≤ R / 4 at hklo
  change R / 4 < mesh N (k - 1) at hkhi
  have hkn : k ≤ n := by
    by_contra hn
    have hnk : n ≤ k - 1 := by omega
    have hh := Submission.Lib.BR3TwoSided.Finite.scale_antitone N hnk
    have hh' : mesh N (k - 1) ≤ ρ / 4 := hh.trans hscale
    linarith
  have hrel : (2 : ℝ) ^ N * mesh N k = mesh N (k - 1) := by
    simpa using Submission.Lib.BR3TwoSided.Finite.scale_pow N k 1 hk
  have hRmesh : R ≤ A * mesh N k := by
    dsimp [A]
    rw [← hrel] at hkhi
    linarith
  have hmesh : 0 < mesh N k :=
    Submission.Lib.BR3TwoSided.Finite.scale_pos N k
  have hmesh1 : mesh N k ≤ 1 :=
    Submission.Lib.BR3TwoSided.Finite.scale_le_one N k
  have hone : (1 : ℝ) ≤ (Q.filter (fun y => dist y x ≤ R)).card := by
    exact_mod_cast Finset.card_pos.mpr
      ⟨x, Finset.mem_filter.mpr ⟨hx, by simpa using hR.le⟩⟩
  by_cases hρmesh : ρ ≤ mesh N k
  · have hreg' : ∀ u ∈ Q, ∀ v ∈ Q,
        (Q.filter (fun z => cells (mesh N k) z = cells (mesh N k) u)).card =
          (Q.filter (fun z => cells (mesh N k) z = cells (mesh N k) v)).card := by
      simpa only [cells_eq_iff_grid_eq] using hreg k hkn
    have hpop := uniform_cell_population hL hP hρ hρmesh hmesh1 hQP hreg' hx
    have hsub : Q.filter (fun z => cells (mesh N k) z = cells (mesh N k) x) ⊆
        Q.filter (fun y => dist y x ≤ R) := by
      intro y hy
      obtain ⟨hyQ, hycell⟩ := Finset.mem_filter.mp hy
      refine Finset.mem_filter.mpr ⟨hyQ, ?_⟩
      have hh := Submission.Lib.BR3TwoSided.Cells.dist_lt_of_cell_eq
        hmesh hycell
      exact hh.le.trans (by linarith [hklo])
    have hpow : R ^ d ≤ A ^ 2 * (mesh N k) ^ d := by
      calc
        R ^ d ≤ (A * mesh N k) ^ d := Real.rpow_le_rpow hR.le hRmesh hd
        _ = A ^ d * (mesh N k) ^ d := Real.mul_rpow hA0.le hmesh.le
        _ ≤ A ^ 2 * (mesh N k) ^ d := mul_le_mul_of_nonneg_right hAd (by positivity)
    have hcoeff : 9 * A ^ 2 * ρ ^ (η' - η) ≤ 1 := by
      change 100 * A ^ 2 * ρ ^ (η' - η) ≤ 1 at hsmall
      nlinarith [Real.rpow_nonneg hρ.le (η' - η), sq_nonneg A]
    calc
      ρ ^ η' * R ^ d * Q.card ≤ ρ ^ η' * (A ^ 2 * (mesh N k) ^ d) * Q.card := by
        gcongr
      _ = (A ^ 2 * ρ ^ (η' - η)) * (ρ ^ η * (mesh N k) ^ d * Q.card) := by
        have hpe : ρ ^ η' = ρ ^ (η' - η) * ρ ^ η := by
          rw [← Real.rpow_add hρ]
          congr 1
          ring
        rw [hpe]
        ring
      _ ≤ (A ^ 2 * ρ ^ (η' - η)) *
          (9 * ((Q.filter (fun z => cells (mesh N k) z = cells (mesh N k) x)).card : ℝ)) := by
        gcongr
      _ ≤ ((Q.filter (fun z => cells (mesh N k) z = cells (mesh N k) x)).card : ℝ) := by
        have hh := mul_le_mul_of_nonneg_right hcoeff
          (Nat.cast_nonneg (Q.filter (fun z => cells (mesh N k) z = cells (mesh N k) x)).card)
        nlinarith
      _ ≤ _ := Nat.cast_le.mpr (Finset.card_le_card hsub)
  · have hRρ : R ≤ A * ρ := hRmesh.trans
      (mul_le_mul_of_nonneg_left (le_of_not_ge hρmesh) hA0.le)
    have hQcard : (Q.card : ℝ) ≤ 100 * ρ ^ (-d - η) :=
      (Nat.cast_le.mpr (Finset.card_le_card hQP)).trans
        (population_bounds hρ hρ1 hP hsep hU hL).2
    have hpow : R ^ d ≤ A ^ 2 * ρ ^ d := by
      calc
        R ^ d ≤ (A * ρ) ^ d := Real.rpow_le_rpow hR.le hRρ hd
        _ = A ^ d * ρ ^ d := Real.mul_rpow hA0.le hρ.le
        _ ≤ A ^ 2 * ρ ^ d := mul_le_mul_of_nonneg_right hAd (by positivity)
    calc
      ρ ^ η' * R ^ d * Q.card ≤
          ρ ^ η' * (A ^ 2 * ρ ^ d) * (100 * ρ ^ (-d - η)) := by
        gcongr
      _ = 100 * A ^ 2 * ρ ^ (η' - η) := by
        calc
          _ = 100 * A ^ 2 * ((ρ ^ η' * ρ ^ d) * ρ ^ (-d - η)) := by ring
          _ = _ := by
            rw [← Real.rpow_add hρ, ← Real.rpow_add hρ]
            congr 2
            ring
      _ ≤ 1 := hsmall
      _ ≤ _ := hone

end Submission.Lib.BR3TwoSided
