-- Adapted from this tree, o005, branch x0114, commit 32fccdccc43250452e958faf49984435e4ec4412, Submission/Obl/br3_ren_wang/TorusGrid.lean.
-- Original source attributions are retained below.
-- Reused unchanged from this obligation, session x0093, commit c3f6369, TorusGrid.lean.
import Submission.Obl.br3_rw_epsilon_gain.FinitePadding
import Submission.Obl.br3_rw_epsilon_gain.NormalChart

namespace Submission.Obl.br3_rw_epsilon_gain.TorusGrid

open Submission.Lib.BR3Incidence

abbrev Grid (N : ℕ) := ZMod N × ZMod N

/-- The canonical representative of a finite planar torus in the unit square. -/
noncomputable def point (N : ℕ) (p : Grid N) : Plane :=
  !₂[(p.1.val : ℝ) / N, (p.2.val : ℝ) / N]

@[local simp] theorem point_zero (N : ℕ) (p : Grid N) :
    point N p 0 = (p.1.val : ℝ) / N := by simp [point]

@[local simp] theorem point_one (N : ℕ) (p : Grid N) :
    point N p 1 = (p.2.val : ℝ) / N := by simp [point]

variable {N : ℕ} [NeZero N]

theorem point_in_unit (p : Grid N) (i : Fin 2) : point N p i ∈ Set.Ico (0 : ℝ) 1 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  fin_cases i
  · simp only [point_zero, Set.mem_Ico]
    exact ⟨div_nonneg (Nat.cast_nonneg _) hN.le,
      (div_lt_one hN).mpr (by exact_mod_cast ZMod.val_lt p.1)⟩
  · simp only [point_one, Set.mem_Ico]
    exact ⟨div_nonneg (Nat.cast_nonneg _) hN.le,
      (div_lt_one hN).mpr (by exact_mod_cast ZMod.val_lt p.2)⟩

theorem point_injective : Function.Injective (point N) := by
  intro p q h
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h0 := congrArg (fun x : Plane => x 0) h
  have h1 := congrArg (fun x : Plane => x 1) h
  simp only [point_zero, point_one] at h0 h1
  apply Prod.ext
  · apply ZMod.val_injective N
    exact_mod_cast (div_left_inj' hN).mp h0
  · apply ZMod.val_injective N
    exact_mod_cast (div_left_inj' hN).mp h1

theorem coordinate_gap {a b : ZMod N} (h : a ≠ b) :
    1 / (N : ℝ) ≤ |(a.val : ℝ) / N - (b.val : ℝ) / N| := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hab : a.val ≠ b.val := fun heq => h (ZMod.val_injective N heq)
  have hgap : (1 : ℝ) ≤ |(a.val : ℝ) - b.val| := by
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · have hr : (a.val : ℝ) + 1 ≤ b.val := by exact_mod_cast Nat.succ_le_of_lt hlt
      nlinarith [neg_le_abs ((a.val : ℝ) - b.val)]
    · have hr : (b.val : ℝ) + 1 ≤ a.val := by exact_mod_cast Nat.succ_le_of_lt hlt
      nlinarith [le_abs_self ((a.val : ℝ) - b.val)]
  rw [← sub_div, abs_div, abs_of_pos hN]
  exact div_le_div_of_nonneg_right hgap hN.le

theorem point_separated {p q : Grid N} (h : p ≠ q) :
    1 / (N : ℝ) ≤ dist (point N p) (point N q) := by
  have hc : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
    by_contra hn
    push Not at hn
    exact h (Prod.ext hn.1 hn.2)
  rcases hc with hc | hc
  · exact (coordinate_gap hc).trans
      (by simpa only [point_zero] using NormalChart.coord_sub_le_dist (point N p) (point N q) 0)
  · exact (coordinate_gap hc).trans
      (by simpa only [point_one] using NormalChart.coord_sub_le_dist (point N p) (point N q) 1)

/-- Adding two canonical cyclic representatives creates a single carry bit. -/
theorem coordinate_add_carry (a b : ZMod N) :
    ∃ i : Fin 2, ((a + b).val : ℝ) / N =
      (a.val : ℝ) / N + (b.val : ℝ) / N - ((i : ℕ) : ℝ) := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsum : a.val + b.val < 2 * N := by
    have := ZMod.val_lt a
    have := ZMod.val_lt b
    omega
  have hquot : (a.val + b.val) / N < 2 :=
    (Nat.div_lt_iff_lt_mul hN).mpr (by omega)
  refine ⟨⟨(a.val + b.val) / N, hquot⟩, ?_⟩
  have heq : (((a.val + b.val) % N : ℕ) : ℝ) +
      (N : ℝ) * (((a.val + b.val) / N : ℕ) : ℝ) = (a.val : ℝ) + b.val := by
    exact_mod_cast Nat.mod_add_div (a.val + b.val) N
  have hnum : (((a.val + b.val) % N : ℕ) : ℝ) =
      (a.val : ℝ) + b.val - (N : ℝ) * (((a.val + b.val) / N : ℕ) : ℝ) := by linarith
  rw [ZMod.val_add, hnum]
  change ((a.val : ℝ) + b.val - (N : ℝ) * (((a.val + b.val) / N : ℕ) : ℝ)) / N = _
  field_simp

noncomputable def carryVector (w : Fin 2 → Fin 2) : Plane :=
  !₂[((w 0 : ℕ) : ℝ), ((w 1 : ℕ) : ℝ)]

/-- A torus translate is an ordinary planar translate on each of four carry pieces. -/
theorem point_add_carries (t p : Grid N) :
    ∃ w : Fin 2 → Fin 2,
      point N (t + p) = point N t + point N p - carryVector w := by
  obtain ⟨i, hi⟩ := coordinate_add_carry t.1 p.1
  obtain ⟨j, hj⟩ := coordinate_add_carry t.2 p.2
  refine ⟨![i, j], ?_⟩
  ext k
  fin_cases k
  · simpa [point, carryVector] using hi
  · simpa [point, carryVector] using hj

noncomputable def cloud (P : Finset (Grid N)) : Finset Plane := P.image (point N)

@[local simp] theorem cloud_card (P : Finset (Grid N)) : (cloud P).card = P.card :=
  Finset.card_image_of_injective _ point_injective

theorem cloud_filter_card (P : Finset (Grid N)) (z : Plane) (r : ℝ) :
    ((cloud P).filter (fun x => dist x z ≤ r)).card =
      (P.filter (fun p => dist (point N p) z ≤ r)).card := by
  classical
  rw [cloud, Finset.filter_image, Finset.card_image_of_injective _ point_injective]

theorem cloud_translate_filter_card (P : Finset (Grid N)) (t : Grid N) (z : Plane) (r : ℝ) :
    ((cloud (FinitePadding.translate t P)).filter (fun x => dist x z ≤ r)).card =
      (P.filter (fun p => dist (point N (t + p)) z ≤ r)).card := by
  classical
  have hf : Function.Injective (fun p : Grid N => point N (t + p)) := by
    intro p q h
    exact add_left_cancel (point_injective h)
  rw [cloud, FinitePadding.translate, Finset.image_image, Finset.filter_image]
  exact Finset.card_image_of_injective _ hf

/-- Four planar carry pieces control every ball count of a torus translate. -/
theorem translate_ball_count (P : Finset (Grid N)) (t : Grid N) {k C : ℝ}
    (hNC : Nonconcentrated (1 / (N : ℝ)) k C (cloud P))
    (z : Plane) (r : ℝ) (hr : 1 / (N : ℝ) ≤ r) (hr1 : r ≤ 1) :
    (((cloud (FinitePadding.translate t P)).filter
      (fun x => dist x z ≤ r)).card : ℝ) ≤ 4 * C * r ^ k * P.card := by
  classical
  let Q := P.filter (fun p => dist (point N (t + p)) z ≤ r)
  let F (w : Fin 2 → Fin 2) :=
    P.filter (fun p => dist (point N p) (z - point N t + carryVector w) ≤ r)
  have hcover : Q ⊆ Finset.univ.biUnion F := by
    intro p hp
    obtain ⟨hpP, hpdist⟩ := Finset.mem_filter.mp hp
    obtain ⟨w, hw⟩ := point_add_carries t p
    refine Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hpP, ?_⟩⟩
    have heq : dist (point N p) (z - point N t + carryVector w) =
        dist (point N (t + p)) z := by
      rw [hw, dist_eq_norm, dist_eq_norm]
      congr 1
      abel
    rw [heq]
    exact hpdist
  have hcount (w : Fin 2 → Fin 2) : ((F w).card : ℝ) ≤ C * r ^ k * P.card := by
    have h := hNC (z - point N t + carryVector w) r hr hr1
    simpa only [cloud_filter_card, cloud_card] using h
  rw [cloud_translate_filter_card]
  change (Q.card : ℝ) ≤ _
  calc
    (Q.card : ℝ) ≤ (Finset.univ.biUnion F).card := by
      exact_mod_cast Finset.card_le_card hcover
    _ ≤ ∑ w : (Fin 2 → Fin 2), ((F w).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le (s := Finset.univ) (t := F)
    _ ≤ ∑ _w : (Fin 2 → Fin 2), C * r ^ k * P.card :=
      Finset.sum_le_sum (fun w _ => hcount w)
    _ = _ := by norm_num <;> ring

theorem cloud_copies {n : ℕ} (f : Fin n → Grid N) (P : Finset (Grid N)) :
    cloud (FinitePadding.copies f P) =
      Finset.univ.biUnion (fun i => cloud (FinitePadding.translate (f i) P)) := by
  classical
  simp only [cloud, FinitePadding.copies, Finset.biUnion_image]

/-- The finite-group padding preserves normalized planar nonconcentration,
with a fixed factor of eight, and preserves all sufficiently dense subsets. -/
theorem exists_frostman_padding (P : Finset (Grid N)) (n : ℕ) (q k C : ℝ)
    (hC : 0 ≤ C) (hq : q ≤ 1)
    (hsmall : (n : ℝ) * P.card ≤ (q / 2) * (Fintype.card (Grid N) : ℝ))
    (hNC : Nonconcentrated (1 / (N : ℝ)) k C (cloud P)) :
    ∃ f : Fin n → Grid N,
      ((n : ℝ) / 2) * P.card ≤ ((cloud (FinitePadding.copies f P)).card : ℝ) ∧
      ((cloud (FinitePadding.copies f P)).card : ℝ) ≤ (n : ℝ) * P.card ∧
      Nonconcentrated (1 / (N : ℝ)) k (8 * C) (cloud (FinitePadding.copies f P)) ∧
      ∀ Q : Finset (Grid N), Q ⊆ P → q * P.card ≤ (Q.card : ℝ) →
        ((n : ℝ) / 2) * Q.card ≤ ((cloud (FinitePadding.copies f Q)).card : ℝ) := by
  classical
  obtain ⟨f, hf⟩ := FinitePadding.exists_dense_padding P n q hsmall
  have hmass : ((n : ℝ) / 2) * P.card ≤ ((cloud (FinitePadding.copies f P)).card : ℝ) := by
    simpa only [cloud_card] using hf P (Finset.Subset.refl _)
      (mul_le_of_le_one_left (Nat.cast_nonneg _) hq)
  have hupper : ((cloud (FinitePadding.copies f P)).card : ℝ) ≤ (n : ℝ) * P.card := by
    rw [cloud_card]
    exact_mod_cast FinitePadding.copies_card_le f P
  refine ⟨f, hmass, hupper, ?_, ?_⟩
  · intro z r hr hr1
    have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
    have hrpos : 0 < r := (one_div_pos.mpr hN).trans_le hr
    have hfilter : ((cloud (FinitePadding.copies f P)).filter (fun x => dist x z ≤ r)) =
        Finset.univ.biUnion (fun i =>
          (cloud (FinitePadding.translate (f i) P)).filter (fun x => dist x z ≤ r)) := by
      rw [cloud_copies, Finset.filter_biUnion]
    have hm : (n : ℝ) * P.card ≤ 2 * (cloud (FinitePadding.copies f P)).card := by
      linarith
    have hcoef : 0 ≤ 4 * C * r ^ k :=
      mul_nonneg (mul_nonneg (by norm_num) hC) (Real.rpow_nonneg hrpos.le _)
    calc
      _ = ((Finset.univ.biUnion (fun i =>
          (cloud (FinitePadding.translate (f i) P)).filter (fun x => dist x z ≤ r))).card : ℝ) := by
        rw [hfilter]
      _ ≤ ∑ i : Fin n, (((cloud (FinitePadding.translate (f i) P)).filter
          (fun x => dist x z ≤ r)).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin n, 4 * C * r ^ k * P.card :=
        Finset.sum_le_sum (fun i _ => translate_ball_count P (f i) hNC z r hr hr1)
      _ = (4 * C * r ^ k) * ((n : ℝ) * P.card) := by simp; ring
      _ ≤ (4 * C * r ^ k) * (2 * (cloud (FinitePadding.copies f P)).card) :=
        mul_le_mul_of_nonneg_left hm hcoef
      _ = (8 * C) * r ^ k * (cloud (FinitePadding.copies f P)).card := by ring
  · intro Q hQ hQmass
    simpa only [cloud_card] using hf Q hQ hQmass

end Submission.Obl.br3_rw_epsilon_gain.TorusGrid
