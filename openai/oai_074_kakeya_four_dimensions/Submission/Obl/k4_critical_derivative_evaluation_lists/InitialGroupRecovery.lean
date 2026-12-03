import Submission.Obl.k4_finite_row_graph_assembly.Projection

/- Adapted from this LOT tree, obligation o107, session x0353, commit 96bcaa7b51cc,
   file Submission/Obl/k4_finite_narrowness_path_improvement/InitialGroupRecovery.lean. -/

/-! A horizontal true label, a fine (time,Z) cell and a fine velocity bin
leave only subpower many original initial-position groups. -/

namespace Submission.Obl.k4_critical_derivative_evaluation_lists

noncomputable section

theorem initial_position_diameter_of_horizontal_state
    (b b' : Fin 6 → ℝ) (c : Fin 5 → ℝ) (t t' a K : ℝ)
    (ha : 0 ≤ a) (hK : 1 ≤ K) (ht : |t| ≤ 1) (ht' : |t'| ≤ 1)
    (hb0 : |b 0| ≤ K) (hb3 : |b 3| ≤ K) (hc3 : |c 3| ≤ K) (hc4 : |c 4| ≤ K)
    (hfit : |b 1 + t * b 4 - c 2 - t * c 3 - c 4 * (b 0 + t * b 3)| ≤ K * a)
    (hfit' : |b' 1 + t' * b' 4 - c 2 - t' * c 3 - c 4 * (b' 0 + t' * b' 3)| ≤ K * a)
    (hdef : |b 4 + b 0| ≤ a) (hdef' : |b' 4 + b' 0| ≤ a)
    (htime : |t - t'| ≤ a)
    (hZ : |(b 0 + t * b 3) - (b' 0 + t' * b' 3)| ≤ a)
    (hvel : |b 3 - b' 3| ≤ a) :
    ∀ i : Fin 2, |b (i.castAdd 4) - b' (i.castAdd 4)| ≤ 12 * K * a := by
  have hK0 : 0 ≤ K := by linarith
  have haK : a ≤ K * a := by nlinarith only [mul_le_mul_of_nonneg_right hK ha]
  have hmul (s x M : ℝ) (hs : |s| ≤ 1) (hx : |x| ≤ M) : |s * x| ≤ M := by
    rw [abs_mul]
    exact (mul_le_mul hs hx (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
  have htmul : |(t - t') * b 3| ≤ a * K := by
    rw [abs_mul]
    exact mul_le_mul htime hb3 (abs_nonneg _) ha
  have hb0gap : |b 0 - b' 0| ≤ 3 * K * a := by
    calc
      _ = |((b 0 + t * b 3) - (b' 0 + t' * b' 3)) -
          (t - t') * b 3 - t' * (b 3 - b' 3)| := by congr 1; ring
      _ ≤ (|(b 0 + t * b 3) - (b' 0 + t' * b' 3)| + |(t - t') * b 3|) +
          |t' * (b 3 - b' 3)| :=
        (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ ≤ (a + a * K) + a := add_le_add (add_le_add hZ htmul) (hmul _ _ _ ht' hvel)
      _ ≤ _ := by nlinarith only [haK]
  have hY : |(b 1 + t * b 4) - (b' 1 + t' * b' 4)| ≤ 4 * K * a := by
    calc
      _ = |((b 1 + t * b 4 - c 2 - t * c 3 - c 4 * (b 0 + t * b 3)) -
          (b' 1 + t' * b' 4 - c 2 - t' * c 3 - c 4 * (b' 0 + t' * b' 3))) +
          (t - t') * c 3 + c 4 * ((b 0 + t * b 3) - (b' 0 + t' * b' 3))| := by
        congr 1; ring
      _ ≤ (|b 1 + t * b 4 - c 2 - t * c 3 - c 4 * (b 0 + t * b 3)| +
          |b' 1 + t' * b' 4 - c 2 - t' * c 3 - c 4 * (b' 0 + t' * b' 3)|) +
          |(t - t') * c 3| + |c 4 * ((b 0 + t * b 3) - (b' 0 + t' * b' 3))| :=
        (abs_add_le _ _).trans
          (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)) le_rfl)
      _ ≤ (K * a + K * a) + a * K + K * a := by
        apply add_le_add
        · apply add_le_add (add_le_add hfit hfit')
          rw [abs_mul]
          exact mul_le_mul htime hc3 (abs_nonneg _) ha
        · rw [abs_mul]
          exact mul_le_mul hc4 hZ (abs_nonneg _) hK0
      _ = _ := by ring
  have hb1gap : |b 1 - b' 1| ≤ 10 * K * a := by
    calc
      _ = |((b 1 + t * b 4) - (b' 1 + t' * b' 4)) + (t - t') * b 0 +
          t' * (b 0 - b' 0) - t * (b 4 + b 0) + t' * (b' 4 + b' 0)| := by
        congr 1; ring
      _ ≤ (((|(b 1 + t * b 4) - (b' 1 + t' * b' 4)| + |(t - t') * b 0|) +
          |t' * (b 0 - b' 0)|) + |t * (b 4 + b 0)|) + |t' * (b' 4 + b' 0)| :=
        (abs_add_le _ _).trans
          (add_le_add ((abs_sub _ _).trans
            (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)) le_rfl)
      _ ≤ (((4 * K * a + a * K) + 3 * K * a) + a) + a := by
        apply add_le_add
        · apply add_le_add
          · apply add_le_add
            · apply add_le_add hY
              rw [abs_mul]
              exact mul_le_mul htime hb0 (abs_nonneg _) ha
            · exact hmul _ _ _ ht' hb0gap
          · exact hmul _ _ _ ht hdef
        · exact hmul _ _ _ ht' hdef'
      _ ≤ _ := by nlinarith only [haK]
  intro i
  fin_cases i
  · change |b 0 - b' 0| ≤ _
    exact hb0gap.trans (by nlinarith only [mul_nonneg hK0 ha])
  · change |b 1 - b' 1| ≤ _
    exact hb1gap.trans (by nlinarith only [mul_nonneg hK0 ha])

theorem initial_position_group_count
    {Y : Type*} (S : Finset Y) (b : Y → Fin 6 → ℝ) (time : Y → ℝ)
    (c : Fin 5 → ℝ) (a K : ℝ) (ha : 0 < a) (hK : 1 ≤ K)
    (hc3 : |c 3| ≤ K) (hc4 : |c 4| ≤ K)
    (ht : ∀ y ∈ S, |time y| ≤ 1)
    (hb0 : ∀ y ∈ S, |b y 0| ≤ K) (hb3 : ∀ y ∈ S, |b y 3| ≤ K)
    (hfit : ∀ y ∈ S, |b y 1 + time y * b y 4 - c 2 - time y * c 3 -
      c 4 * (b y 0 + time y * b y 3)| ≤ K * a)
    (hdef : ∀ y ∈ S, |b y 4 + b y 0| ≤ a)
    (hclose : ∀ y ∈ S, ∀ y' ∈ S, |time y - time y'| ≤ a ∧
      |(b y 0 + time y * b y 3) - (b y' 0 + time y' * b y' 3)| ≤ a ∧
      |b y 3 - b y' 3| ≤ a) :
    ((S.image (fun y (i : Fin 2) => ⌊b y (i.castAdd 4) / a⌋)).card : ℝ) ≤ (24 * K + 6) ^ 2 := by
  classical
  have hcount := Submission.Obl.k4_finite_row_graph_assembly.card_pi_grid_of_diameter
    (S.image (fun y (i : Fin 2) => ⌊b y (i.castAdd 4) / a⌋)) (R := 12 * K + 2)
    (by linarith : 0 ≤ 12 * K + 2) (by
      intro p hp q hq i
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hq
      have hdiam := initial_position_diameter_of_horizontal_state (b y) (b y') c
        (time y) (time y') a K ha.le hK (ht y hy) (ht y' hy')
        (hb0 y hy) (hb3 y hy) hc3 hc4 (hfit y hy) (hfit y' hy')
        (hdef y hy) (hdef y' hy') (hclose y hy y' hy').1
        (hclose y hy y' hy').2.1 (hclose y hy y' hy').2.2 i
      have hgap : |b y (i.castAdd 4) / a - b y' (i.castAdd 4) / a| ≤ 12 * K := by
        rw [← sub_div, abs_div, abs_of_pos ha]
        exact (div_le_iff₀ ha).mpr hdiam
      exact (Submission.Obl.k4_finite_row_graph_assembly.abs_sub_floor_le _ _).trans
        (add_le_add hgap le_rfl))
  simpa only [Fintype.card_fin, show 2 * (12 * K + 2) + 2 = 24 * K + 6 by ring] using hcount

end

end Submission.Obl.k4_critical_derivative_evaluation_lists
