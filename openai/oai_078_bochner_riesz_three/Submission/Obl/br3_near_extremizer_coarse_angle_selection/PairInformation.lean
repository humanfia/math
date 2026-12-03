import Submission.Obl.br3_near_extremizer_coarse_angle_selection.PairGeometry

/-!
# The two-copy information inequality

For a finite cap test, sample two labels independently given the particle:
`π i j l = p i j * p i l / μ i`. Twice the particle-label information is the
relative entropy of `π` against `μ ⊗ ν ⊗ ν`. Gibbs' inequality against the test
function `ρ ^ (-pairExp j l)` and the cap bound, through the pair geometry,
give a lower bound in terms of the angular agreement depth `lev j l`.
Written by session x0272 from Mathlib and the accepted lib.
-/

namespace Submission.Obl.br3_near_extremizer_coarse_angle_selection

open Finset
open Submission.Lib.BR3Transport
open Submission.Lib.BR3RateModel

/-- Gibbs' inequality for a finite probability vector against an arbitrary
positive reference on its support. -/
lemma gibbs_fintype {ι : Type*} [Fintype ι] (π Q : ι → ℝ) (hπ : ∀ x, 0 ≤ π x)
    (hsum : ∑ x, π x = 1) (hQ : ∀ x, 0 < π x → 0 < Q x) :
    -Real.log (∑ x, if 0 < π x then Q x else 0) ≤
      ∑ x, π x * Real.log (π x / Q x) := by
  classical
  set s := univ.filter (fun x => 0 < π x) with hs
  have hzero : ∀ x, ¬ 0 < π x → π x = 0 := fun x h =>
    le_antisymm (not_lt.mp h) (hπ x)
  have hs1 : ∑ x ∈ s, π x = 1 := by
    rw [← hsum, hs, sum_filter]
    apply sum_congr rfl
    intro x _
    split_ifs with h
    · rfl
    · exact (hzero x h).symm
  have hjensen := (strictConcaveOn_log_Ioi.concaveOn).le_map_sum (t := s) (w := π)
    (p := fun x => Q x / π x) (fun x _ => hπ x) hs1 (fun x hx => by
      have := (mem_filter.mp hx).2
      exact div_pos (hQ x this) this)
  have hrhs : ∑ x ∈ s, π x • (Q x / π x) = ∑ x, if 0 < π x then Q x else 0 := by
    rw [hs, sum_filter]
    apply sum_congr rfl
    intro x _
    split_ifs with h
    · rw [smul_eq_mul]
      field_simp
    · rfl
  have hlhs : ∑ x, π x * Real.log (π x / Q x) =
      -∑ x ∈ s, π x • Real.log (Q x / π x) := by
    rw [hs, sum_filter, ← sum_neg_distrib]
    apply sum_congr rfl
    intro x _
    split_ifs with h
    · rw [smul_eq_mul, show Real.log (π x / Q x) = -Real.log (Q x / π x) by
        rw [← Real.log_inv, inv_div]]
      ring
    · rw [hzero x h]
      simp
  rw [hlhs, ← hrhs]
  exact neg_le_neg hjensen

section Levels

variable {γ ρ a : ℝ} (F : FiniteCapData γ ρ a)

/-- Angular separation of the directions of two labels. -/
noncomputable def ang (j l : Fin F.m) : ℝ := |(F.r l * star (F.r j)).im|

open Classical in
/-- The depth level: the largest integer `t ≤ ⌊a⌋` with `ang ≤ ρ ^ t`. -/
noncomputable def lev (j l : Fin F.m) : ℕ :=
  Nat.findGreatest (fun t : ℕ => ang F j l ≤ ρ ^ (t : ℝ)) ⌊a⌋₊

lemma lev_le (j l : Fin F.m) : lev F j l ≤ ⌊a⌋₊ := by
  classical
  unfold lev
  exact Nat.findGreatest_le _

lemma ang_le_lev (j l : Fin F.m) : ang F j l ≤ ρ ^ (lev F j l : ℝ) := by
  classical
  have h0 : ang F j l ≤ ρ ^ ((0 : ℕ) : ℝ) := by
    simp only [Nat.cast_zero, Real.rpow_zero]
    exact abs_im_mul_star_le_one (F.time l).2 (F.time j).2
  unfold lev
  exact Nat.findGreatest_spec (P := fun t : ℕ => ang F j l ≤ ρ ^ (t : ℝ))
    (Nat.zero_le _) h0

lemma lt_ang_of_lev_lt (j l : Fin F.m) (h : lev F j l < ⌊a⌋₊) :
    ρ ^ ((lev F j l + 1 : ℕ) : ℝ) < ang F j l := by
  classical
  have := Nat.findGreatest_is_greatest
    (P := fun t : ℕ => ang F j l ≤ ρ ^ (t : ℝ)) (Nat.lt_succ_self _) h
  push Not at this
  exact this

/-- The intersection depth attached to a level. -/
noncomputable def bdep (a : ℝ) (t : ℕ) : ℝ := max (a - t - 1) 0

lemma mu_nonneg (i : Fin F.n) : 0 ≤ F.μ i := by
  rw [F.row i]
  exact sum_nonneg (fun j _ => F.nonneg i j)

/-- The particles of two labels have mass at most `256` caps of the
intersection shape. -/
lemma pair_mass_le (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (ha : 0 ≤ a) (j l : Fin F.m) :
    ∑ i ∈ univ.filter (fun i => 0 < F.p i j ∧ 0 < F.p i l), F.μ i ≤
      256 * ρ ^ ((1 + γ) * bdep a (lev F j l) + (1 - γ) * a - F.h) := by
  classical
  set S := univ.filter (fun i => 0 < F.p i j ∧ 0 < F.p i l) with hSdef
  rcases S.eq_empty_or_nonempty with hS | ⟨i₀, hi₀⟩
  · rw [hS, sum_empty]
    positivity
  have hi₀' := (mem_filter.mp hi₀).2
  have hN : (⌊a⌋₊ : ℝ) ≤ a := Nat.floor_le ha
  have hN1 : a < ⌊a⌋₊ + 1 := Nat.lt_floor_add_one a
  rcases lt_or_eq_of_le (lev_le F j l) with hlt | heq
  · have hlev1 : ((lev F j l + 1 : ℕ) : ℝ) ≤ a := by
      have : lev F j l + 1 ≤ ⌊a⌋₊ := hlt
      calc ((lev F j l + 1 : ℕ) : ℝ) ≤ ⌊a⌋₊ := by exact_mod_cast this
        _ ≤ a := hN
    have hb : bdep a (lev F j l) = a - ((lev F j l + 1 : ℕ) : ℝ) := by
      unfold bdep
      push_cast at hlev1 ⊢
      rw [max_eq_left (by linarith)]
      ring
    have hang := (lt_ang_of_lev_lt F j l hlt).le
    have hlev0 : (0 : ℝ) ≤ ((lev F j l + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hcov := cap_cover (M₁ := 4) (M₂ := 2) (M₃ := 8) (M₄ := 4) F.cap
      (mu_nonneg F) hρ (B := a - ((lev F j l + 1 : ℕ) : ℝ)) (A := a)
      (by linarith) (by linarith) (by linarith) (F.time j).2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) S (fun i hi => by
        have hi' := (mem_filter.mp hi).2
        have h := inter_rect F hρ hρ1 hi'.1 hi'.2 hi₀'.1 hi₀'.2 hang
        push_cast at h ⊢
        exact h)
    rw [hb]
    norm_num at hcov ⊢
    exact hcov
  · have hb : bdep a (lev F j l) = 0 := by
      unfold bdep
      rw [heq]
      apply max_eq_right
      linarith
    have hcov := cap_cover (M₁ := 4) (M₂ := 2) (M₃ := 8) (M₄ := 4) F.cap
      (mu_nonneg F) hρ (B := 0) (A := a) le_rfl ha (by linarith) (F.time j).2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) S (fun i hi => by
        have hi' := (mem_filter.mp hi).2
        have h := same_rect F hρ hρ1 hi'.1 hi₀'.1
        rw [Real.rpow_zero]
        push_cast
        exact ⟨inRectangle_mono h.1 (by norm_num) le_rfl,
          inRectangle_mono h.2 (by norm_num) le_rfl⟩)
    rw [hb]
    norm_num at hcov ⊢
    exact hcov

/-- The labels sharing a particle with `j` and agreeing with its direction
to depth `t` have total mass at most `2500` coarse caps of shape `(0, t)`. -/
lemma common_mass_le (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (ha : 0 ≤ a) (j : Fin F.m) (t : ℕ)
    (ht : t ≤ ⌊a⌋₊) :
    ∑ l ∈ univ.filter (fun l => (∃ i, 0 < F.p i j ∧ 0 < F.p i l) ∧
      ang F j l ≤ ρ ^ (t : ℝ)), F.ν l ≤ 2500 * ρ ^ ((1 - γ) * t - F.h) := by
  classical
  set L := univ.filter (fun l => (∃ i, 0 < F.p i j ∧ 0 < F.p i l) ∧
      ang F j l ≤ ρ ^ (t : ℝ)) with hL
  set Cs := univ.filter (fun i =>
      InRectangle (F.V i) (F.z j) (F.r j) (5 * ρ ^ (0 : ℝ)) (5 * ρ ^ (t : ℝ)) ∧
      InRectangle (F.A₀ i) (F.w j - F.c j • F.z j) (F.r j) (10 * ρ ^ (0 : ℝ))
        (10 * ρ ^ (t : ℝ))) with hCs
  have hta : (t : ℝ) ≤ a := (Nat.cast_le.mpr ht).trans (Nat.floor_le ha)
  have step1 : ∑ l ∈ L, F.ν l = ∑ i, ∑ l ∈ L, F.p i l := by
    simp_rw [F.col]
    exact sum_comm
  have step2 : ∀ i, ∑ l ∈ L, F.p i l ≤ if i ∈ Cs then F.μ i else 0 := by
    intro i
    split_ifs with hi
    · rw [F.row i]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun l _ _ => F.nonneg i l)
    · apply le_of_eq
      apply sum_eq_zero
      intro l hl
      by_contra hne
      have hpos : 0 < F.p i l := lt_of_le_of_ne (F.nonneg i l) (Ne.symm hne)
      obtain ⟨⟨i₀, hi₀j, hi₀l⟩, hang⟩ := (mem_filter.mp hl).2
      exact hi (mem_filter.mpr ⟨mem_univ _,
        common_rect F hρ hρ1 ha hta hi₀j hi₀l hpos hang⟩)
  have step3 : ∑ i, (if i ∈ Cs then F.μ i else 0) = ∑ i ∈ Cs, F.μ i := by
    rw [sum_ite_mem, univ_inter]
  have hcov := cap_cover (M₁ := 5) (M₂ := 5) (M₃ := 10) (M₄ := 10) F.cap
    (mu_nonneg F) hρ (B := 0) (A := (t : ℝ)) le_rfl (Nat.cast_nonneg _)
    (by linarith) (F.time j).2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    Cs (fun i hi => by
      have h := (mem_filter.mp hi).2
      push_cast
      exact h)
  calc ∑ l ∈ L, F.ν l = ∑ i, ∑ l ∈ L, F.p i l := step1
    _ ≤ ∑ i, (if i ∈ Cs then F.μ i else 0) := sum_le_sum (fun i _ => step2 i)
    _ = ∑ i ∈ Cs, F.μ i := step3
    _ ≤ _ := hcov
    _ = 2500 * ρ ^ ((1 - γ) * t - F.h) := by norm_num

end Levels

end Submission.Obl.br3_near_extremizer_coarse_angle_selection
