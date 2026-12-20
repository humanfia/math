import Mathlib
import ChallengeDeps
import Submission.Obl.geom_core_top
import Submission.Obl.toponly_low_many.Toolkit

set_option linter.unusedVariables false

/-!
# `Submission.Obl.toponly_low_many` — general staircase-plus-top-bin bound

The general claim (P) of `.lot/notes/x0105.md` §2–§3, proved by strong induction on the
number of pieces: for `0 < c`, a nonempty list `T` of positive reals with
`T.sum ≤ 2^(m-1) * c`, and `N = (m-1) + T.length ≤ 2m`,

  `alt (sing m c ++ T) ≥ F (2m - N) * c - (2^(m-1) * c - T.sum)`.

This implies the frozen obligation `Submission.toponly_low_many` at once (the two extra
hypotheses of the frozen statement are not needed).
-/

namespace Submission.Obl.toponly_low_many

noncomputable section

open LiuBangXiangYu
open Submission.Obl.push_step_two
open Submission.Obl.geom_core_top

/-! ## F arithmetic additions -/

lemma F_add (n : ℕ) : F n + F (n + 1) = (2 : ℝ) ^ n := by
  rw [F, F, pow_succ (2 : ℝ) n, pow_succ (-1 : ℝ) n]
  ring

lemma sing_length (m : ℕ) (c : ℝ) : (sing m c).length = m - 1 := by
  unfold sing
  rw [List.length_map, List.length_range]

lemma sing_ge_first {n : ℕ} {d : ℝ} (hd : 0 < d) {x : ℝ} (hx : x ∈ sing n d) : d ≤ x := by
  obtain ⟨j, _, rfl⟩ := sing_mem hx
  have h : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  calc d = d * 1 := by ring
    _ ≤ d * (2 : ℝ) ^ j := mul_le_mul_of_nonneg_left h (le_of_lt hd)

lemma sing_eq_cons {m : ℕ} {c : ℝ} (hm : 2 ≤ m) :
    sing m c = c :: sing (m - 1) (2 * c) := by
  unfold sing
  have h1 : (List.range (m - 1)).map (fun j => c * (2:ℝ)^j)
      = (0 :: List.map Nat.succ (List.range (m-2))).map (fun j => c * (2:ℝ)^j) := by
    rw [show m - 1 = (m - 2) + 1 by omega, List.range_succ_eq_map]
  rw [h1]
  have h2 : (m - 1) - 1 = m - 2 := by omega
  simp only [List.map_cons, List.map_map, Function.comp_def, pow_zero, mul_one, h2]
  congr 1
  apply List.map_congr_left
  intro j _
  rw [pow_succ]
  ring

lemma alt_singleton (x : ℝ) : alt [x] = x := by
  have hsorted : [x].SortedGE := by
    rw [List.sortedGE_iff_pairwise]; simp
  have hp : List.Perm (sortD [x]) [x] := sortD_perm [x]
  have h : sortD [x] = [x] := List.Perm.eq_of_sortedGE (sortD_sorted [x]) hsorted hp
  show altSum (sortD [x]) = x
  rw [h]; simp

lemma alt_sing : ∀ (m : ℕ) (c : ℝ), 0 < c → 1 ≤ m → alt (sing m c) = F (m - 1) * c
  | 0, c, _, h => by omega
  | 1, c, _, _ => by
      have h : sing 1 c = [] := by simp [sing]
      rw [h]
      show altSum (sortD ([] : List ℝ)) = F (1-1) * c
      rw [show (1:ℕ) - 1 = 0 by omega, F_zero]
      simp [sortD]
  | m + 2, c, hc, _ => by
      have h1 : 1 ≤ m + 1 := by omega
      have hs : sing (m + 2) c = sing (m + 1) c ++ [c * (2:ℝ)^m] := by
        have h := sing_succ c (m + 1) h1
        rwa [show m + 1 + 1 = m + 2 by ring, show m + 1 - 1 = m by omega] at h
      rw [hs, alt_append_singleton_of_forall_le]
      · rw [alt_sing (m + 1) c hc h1]
        have hF : F m + F (m + 1) = (2:ℝ)^m := F_add m
        have hm1 : m + 2 - 1 = m + 1 := by omega
        have hm2 : m + 1 - 1 = m := by omega
        rw [hm1, hm2]
        have hc2 : c * (2:ℝ)^m = (F m + F (m+1)) * c := by rw [hF]; ring
        rw [hc2]; ring
      · intro x hx
        have h := sing_le_top (c := c) hc hx
        have hle : (2:ℝ)^((m+1)-2) ≤ (2:ℝ)^m :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hc0 : (0:ℝ) ≤ c := le_of_lt hc
        nlinarith [mul_le_mul_of_nonneg_left hle hc0]

/-! ## Minimum of a nonempty list -/

lemma exists_min : ∀ (L : List ℝ), L ≠ [] → ∃ q, q ∈ L ∧ ∀ x ∈ L, q ≤ x := by
  intro L
  induction L with
  | nil => intro h; exact absurd rfl h
  | cons a t ih =>
      intro _
      rcases t with _ | ⟨b, t'⟩
      · exact ⟨a, by simp, fun x hx => by
          simp only [List.mem_singleton] at hx; subst hx; exact le_rfl⟩
      · have ht : (b :: t') ≠ [] := by simp
        obtain ⟨q, hqmem, hqle⟩ := ih ht
        rcases le_or_gt q a with h' | h'
        · refine ⟨q, List.mem_cons_of_mem _ hqmem, ?_⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact h'
          · exact hqle x hx
        · refine ⟨a, by simp, ?_⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact le_rfl
          · exact le_trans (le_of_lt h') (hqle x hx)

lemma neg_one_pow_add_eq_zero_of_odd {a b : ℕ} (h : Odd (a + b)) :
    (-1 : ℝ) ^ a + (-1 : ℝ) ^ b = 0 := by
  have h1 : (-1 : ℝ) ^ (a + b) = -1 := h.neg_one_pow
  rw [pow_add] at h1
  rcases neg_one_pow_eq_or' a with ha | ha <;> rcases neg_one_pow_eq_or' b with hb | hb
  · rw [ha, hb] at h1; norm_num at h1
  · rw [ha, hb]; norm_num
  · rw [ha, hb]; norm_num
  · rw [ha, hb] at h1; norm_num at h1


/-! ## Claim (P): the staircase-plus-top-bin bound -/

lemma alt_sing_append_aux (N : ℕ) :
    ∀ (m : ℕ) (c : ℝ) (T : List ℝ),
      (m - 1) + T.length = N →
      1 ≤ m → 0 < c → T ≠ [] → (∀ x ∈ T, 0 < x) →
      T.sum ≤ (2 : ℝ) ^ (m - 1) * c →
      (m - 1) + T.length ≤ 2 * m →
      F (2 * m - ((m - 1) + T.length)) * c - ((2 : ℝ) ^ (m - 1) * c - T.sum)
        ≤ alt (sing m c ++ T) := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro m c T hN hm hc hTne hpos hsum hlen
    by_cases hbig : (m - 1) + T.length = 2 * m
    · -- trivial case `N = 2m`
      have hzero : 2 * m - ((m - 1) + T.length) = 0 := by omega
      have hnonneg : ∀ x ∈ sing m c ++ T, 0 ≤ x := by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact le_of_lt (sing_pos hc hx)
        · exact le_of_lt (hpos x hx)
      have halt := alt_nonneg hnonneg
      have hdelta : 0 ≤ (2:ℝ)^(m-1) * c - T.sum := by linarith
      rw [hzero, F_zero]
      linarith
    · -- `N ≤ 2m - 1`
      have hlt : (m - 1) + T.length ≤ 2 * m - 1 := by omega
      have ht1 : 1 ≤ 2 * m - ((m - 1) + T.length) := by omega
      rcases eq_or_lt_of_le hm with hm1 | hm2
      · -- `m = 1`
        obtain rfl : m = 1 := by omega
        have hk1 : T.length = 1 := by
          have h1 : T.length ≤ 1 := by omega
          have h2 : 0 < T.length := by
            cases T with
            | nil => exact absurd rfl hTne
            | cons _ _ => simp
          omega
        obtain ⟨s, rfl⟩ := List.length_eq_one_iff.mp hk1
        have hs1 : sing 1 c = [] := by simp [sing]
        rw [hs1, List.nil_append]
        have harg : 2 * 1 - ((1 - 1) + [s].length) = 1 := by simp
        rw [harg, F_one, alt_singleton]
        have h2 : (2:ℝ)^(1-1) = 1 := by norm_num
        rw [h2]
        simp
      · -- `m ≥ 2`
        have hm2' : 2 ≤ m := hm2
        by_cases hall : ∀ x ∈ T, c ≤ x
        · -- Case A: every piece of the top bin is at least `c`
          have hmin : ∀ x ∈ sing (m - 1) (2 * c) ++ T, c ≤ x := by
            intro x hx
            rcases List.mem_append.mp hx with hx | hx
            · have h := sing_ge_first (show (0:ℝ) < 2*c by positivity) hx
              linarith
            · exact hall x hx
          have hrest_len : (sing (m - 1) (2*c) ++ T).length = N - 1 := by
            rw [List.length_append, sing_length]
            omega
          have halt_eq : alt (sing m c ++ T) =
              alt (sing (m-1) (2*c) ++ T) + (-1:ℝ)^((sing (m-1) (2*c) ++ T).length) * c := by
            rw [sing_eq_cons hm2', List.cons_append]
            have hp : List.Perm (c :: (sing (m-1) (2*c) ++ T)) ((sing (m-1) (2*c) ++ T) ++ [c]) :=
              (List.perm_append_singleton c _).symm
            rw [alt_perm hp, alt_append_min hmin]
          rw [hrest_len] at halt_eq
          have hN' : ((m - 1) - 1) + T.length = N - 1 := by omega
          have hpow : (2:ℝ)^((m-1)-1) * (2*c) = (2:ℝ)^(m-1) * c := by
            have hm1 : m - 1 = ((m - 1) - 1) + 1 := by omega
            calc (2:ℝ)^((m-1)-1) * (2*c) = (2:ℝ)^((m-1)-1) * 2 * c := by ring
              _ = (2:ℝ)^(((m-1)-1)+1) * c := by rw [pow_succ]
              _ = (2:ℝ)^(m-1) * c := by rw [← hm1]
          have hsum' : T.sum ≤ (2:ℝ)^((m-1)-1) * (2*c) := by rw [hpow]; exact hsum
          have hlen' : ((m - 1) - 1) + T.length ≤ 2 * (m - 1) := by omega
          have hih := ih (N-1) (by omega) (m-1) (2*c) T hN' (by omega) (by positivity) hTne hpos hsum' hlen'
          have e1 : 2 * (m - 1) - (((m - 1) - 1) + T.length) =
              (2 * m - ((m - 1) + T.length)) - 1 := by omega
          rw [e1, hpow] at hih
          have hFr := two_mul_F_pred_sub ht1
          have hpar : (-1:ℝ)^(2*m - ((m-1)+T.length)) + (-1:ℝ)^(N-1) = 0 := by
            apply neg_one_pow_add_eq_zero_of_odd
            have h : (2*m - ((m-1)+T.length)) + (N-1) = 2*m - 1 := by omega
            rw [h]
            exact ⟨m-1, by omega⟩
          have key : F (2*m - ((m-1)+T.length) - 1) * (2*c) + (-1:ℝ)^(N-1) * c =
              F (2*m - ((m-1)+T.length)) * c := by
            nlinarith [hFr, hpar, mul_nonneg hc.le (sq_nonneg (1:ℝ))]
          rw [halt_eq]
          linarith [hih, key]
        · -- Case B: some piece of the top bin is below `c`
          push Not at hall
          obtain ⟨q0, hq0mem, hq0lt⟩ := hall
          obtain ⟨q, hqmem, hqle⟩ := exists_min T hTne
          have hqlt : q < c := lt_of_le_of_lt (hqle q0 hq0mem) hq0lt
          by_cases hk1 : T.length = 1
          · -- the top bin is a singleton `[q]`
            obtain ⟨s, rfl⟩ := List.length_eq_one_iff.mp hk1
            have hqs : q = s := by simpa using hqmem
            subst hqs
            have hmin : ∀ x ∈ sing m c, q ≤ x := by
              intro x hx
              linarith [sing_ge_first (d := c) hc hx]
            have halt_eq : alt (sing m c ++ [q]) = F (m-1) * c + (-1:ℝ)^(m-1) * q := by
              rw [alt_append_min hmin, alt_sing m c hc hm, sing_length]
            have hNm : 2 * m - ((m - 1) + [q].length) = m := by
              simp only [List.length_singleton]
              omega
            rw [hNm, halt_eq]
            have hFm : F (m-1) + F m = (2:ℝ)^(m-1) := by
              have h := F_add (m-1)
              rwa [show (m-1) + 1 = m by omega] at h
            have key : 0 ≤ 2 * F (m-1) * c + ((-1:ℝ)^(m-1) - 1) * q := by
              rcases neg_one_pow_eq_or' (m-1) with h | h
              · rw [h]; nlinarith [F_nonneg (m-1), hc]
              · rw [h]
                have h1 : 1 ≤ F (m-1) := one_le_F (by omega)
                nlinarith [hc, hqlt, h1]
            have hqsum : [q].sum = q := by simp
            nlinarith [hFm, key, hqsum]
          · -- the top bin has at least two pieces
            have hk2 : 2 ≤ T.length := by
              have h0 : 0 < T.length := by
                cases T with
                | nil => exact absurd rfl hTne
                | cons _ _ => simp
              omega
            obtain ⟨A, B, hTAB⟩ := List.mem_iff_append.mp hqmem
            set T' := A ++ B with hT'def
            have hT'len : T'.length = T.length - 1 := by
              rw [hT'def, hTAB]
              simp
            have hT'ne : T' ≠ [] := by
              intro h
              have h0 : T'.length = 0 := by simp [h]
              omega
            have hT'mem : ∀ x ∈ T', x ∈ T := by
              intro x hx
              rw [hTAB]
              rw [hT'def] at hx
              rcases List.mem_append.mp hx with hx | hx
              · exact List.mem_append_left _ hx
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ hx)
            have hT'pos : ∀ x ∈ T', 0 < x := fun x hx => hpos x (hT'mem x hx)
            have hqle' : ∀ x ∈ T', q ≤ x := fun x hx => hqle x (hT'mem x hx)
            have hT'sum : T'.sum = T.sum - q := by
              rw [hT'def, hTAB]
              simp [List.sum_append]
              ring
            have hsum' : T'.sum ≤ (2:ℝ)^(m-1) * c := by
              have hqpos : 0 < q := hpos q hqmem
              rw [hT'sum]; linarith
            have hN' : (m - 1) + T'.length = N - 1 := by omega
            have hlen' : (m - 1) + T'.length ≤ 2 * m := by omega
            have hih := ih (N-1) (by omega) m c T' hN' hm hc hT'ne hT'pos hsum' hlen'
            have e1 : 2 * m - ((m - 1) + T'.length) =
                2 * m - ((m - 1) + T.length) + 1 := by omega
            have e2 : (2:ℝ)^(m-1) * c - T'.sum = ((2:ℝ)^(m-1) * c - T.sum) + q := by
              rw [hT'sum]; ring
            rw [e1, e2] at hih
            have halt_eq : alt (sing m c ++ T) =
                alt (sing m c ++ T') + (-1:ℝ)^(N-1) * q := by
              have hpermT : T.Perm (T' ++ [q]) := by
                rw [hTAB, hT'def]
                exact (List.perm_middle (l₁ := A) (l₂ := B)).trans
                  (List.perm_append_singleton q (A ++ B)).symm
              have hperm : (sing m c ++ T).Perm ((sing m c ++ T') ++ [q]) := by
                rw [List.append_assoc]
                exact List.Perm.append_left _ hpermT
              have hmin' : ∀ x ∈ sing m c ++ T', q ≤ x := by
                intro x hx
                rcases List.mem_append.mp hx with hx | hx
                · linarith [sing_ge_first (d := c) hc hx]
                · exact hqle' x hx
              have hlen'' : (sing m c ++ T').length = N - 1 := by
                rw [List.length_append, sing_length]; omega
              rw [alt_perm hperm, alt_append_min hmin', hlen'']
            rw [halt_eq]
            have key : F (2*m - ((m-1)+T.length)) * c - ((2:ℝ)^(m-1)*c - T.sum) ≤
                F (2*m - ((m-1)+T.length) + 1) * c - (((2:ℝ)^(m-1)*c - T.sum) + q) +
                  (-1:ℝ)^(N-1) * q := by
              rcases neg_one_pow_eq_or' (N-1) with h | h
              · rw [h]
                have hd : 0 ≤ F (2*m - ((m-1)+T.length) + 1) - F (2*m - ((m-1)+T.length)) := by
                  have hs := F_succ_ge (2*m - ((m-1)+T.length))
                  linarith
                nlinarith [hc, hd]
              · rw [h]
                have hNodd : Odd (N - 1) := by
                  by_contra hc'
                  rw [Nat.not_odd_iff_even] at hc'
                  rw [Even.neg_one_pow hc'] at h
                  norm_num at h
                obtain ⟨j, hj⟩ := hNodd
                have ht_even : Even (2*m - ((m-1)+T.length)) := by
                  refine ⟨m - j - 1, ?_⟩
                  omega
                have ht2 : 2 ≤ 2*m - ((m-1)+T.length) := by
                  rcases ht_even with ⟨r, hr⟩
                  omega
                have hstep := F_succ_sub_ge_two ht_even ht2
                have hmul : 2 * c ≤ (F (2*m - ((m-1)+T.length) + 1) -
                    F (2*m - ((m-1)+T.length))) * c := by
                  have := mul_le_mul_of_nonneg_right hstep (le_of_lt hc)
                  linarith
                nlinarith [hmul, hqlt]
            linarith [hih, key]

end
end Submission.Obl.toponly_low_many
