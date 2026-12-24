import Mathlib
import ChallengeDeps
import Submission.Obl.geom_core_top
import Submission.Obl.push_step_two
set_option linter.unusedVariables false

/-!
# `Submission.three_lower_one_highthird_allabove`

The (C) regime of `three_lower_one_highthird`: the three pieces of the last bin
all exceed the largest staircase piece `P = 2^(n-2)/(2^(n+1)-1)`.

Write `c = 1/(2^(n+1)-1)` and `F k = (2^k + (-1)^(k+1))/3`.  The bins are

* bins `0..n-2`: one piece each, `c, 2c, ..., 2^(n-2)c = P`;
* bin `n-1`: two pieces `u, v` with `u + v = 2^(n-1)c`;
* bin `n`: `[t1, t2, t3]` with `t1 + t2 + t3 = 2^n c` and each `t_i > P`.

Let `w = max u v`, `w' = min u v`.  The parity form of the alternating sum
splits it exactly into the part above `P` and the part below `P`:

`alt (flatten G) = alt (sing n c ++ [t1,t2,t3,w]) + alt (sing n c ++ [w'])`,

where `alt (sing n c ++ [t1,t2,t3,w]) >= 0` because the four top pieces all
dominate the staircase, and `alt (sing n c ++ [w']) >= F (n-2) c` because
inserting a piece `x <= P` into the staircase never lowers the alternating sum
below `F (n-2) c` (proved by a two-sided induction on `n`).  Finally
`2 * fps = sum + alt` and `sum = 1` turn `alt >= F (n-2) c` into the claim.
-/

namespace Submission.Obl.three_lower_one_highthird_allabove

open Submission.Obl.push_step_two
open Submission.Obl.geom_core_top

/-! ## 1. The staircase value `F` -/

/-- `F k = (2^k + (-1)^(k+1))/3`: the alternating sum of `c, 2c, ..., 2^(k-1)c`. -/
noncomputable def F (k : ℕ) : ℝ := ((2 : ℝ) ^ k + (-1 : ℝ) ^ (k + 1)) / 3

lemma F_zero : F 0 = 0 := by norm_num [F]

lemma F_one : F 1 = 1 := by norm_num [F]

/-- `F k + F (k+1) = 2^k`. -/
lemma F_add_succ (k : ℕ) : F k + F (k + 1) = (2 : ℝ) ^ k := by
  unfold F
  have h1 : (-1 : ℝ) ^ (k + 1 + 1) = -((-1 : ℝ) ^ (k + 1)) := by
    rw [pow_succ]; ring
  have h2 : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by rw [pow_succ]; ring
  rw [h1, h2]
  ring

/-- `2 * F (k+1) + 2 * F k = 2^(k+1)`. -/
lemma F_two (k : ℕ) : 2 * F (k + 1) + 2 * F k = (2 : ℝ) ^ (k + 1) := by
  have h := F_add_succ k
  have h2 : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by rw [pow_succ]; ring
  linarith

/-- `F (k+2) + 2 * F (k+1) + F k = 2^(k+1) + 2^k`. -/
lemma F_three (k : ℕ) : F (k + 2) + 2 * F (k + 1) + F k = (2 : ℝ) ^ (k + 1) + (2 : ℝ) ^ k := by
  have h1 := F_add_succ (k + 1)
  have h2 := F_add_succ k
  linarith

/-! ## 2. Alternating sums: three list lemmas -/

/-- The alternating sum of a list of nonnegative reals is nonnegative. -/
lemma alt_nonneg_of_nonneg (L : List ℝ) (h : ∀ x ∈ L, 0 ≤ x) : 0 ≤ alt L := by
  have h1 := altSum_facts (sortD L) (sortD_sorted L)
    (fun x hx => h x ((sortD_perm L).mem_iff.mp hx))
  exact h1.1

/-- `alt (L ++ [a, b]) = a - b + alt L` when `a ≥ b` and `b` dominates `L`. -/
lemma alt_append_two_of_ge {L : List ℝ} {a b : ℝ} (hab : b ≤ a) (hL : ∀ z ∈ L, z ≤ b) :
    alt (L ++ [a, b]) = a - b + alt L := by
  have hp : List.Perm (L ++ [a, b]) (L ++ ([b] ++ [a])) := by
    refine List.Perm.append_left L ?_
    show List.Perm ([a] ++ [b] : List ℝ) ([b] ++ [a])
    exact List.perm_append_comm
  rw [alt_perm hp, ← List.append_assoc]
  have h1 : alt ((L ++ [b]) ++ [a]) = a - alt (L ++ [b]) := by
    refine alt_append_singleton_of_forall_le ?_
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact le_trans (hL z hz) hab
    · rw [List.mem_singleton] at hz; subst hz; exact hab
  rw [h1, alt_append_singleton_of_forall_le hL]
  ring

/-- A block `Z` of even length whose entries all dominate `L` splits the
alternating sum off. -/
lemma alt_append_block {L Z : List ℝ} (h : ∀ z ∈ Z, ∀ x ∈ L, x ≤ z) (heven : Even Z.length) :
    alt (L ++ Z) = alt Z + alt L := by
  have hqZ : (sortD Z).SortedGE := sortD_sorted Z
  have hqL : (sortD L).SortedGE := sortD_sorted L
  have hsorted : (sortD Z ++ sortD L).SortedGE :=
    sortedGE_append hqZ hqL (fun a ha b hb =>
      h a ((sortD_perm Z).mem_iff.mp ha) b ((sortD_perm L).mem_iff.mp hb))
  have hperm : List.Perm (sortD Z ++ sortD L) (L ++ Z) :=
    (List.Perm.append (sortD_perm Z) (sortD_perm L)).trans List.perm_append_comm
  have heq : sortD (L ++ Z) = sortD Z ++ sortD L :=
    List.Perm.eq_of_sortedGE (sortD_sorted (L ++ Z)) hsorted
      ((sortD_perm (L ++ Z)).trans hperm.symm)
  show altSum (sortD (L ++ Z)) = altSum (sortD Z) + altSum (sortD L)
  rw [heq, altSum_append]
  have hlen : (sortD Z).length = Z.length := (sortD_perm Z).length_eq
  have hsign : (-1 : ℝ) ^ (sortD Z).length = 1 := by
    rw [hlen]; exact heven.neg_one_pow
  rw [hsign, one_mul]

/-! ## 3. The alternating sum of the staircase -/

/-- `alt (c, 2c, ..., 2^(m-2)c) = F (m-1) * c`. -/
lemma alt_sing : ∀ (m : ℕ), 1 ≤ m → ∀ (c : ℝ), 0 < c → alt (sing m c) = F (m - 1) * c := by
  intro m
  induction m with
  | zero => intro h; omega
  | succ k ih =>
    intro hk c hc
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · subst hk0
      have h0 : sing 1 c = [] := by simp [sing]
      have hF : F (1 - 1) = 0 := by rw [show 1 - 1 = 0 by omega]; exact F_zero
      rw [h0, hF, zero_mul]
      simp [alt, sortD]
    · have hk1 : 1 ≤ k := hkpos
      have hs : sing (k + 1) c = sing k c ++ [c * (2 : ℝ) ^ (k - 1)] := sing_succ c k hk1
      have hle : ∀ z ∈ sing k c, z ≤ c * (2 : ℝ) ^ (k - 1) := by
        intro z hz
        have h1 := sing_le_top (m := k) hc hz
        have h2 : (2 : ℝ) ^ (k - 2) ≤ (2 : ℝ) ^ (k - 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        calc z ≤ c * (2 : ℝ) ^ (k - 2) := h1
          _ ≤ c * (2 : ℝ) ^ (k - 1) := mul_le_mul_of_nonneg_left h2 (le_of_lt hc)
      rw [hs, alt_append_singleton_of_forall_le hle, ih hk1 c hc,
        show k + 1 - 1 = k by omega]
      have hF := F_add_succ (k - 1)
      rw [show k - 1 + 1 = k by omega] at hF
      rw [← hF]
      ring

/-! ## 4. Inserting one piece into the staircase -/

/-- Inserting a piece `x` with `0 < x ≤ c * 2^(m-2)` into the staircase
`sing m c` keeps the alternating sum at least `F (m-2) * c`, and at most
`F (m-1) * c + 2 * F (m-2) * c - x`. -/
lemma sing_insert_bounds : ∀ (m : ℕ), 2 ≤ m → ∀ (c : ℝ), 0 < c → ∀ (x : ℝ), 0 < x →
    x ≤ c * (2 : ℝ) ^ (m - 2) →
    (F (m - 2) * c ≤ alt (sing m c ++ [x]) ∧
      alt (sing m c ++ [x]) ≤ F (m - 1) * c + 2 * F (m - 2) * c - x) := (by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm c hc x hx hxP
    rcases Nat.lt_or_ge m 3 with hm2 | hm3
    · -- m = 2
      have hm' : m = 2 := by omega
      subst hm'
      have hsing : sing 2 c = [c] := by simp [sing]
      have hxle : x ≤ c := by simpa using hxP
      have hsort : sortD ([c, x] : List ℝ) = [c, x] := by
        have hS : ([c, x] : List ℝ).SortedGE := by
          rw [List.sortedGE_iff_pairwise]
          exact List.pairwise_cons.mpr ⟨by simp [hxle], by simp⟩
        exact List.Perm.eq_of_sortedGE (sortD_sorted _) hS (sortD_perm _)
      have halt : alt (sing 2 c ++ [x]) = c - x := by
        rw [hsing, List.singleton_append]
        show altSum (sortD ([c, x] : List ℝ)) = c - x
        rw [hsort]
        simp [altSum]
      rw [halt]
      constructor
      · rw [F_zero]; linarith
      · rw [show 2 - 2 = 0 by omega, show 2 - 1 = 1 by omega, F_zero, F_one]
        linarith
    · -- m ≥ 3
      have hm1 : 1 ≤ m - 1 := by omega
      have hm1' : 2 ≤ m - 1 := by omega
      set P : ℝ := c * (2 : ℝ) ^ (m - 2) with hPdef
      set P' : ℝ := c * (2 : ℝ) ^ (m - 3) with hP'def
      have hsig : sing m c = sing (m - 1) c ++ [P] := by
        have hs := sing_succ c (m - 1) hm1
        rw [show m - 1 + 1 = m by omega, show m - 1 - 1 = m - 2 by omega] at hs
        rw [hs, hPdef]
      have hle' : ∀ z ∈ sing (m - 1) c, z ≤ P' := by
        intro z hz
        have h1 := sing_le_top (m := m - 1) hc hz
        rw [show m - 1 - 2 = m - 3 by omega] at h1
        rw [hP'def]; exact h1
      have hP'P : P' ≤ P := by
        rw [hPdef, hP'def]
        have h2 : (2 : ℝ) ^ (m - 3) ≤ (2 : ℝ) ^ (m - 2) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        exact mul_le_mul_of_nonneg_left h2 (le_of_lt hc)
      by_cases hcase : P' ≤ x
      · -- ===== Case A: the piece is at least half the top of the staircase =====
        have hsplit : alt (sing m c ++ [x]) = P - x + alt (sing (m - 1) c) := by
          rw [hsig, List.append_assoc]
          show alt (sing (m - 1) c ++ [P, x]) = P - x + alt (sing (m - 1) c)
          rw [alt_append_two_of_ge (L := sing (m - 1) c) (a := P) (b := x)
            (by rw [hPdef]; exact hxP) (fun z hz => le_trans (hle' z hz) hcase)]
        have hsingalt : alt (sing (m - 1) c) = F (m - 2) * c := by
          have h := alt_sing (m - 1) hm1 c hc
          rwa [show m - 1 - 1 = m - 2 by omega] at h
        rw [hsplit, hsingalt]
        constructor
        · have hxP' : x ≤ P := by rw [hPdef]; exact hxP
          linarith
        · have hF := F_add_succ (m - 2)
          rw [show m - 2 + 1 = m - 1 by omega] at hF
          have hPval : P = F (m - 1) * c + F (m - 2) * c := by
            rw [hPdef, ← hF]; ring
          rw [hPval]
          linarith
      · -- ===== Case B: the piece is below half the top of the staircase =====
        simp only [not_le] at hcase
        have hxP'' : x ≤ c * (2 : ℝ) ^ (m - 1 - 2) := by
          rw [show m - 1 - 2 = m - 3 by omega, ← hP'def]
          exact le_of_lt hcase
        obtain ⟨ihL, ihU⟩ := ih (m - 1) (by omega) hm1' c hc x hx hxP''
        rw [show m - 1 - 2 = m - 3 by omega] at ihL ihU
        rw [show m - 1 - 1 = m - 2 by omega] at ihU
        have hsplit : alt (sing m c ++ [x]) = P - alt (sing (m - 1) c ++ [x]) := by
          rw [hsig, List.append_assoc]
          have hp : List.Perm (sing (m - 1) c ++ ([P] ++ [x]))
              (sing (m - 1) c ++ ([x] ++ [P])) :=
            List.Perm.append_left _ (List.perm_append_comm (l₁ := [P]) (l₂ := [x]))
          rw [alt_perm hp, ← List.append_assoc]
          rw [alt_append_singleton_of_forall_le]
          intro z hz
          rcases List.mem_append.mp hz with hz | hz
          · exact le_trans (hle' z hz) hP'P
          · rw [List.mem_singleton] at hz; subst hz; exact le_trans (le_of_lt hcase) hP'P
        rw [hsplit]
        constructor
        · have h2 := F_two (m - 3)
          rw [show m - 3 + 1 = m - 2 by omega] at h2
          have hPval : P = 2 * (F (m - 2) * c) + 2 * (F (m - 3) * c) := by
            rw [hPdef, ← h2]; ring
          linarith
        · have h3 := F_three (m - 3)
          rw [show m - 3 + 2 = m - 1 by omega, show m - 3 + 1 = m - 2 by omega] at h3
          have hP'val : P' = F (m - 1) * c + 2 * (F (m - 2) * c) + F (m - 3) * c - P := by
            rw [hPdef, hP'def]
            have h3' : F (m - 1) * c + 2 * (F (m - 2) * c) + F (m - 3) * c
                = (2 : ℝ) ^ (m - 2) * c + (2 : ℝ) ^ (m - 3) * c := by
              have e : F (m - 1) * c + 2 * (F (m - 2) * c) + F (m - 3) * c
                  = (F (m - 1) + 2 * F (m - 2) + F (m - 3)) * c := by ring
              rw [e, h3]; ring
            rw [h3']
            ring
          linarith
  )

end Submission.Obl.three_lower_one_highthird_allabove

open LiuBangXiangYu Submission.Obl.three_lower_one_highthird_allabove
open Submission.Obl.push_step_two Submission.Obl.geom_core_top

/-- The frozen obligation. -/
theorem Submission.three_lower_one_highthird_allabove : ∀ (n : ℕ), 0 < n + 1 → ∀ (G : Fin (n + 1) → List ℝ) (t1 t2 t3 : ℝ), (∀ (j : Fin (n + 1)), (G j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ (n + 1) - 1)) → (∀ (j : Fin (n + 1)) (x : ℝ), x ∈ G j → 0 < x) → (List.ofFn G).flatten.length ≤ 2 * (n + 1) - 1 → (∀ (j : Fin (n + 1)), (j : ℕ) = n → 3 ≤ (G j).length) → (∃ (j : Fin (n + 1)), (j : ℕ) < n ∧ 2 ≤ (G j).length) → (∀ (j : Fin (n + 1)), (j : ℕ) = n → (G j).length = 3) → (∀ (j : Fin (n + 1)), (j : ℕ) < n - 1 → (G j).length = 1) → (∀ (j : Fin (n + 1)), (j : ℕ) = n - 1 → (G j).length = 2) → (∀ (m' : ℕ), 0 < m' → m' < n + 1 → ∀ (G' : Fin m' → List ℝ), (∀ (j : Fin m'), (G' j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ m' - 1)) → (∀ (j : Fin m') (x : ℝ), x ∈ G' j → 0 < x) → (List.ofFn G').flatten.length ≤ 2 * m' - 1 → (1 + ((2 : ℝ) ^ (2 * m' - (List.ofFn G').flatten.length) + (-1 : ℝ) ^ (2 * m' - (List.ofFn G').flatten.length - 1)) / (3 * ((2 : ℝ) ^ m' - 1))) / 2 ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G').flatten) → G (Fin.last n) = [t1, t2, t3] → 2 * max (min t1 t2) (min (max t1 t2) t3) < (2 : ℝ) ^ n / ((2 : ℝ) ^ (n + 1) - 1) - ((2 : ℝ) ^ (n - 2) + 2 * (-1 : ℝ) ^ (n - 2)) / (3 * ((2 : ℝ) ^ (n + 1) - 1)) → (2 : ℝ) ^ (n - 2) / ((2 : ℝ) ^ (n + 1) - 1) < t3 → (2 : ℝ) ^ (n - 2) / ((2 : ℝ) ^ (n + 1) - 1) < min (min t1 t2) t3 → (1 + ((2 : ℝ) ^ (2 * (n + 1) - (List.ofFn G).flatten.length) + (-1 : ℝ) ^ (2 * (n + 1) - (List.ofFn G).flatten.length - 1)) / (3 * ((2 : ℝ) ^ (n + 1) - 1))) / 2 ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G).flatten := by
  intro n hn1 G t1 t2 t3 hsum hpos hlen h3 hex htop3 hsingle htwo h_all hlast hmid ht3 hmin
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · -- n = 0 contradicts the two length hypotheses on the single bin
    subst hn0
    have h1 : 3 ≤ (G (Fin.last 0)).length := h3 (Fin.last 0) (by simp)
    have h2 : (G (Fin.last 0)).length = 2 := htwo (Fin.last 0) (by simp)
    omega
  · -- n ≥ 1
    set D : ℝ := (2 : ℝ) ^ (n + 1) - 1 with hDdef
    have hDpos : 0 < D := by
      rw [hDdef]
      have h2 : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by rw [pow_succ]; ring
      have h3' : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      nlinarith
    set c : ℝ := D⁻¹ with hcdef
    have hcpos : 0 < c := by rw [hcdef]; exact inv_pos.mpr hDpos
    set Lf : List ℝ := (List.ofFn G).flatten with hLfdef
    -- restrict to the first `n` bins
    set Gr : Fin n → List ℝ := fun i => G (Fin.castSucc i) with hGrdef
    have hGrsingle : ∀ i : Fin n, (i : ℕ) < n - 1 → Gr i = [(2 : ℝ) ^ (i : ℕ) * c] := by
      intro i hi
      have hlen1 : (Gr i).length = 1 := by
        rw [hGrdef]
        exact hsingle (Fin.castSucc i) (by simpa using hi)
      obtain ⟨y, hy⟩ := List.length_eq_one_iff.mp hlen1
      have hysum : y = (2 : ℝ) ^ (i : ℕ) * c := by
        have h := hsum (Fin.castSucc i)
        have h' : (Gr i).sum = (2 : ℝ) ^ (i : ℕ) / D := by
          rw [hDdef]
          simpa [hGrdef] using h
        rw [hy] at h'
        simp only [List.sum_cons, List.sum_nil, add_zero] at h'
        rw [div_eq_mul_inv] at h'
        rw [hcdef]
        linarith
      rw [hy, hysum]
    have hflat1 : (List.ofFn Gr).flatten = sing n c ++ Gr ⟨n - 1, by omega⟩ :=
      ofFn_flatten_sing n hnpos c Gr ⟨n - 1, by omega⟩ (by simp) hGrsingle
    have hdec : List.ofFn G = List.ofFn Gr ++ [G (Fin.last n)] := List.ofFn_succ_last
    have hflatL : Lf = sing n c ++ Gr ⟨n - 1, by omega⟩ ++ [t1, t2, t3] := by
      rw [hLfdef, hdec, List.flatten_append, List.flatten_singleton, hflat1, hlast]
    -- bin `n-1` has two entries
    have hlen2 : (Gr ⟨n - 1, by omega⟩).length = 2 := by
      rw [hGrdef]
      exact htwo ⟨n - 1, by omega⟩ rfl
    obtain ⟨u, v, huv⟩ := List.length_eq_two.mp hlen2
    have hu_mem : u ∈ Gr ⟨n - 1, by omega⟩ := by rw [huv]; simp
    have hv_mem : v ∈ Gr ⟨n - 1, by omega⟩ := by rw [huv]; simp
    have hu_pos : 0 < u :=
      hpos (Fin.castSucc ⟨n - 1, by omega⟩) u hu_mem
    have hv_pos : 0 < v :=
      hpos (Fin.castSucc ⟨n - 1, by omega⟩) v hv_mem
    have huv_sum : u + v = (2 : ℝ) ^ (n - 1) * c := by
      have h := hsum (Fin.castSucc ⟨n - 1, by omega⟩)
      have hG : Gr ⟨n - 1, by omega⟩ = [u, v] := huv
      have h' : (Gr ⟨n - 1, by omega⟩).sum = (2 : ℝ) ^ (n - 1) / D := by
        rw [hDdef]
        simpa [hGrdef] using h
      rw [hG] at h'
      simp only [List.sum_cons, List.sum_nil, add_zero] at h'
      rw [div_eq_mul_inv] at h'
      rw [hcdef]
      linarith
    have ht_sum : t1 + t2 + t3 = (2 : ℝ) ^ n * c := by
      have h := hsum (Fin.last n)
      rw [hlast] at h
      simp only [List.sum_cons, List.sum_nil, add_zero, Fin.val_last] at h
      rw [hDdef, div_eq_mul_inv] at h
      rw [hcdef]
      linarith
    -- the length of the flattening is `n + 4`, so `n ≥ 3`
    have hsing_len : (sing n c).length = n - 1 := by simp [sing]
    have hLflen : Lf.length = n + 4 := by
      rw [hflatL, huv]
      simp only [List.length_append, List.length_cons, List.length_nil, hsing_len]
      omega
    have hn3 : 3 ≤ n := by
      have h := hlen
      rw [hLflen] at h
      omega
    -- `Pv` is the staircase threshold
    set Pv : ℝ := c * (2 : ℝ) ^ (n - 2) with hPvdef
    have hmin' : Pv < min (min t1 t2) t3 := by
      rw [hPvdef, hcdef, hDdef, mul_comm]
      simpa [div_eq_mul_inv] using hmin
    have ht1_gt : Pv < t1 :=
      lt_of_lt_of_le hmin' (le_trans (min_le_left _ _) (min_le_left _ _))
    have ht2_gt : Pv < t2 :=
      lt_of_lt_of_le hmin' (le_trans (min_le_left _ _) (min_le_right _ _))
    have ht3_gt : Pv < t3 := lt_of_lt_of_le hmin' (min_le_right _ _)
    have hPv_pos : 0 < Pv := by
      rw [hPvdef]
      exact mul_pos hcpos (by positivity)
    -- the two pieces of bin `n-1`
    set wv : ℝ := max u v with hwvdef
    set wv' : ℝ := min u v with hwv'def
    have hminmax : wv' + wv = u + v := by
      rw [hwvdef, hwv'def]; exact min_add_max u v
    have hle_max : wv' ≤ wv := by rw [hwvdef, hwv'def]; exact min_le_max
    have hwv'_pos : 0 < wv' := by rw [hwv'def]; exact lt_min hu_pos hv_pos
    have h2P : (2 : ℝ) ^ (n - 1) * c = 2 * (c * (2 : ℝ) ^ (n - 2)) := by
      rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]; ring
    have hwv'_le : wv' ≤ c * (2 : ℝ) ^ (n - 2) := by
      have h : wv' ≤ (u + v) / 2 := by linarith
      rw [huv_sum, h2P] at h
      linarith
    have hwv_ge : c * (2 : ℝ) ^ (n - 2) ≤ wv := by
      have h : (u + v) / 2 ≤ wv := by linarith
      rw [huv_sum, h2P] at h
      linarith
    -- the four top pieces dominate the staircase
    have htop_ge : ∀ z ∈ [t1, t2, t3, wv], ∀ y ∈ sing n c ++ [wv'], y ≤ z := by
      intro z hz y hy
      have hzP : Pv ≤ z := by
        rcases List.mem_cons.mp hz with rfl | hz
        · linarith
        rcases List.mem_cons.mp hz with rfl | hz
        · linarith
        rcases List.mem_cons.mp hz with rfl | hz
        · linarith
        · rw [List.mem_singleton] at hz; subst hz; exact hwv_ge
      have hyP : y ≤ Pv := by
        rcases List.mem_append.mp hy with hy | hy
        · rw [hPvdef]
          exact sing_le_top (m := n) hcpos hy
        · rw [List.mem_singleton] at hy; subst hy
          rw [hPvdef]; exact hwv'_le
      linarith
    have htopP : ∀ z ∈ [t1, t2, t3, wv], Pv ≤ z := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · linarith
      rcases List.mem_cons.mp hz with rfl | hz
      · linarith
      rcases List.mem_cons.mp hz with rfl | hz
      · linarith
      · rw [List.mem_singleton] at hz; subst hz; exact hwv_ge
    have hfour_nonneg : 0 ≤ alt [t1, t2, t3, wv] := by
      refine alt_nonneg_of_nonneg _ ?_
      intro z hz
      linarith [htopP z hz, hPv_pos]
    -- the block splits off
    have hblock : alt ((sing n c ++ [wv']) ++ [t1, t2, t3, wv])
        = alt [t1, t2, t3, wv] + alt (sing n c ++ [wv']) :=
      alt_append_block htop_ge (show Even [t1, t2, t3, wv].length from ⟨2, by norm_num⟩)
    -- reorder the last-bin pieces: `[u, v]` to `[w', w]`, then move `w` to the end
    have hperm1 : List.Perm (sing n c ++ [u, v] ++ [t1, t2, t3])
        (sing n c ++ [wv', wv] ++ [t1, t2, t3]) := by
      refine List.Perm.append_right [t1, t2, t3] ?_
      refine List.Perm.append_left (sing n c) ?_
      rcases le_total u v with hle | hle
      · have h1 : wv' = u := by rw [hwv'def]; exact min_eq_left hle
        have h2 : wv = v := by rw [hwvdef]; exact max_eq_right hle
        rw [h1, h2]
      · have h1 : wv' = v := by rw [hwv'def]; exact min_eq_right hle
        have h2 : wv = u := by rw [hwvdef]; exact max_eq_left hle
        rw [h1, h2]
        exact (List.Perm.swap u v []).symm
    have hperm2 : List.Perm (sing n c ++ [wv', wv] ++ [t1, t2, t3])
        (sing n c ++ [wv'] ++ [t1, t2, t3, wv]) := by
      have h3 : List.Perm ([wv', wv] ++ [t1, t2, t3]) ([wv'] ++ ([t1, t2, t3] ++ [wv])) := by
        have h4 : List.Perm (wv :: [t1, t2, t3]) ([t1, t2, t3] ++ [wv]) :=
          (List.perm_append_singleton wv [t1, t2, t3]).symm
        simpa using List.Perm.cons wv' h4
      have h5 := List.Perm.append (List.Perm.refl (sing n c)) h3
      simpa [List.append_assoc, List.cons_append, List.nil_append] using h5
    -- the alternating sum of `Lf` is at least `F (n-2) * c`
    have hkey := sing_insert_bounds n (by omega) c hcpos wv' hwv'_pos hwv'_le
    have haltL : F (n - 2) * c ≤ alt Lf := by
      rw [hflatL, huv, alt_perm hperm1, alt_perm hperm2, hblock]
      linarith [hkey.1, hfour_nonneg]
    -- the sum of `Lf` is `1`
    have hsing_sum : (sing n c).sum = c * ((2 : ℝ) ^ (n - 1) - 1) :=
      sum_sing n c hnpos
    have hsumL : Lf.sum = 1 := by
      rw [hflatL, huv]
      have e1 : ((sing n c ++ [u, v]) ++ [t1, t2, t3]).sum
          = (sing n c).sum + (u + v) + (t1 + t2 + t3) := by
        simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero]
        ring
      rw [e1, hsing_sum, huv_sum, ht_sum]
      have hc1 : c * ((2 : ℝ) ^ (n + 1) - 1) = 1 := by
        rw [hcdef, hDdef, inv_mul_cancel₀ (ne_of_gt hDpos)]
      have hp1 : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by rw [pow_succ]; ring
      have hp2 : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega]
        rw [pow_succ]; ring
      have key : c * ((2 : ℝ) ^ (n - 1) - 1) + (2 : ℝ) ^ (n - 1) * c + (2 : ℝ) ^ n * c
          = c * ((2 : ℝ) ^ (n + 1) - 1) := by
        rw [hp1, hp2]; ring_nf
      rw [key, hc1]
    -- turn the bound on `alt` into the claim
    have hmul := two_mul_firstPlayerShare Lf
    rw [hsumL] at hmul
    have hfps : firstPlayerShare Lf = (1 + alt Lf) / 2 := by linarith
    have hexp1 : 2 * (n + 1) - Lf.length = n - 2 := by rw [hLflen]; omega
    have hexp2 : 2 * (n + 1) - Lf.length - 1 = n - 3 := by rw [hexp1]; omega
    have hsign : (-1 : ℝ) ^ (n - 3) = (-1 : ℝ) ^ (n - 1) := by
      rw [show n - 1 = (n - 3) + 2 by omega, pow_add]; ring
    have hnum : (2 : ℝ) ^ (n - 2) + (-1 : ℝ) ^ (n - 1) = 3 * F (n - 2) := by
      unfold F
      have e : (-1 : ℝ) ^ (n - 2 + 1) = -((-1 : ℝ) ^ (n - 2)) := by rw [pow_succ]; ring
      rw [show n - 1 = n - 2 + 1 by omega, e]
      ring
    have hfrac : ((2 : ℝ) ^ (n - 2) + (-1 : ℝ) ^ (n - 3)) / (3 * D) = F (n - 2) * c := by
      rw [hsign, hnum]
      have hDne : D ≠ 0 := ne_of_gt hDpos
      have h3 : (3 : ℝ) ≠ 0 := by norm_num
      rw [hcdef]
      field_simp
    rw [hexp2, hexp1]
    rw [hfrac, hfps]
    linarith
