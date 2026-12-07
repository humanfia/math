import Mathlib
import ChallengeDeps
import Submission.Obl.push_step_two
import Submission.Obl.core_sorted_many
import Submission.Obl.toponly_all_ge
set_option linter.unusedVariables false

/-!
# `Submission.smallestlow_all_pieces_ge_c`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.smallestlow_all_pieces_ge_c`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/smallestlow_all_pieces_ge_c/`
belong to this obligation.

Strategy (the peel regime): with `c = 1/(2^(n+1)-1)` every piece is at least `c`,
the bins are `[2^j c]` (`j < n-1`), `[u,v]` (`u+v = 2^(n-1) c`) and `[t1,t2,t3]`.
The bottom piece `c` is a global minimum, so flatten `G = c :: L1`; `L1` is twice a
level-`n` configuration `G'` (halve every entry and rescale), to which the induction
hypothesis `IH` applies when `n ≥ 4`. Since `c` is a minimum, appending it changes the
first-player share by `c` exactly when `|L1|` is even, and the arithmetic closes
exactly. For `n = 3` the length `|L1| = 6` is even and the alternating sum of `L1` is
nonnegative, which gives the same bound.
-/

namespace Submission.Obl.smallestlow_all_pieces_ge_c

open LiuBangXiangYu
open Submission.Obl.push_step_two
open scoped BigOperators

noncomputable section

/-- Length of a flattened `ofFn`: the sum of the lengths. -/
lemma length_flatten_ofFn : ∀ {m : ℕ} (F : Fin m → List ℝ),
    (List.ofFn F).flatten.length = Finset.univ.sum (fun j : Fin m => (F j).length)
  | 0, F => by simp
  | m + 1, F => by
      rw [List.ofFn_succ, List.flatten_cons, List.length_append, Fin.sum_univ_succ,
        length_flatten_ofFn (fun i : Fin m => F i.succ)]

/-- If every entry of an `ofFn`-list of lists is a singleton, the flatten has length `k`. -/
lemma length_flatten_ofFn_singletons : ∀ {k : ℕ} (F : Fin k → List ℝ),
    (∀ i, (F i).length = 1) → (List.ofFn F).flatten.length = k
  | 0, F, _ => by simp
  | k + 1, F, h => by
      rw [List.ofFn_succ, List.flatten_cons, List.length_append, h 0,
        length_flatten_ofFn_singletons (fun i : Fin k => F i.succ) (fun i => h i.succ)]
      omega

/-- A list of `k+2` bins whose first `k` bins are singletons and whose last two bins
have lengths 2 and 3 flattens to `k+5` pieces. -/
lemma length_flatten_ofFn_three {k : ℕ} (F : Fin (k + 2) → List ℝ)
    (h1 : ∀ i : Fin (k + 2), (i : ℕ) < k → (F i).length = 1)
    (h2 : (F ⟨k, by omega⟩).length = 2)
    (h3 : (F ⟨k + 1, by omega⟩).length = 3) :
    (List.ofFn F).flatten.length = k + 5 := by
  rw [List.ofFn_succ_last, List.flatten_append, List.length_append,
    List.ofFn_succ_last, List.flatten_append, List.length_append]
  simp only [List.flatten_singleton]
  have e3 : (Fin.last (k + 1) : Fin (k + 2)) = ⟨k + 1, by omega⟩ := by
    ext; simp [Fin.val_last]
  have e2 : (Fin.castSucc (Fin.last k) : Fin (k + 2)) = ⟨k, by omega⟩ := by
    ext; simp [Fin.val_last, Fin.val_castSucc]
  rw [e3, h3, e2, h2]
  have hrest : ∀ i : Fin k, ((F (Fin.castSucc (Fin.castSucc i))).length = 1) := by
    intro i
    exact h1 _ (by simp)
  rw [length_flatten_ofFn_singletons (fun i : Fin k => F (Fin.castSucc (Fin.castSucc i))) hrest]

end

end Submission.Obl.smallestlow_all_pieces_ge_c

open LiuBangXiangYu Submission.Obl.push_step_two
open Submission.Obl.core_sorted_many (last_le_alt)
open Submission.Obl.toponly_all_ge (fps_perm firstPlayerShare_append_singleton_of_forall_ge
  altSum_eq_alternatingSum sum_flatten_ofFn geom_sum_two_fin)
open Submission.Obl.smallestlow_all_pieces_ge_c

theorem Submission.smallestlow_all_pieces_ge_c : ∀ (n : ℕ), 0 < n + 1 → ∀ (G : Fin (n + 1) → List ℝ) (t1 t2 t3 : ℝ), (∀ (j : Fin (n + 1)), (G j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ (n + 1) - 1)) → (∀ (j : Fin (n + 1)) (x : ℝ), x ∈ G j → 0 < x) → (List.ofFn G).flatten.length ≤ 2 * (n + 1) - 1 → (∀ (j : Fin (n + 1)), (j : ℕ) = n → 3 ≤ (G j).length) → (∃ (j : Fin (n + 1)), (j : ℕ) < n ∧ 2 ≤ (G j).length) → (∀ (j : Fin (n + 1)), (j : ℕ) = n → (G j).length = 3) → (∀ (j : Fin (n + 1)), (j : ℕ) < n - 1 → (G j).length = 1) → (∀ (j : Fin (n + 1)), (j : ℕ) = n - 1 → (G j).length = 2) → (∀ (m' : ℕ), 0 < m' → m' < n + 1 → ∀ (G' : Fin m' → List ℝ), (∀ (j : Fin m'), (G' j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ m' - 1)) → (∀ (j : Fin m') (x : ℝ), x ∈ G' j → 0 < x) → (List.ofFn G').flatten.length ≤ 2 * m' - 1 → (1 + ((2 : ℝ) ^ (2 * m' - (List.ofFn G').flatten.length) + (-1 : ℝ) ^ (2 * m' - (List.ofFn G').flatten.length - 1)) / (3 * ((2 : ℝ) ^ m' - 1))) / 2 ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G').flatten) → G (Fin.last n) = [t1, t2, t3] → 2 * max (min t1 t2) (min (max t1 t2) t3) < (2 : ℝ) ^ n / ((2 : ℝ) ^ (n + 1) - 1) - ((2 : ℝ) ^ (n - 2) + 2 * (-1 : ℝ) ^ (n - 2)) / (3 * ((2 : ℝ) ^ (n + 1) - 1)) → (2 : ℝ) ^ (n - 2) / ((2 : ℝ) ^ (n + 1) - 1) < t3 → min (min t1 t2) t3 ≤ (2 : ℝ) ^ (n - 2) / ((2 : ℝ) ^ (n + 1) - 1) → (∀ (j : Fin (n + 1)) (x : ℝ), x ∈ G j → 1 / ((2 : ℝ) ^ (n + 1) - 1) ≤ x) → (1 + ((2 : ℝ) ^ (2 * (n + 1) - (List.ofFn G).flatten.length) + (-1 : ℝ) ^ (2 * (n + 1) - (List.ofFn G).flatten.length - 1)) / (3 * ((2 : ℝ) ^ (n + 1) - 1))) / 2 ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G).flatten := by
  intro n _ G t1 t2 t3 hsum hpos hlen htop3ge hex htop3 hsingle htwo IH hlast hb ht3 hmin hge
  by_cases hn : 2 ≤ n
  · -- main case: `n = k + 2`
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    -- ### The denominators
    have hDpos : 0 < (2 : ℝ) ^ ((k + 2) + 1) - 1 := by
      have h2 : (2 : ℝ) ^ ((k + 2) + 1) = (2 : ℝ) ^ (k + 2) * 2 := pow_succ _ _
      have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 2) := one_le_pow₀ (by norm_num)
      rw [h2]; nlinarith
    have hD1pos : 0 < (2 : ℝ) ^ (k + 2) - 1 := by
      have h2 : (2 : ℝ) ^ (k + 2) = (2 : ℝ) ^ (k + 1) * 2 := pow_succ _ _
      have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
      rw [h2]; nlinarith
    set D : ℝ := (2 : ℝ) ^ ((k + 2) + 1) - 1 with hDdef
    have hDpos' : 0 < D := hDdef ▸ hDpos
    set c : ℝ := 1 / D with hcdef
    set D1 : ℝ := (2 : ℝ) ^ (k + 2) - 1 with hD1def
    have hD1pos' : 0 < D1 := hD1def ▸ hD1pos
    set s : ℝ := D / D1 with hsdef
    have hcpos : 0 < c := by rw [hcdef]; positivity
    have hspos : 0 < s := by rw [hsdef]; exact div_pos hDpos' hD1pos'
    have hsne : s ≠ 0 := ne_of_gt hspos
    have hcs : c * s = 1 / D1 := by
      rw [hcdef, hsdef]; field_simp
    -- ### The bins
    have hG0 : G 0 = [c] := by
      have hlt : ((0 : Fin ((k + 2) + 1)) : ℕ) < (k + 2) - 1 := by simp
      have hlen1 : (G 0).length = 1 := hsingle 0 hlt
      obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen1
      have hsum0 : a = c := by
        have h := hsum 0
        rw [ha] at h
        simp only [List.sum_singleton] at h
        rw [h, hcdef, hDdef]
        norm_num
      rw [ha, hsum0]
    -- `F` is the list of bins `1, …, n`; `L1` its flatten; `Q` the whole flatten.
    set F : Fin (k + 2) → List ℝ := fun i => G (Fin.succ i) with hFdef
    set L1 : List ℝ := (List.ofFn F).flatten with hL1def
    have hQ : (List.ofFn G).flatten = c :: L1 := by
      rw [List.ofFn_succ]
      have hfun : (fun i : Fin (k + 2) => G i.succ) = F := by rw [hFdef]
      rw [hfun]
      simp [List.flatten_cons, hL1def, hG0]
    have hL1len : L1.length = k + 5 := by
      rw [hL1def]
      apply length_flatten_ofFn_three F
      · intro i hi
        simp only [hFdef]
        apply hsingle
        simp only [Fin.val_succ]
        omega
      · simp only [hFdef]
        apply htwo
        simp [Fin.val_succ]
      · simp only [hFdef]
        apply htop3
        simp [Fin.val_succ]
    have hQlen : (List.ofFn G).flatten.length = k + 6 := by
      rw [hQ, List.length_cons, hL1len]
    have hk1 : 1 ≤ k := by
      have h := hlen
      rw [hQlen] at h
      omega
    have hQpos : ∀ x ∈ (List.ofFn G).flatten, 0 < x := by
      intro x hx
      rw [List.mem_flatten] at hx
      obtain ⟨bs, hbs, hxb⟩ := hx
      rw [List.mem_ofFn] at hbs
      obtain ⟨j, rfl⟩ := hbs
      exact hpos j x hxb
    have hQge : ∀ x ∈ (List.ofFn G).flatten, c ≤ x := by
      intro x hx
      rw [List.mem_flatten] at hx
      obtain ⟨bs, hbs, hxb⟩ := hx
      rw [List.mem_ofFn] at hbs
      obtain ⟨j, rfl⟩ := hbs
      exact hge j x hxb
    have hL1ge : ∀ x ∈ L1, c ≤ x := by
      intro x hx
      rw [hL1def, List.mem_flatten] at hx
      obtain ⟨bs, hbs, hxb⟩ := hx
      rw [List.mem_ofFn] at hbs
      obtain ⟨i, rfl⟩ := hbs
      exact hge (Fin.succ i) x hxb
    have hsumQ : (List.ofFn G).flatten.sum = 1 := by
      rw [sum_flatten_ofFn]
      have hb : ∀ j : Fin ((k + 2) + 1), (G j).sum = (2 : ℝ) ^ (j : ℕ) * c := by
        intro j
        rw [hsum j, hcdef, hDdef]
        simp only [div_eq_mul_inv, one_div]
        ring
      simp only [hb]
      rw [← Finset.sum_mul, geom_sum_two_fin ((k + 2) + 1), hcdef, hDdef, mul_one_div]
      exact div_self (ne_of_gt hDpos)
    by_cases hk : k = 1
    · -- ### `n = 3`
      subst hk
      have halt : c ≤ alt (List.ofFn G).flatten := by
        have hls : (sortD (List.ofFn G).flatten).SortedGE := sortD_sorted _
        have hodd : (sortD (List.ofFn G).flatten).length % 2 = 1 := by
          rw [List.Perm.length_eq (sortD_perm _), hQlen]
        have hne : sortD (List.ofFn G).flatten ≠ [] := by
          intro h
          rw [h] at hodd
          simp at hodd
        have hlast : (sortD (List.ofFn G).flatten).getLast?
            = some ((sortD (List.ofFn G).flatten).getLast hne) :=
          List.getLast?_eq_getLast_of_ne_nil hne
        have hmem : (sortD (List.ofFn G).flatten).getLast hne
            ∈ sortD (List.ofFn G).flatten := List.getLast_mem hne
        have hcx : c ≤ (sortD (List.ofFn G).flatten).getLast hne :=
          hQge _ ((sortD_perm _).mem_iff.mp hmem)
        have hle := last_le_alt _ hls hodd _ hlast
        show c ≤ alt (List.ofFn G).flatten
        rw [show alt (List.ofFn G).flatten = altSum (sortD (List.ofFn G).flatten) from rfl,
          altSum_eq_alternatingSum]
        exact le_trans hcx hle
      have hDval : D = 15 := by
        rw [hDdef]
        norm_num
      have hcval : c = 1 / 15 := by
        rw [hcdef, hDval]
      have h1 := two_mul_firstPlayerShare (List.ofFn G).flatten
      rw [hsumQ] at h1
      rw [hcval] at halt
      have e1 : 2 * (1 + 2 + 1) - (List.ofFn G).flatten.length = 1 := by rw [hQlen]
      have e2 : 2 * (1 + 2 + 1) - (List.ofFn G).flatten.length - 1 = 0 := by rw [hQlen]
      rw [e2, e1, hDval]
      have hLHS : (1 + ((2 : ℝ) ^ (1 : ℕ) + (-1 : ℝ) ^ (0 : ℕ)) / (3 * (15 : ℝ))) / 2 = 8 / 15 := by
        norm_num
      rw [hLHS]
      linarith
    · -- ### `n ≥ 4`
      have hk2 : 2 ≤ k := by omega
      -- the level-`n` configuration: halve every piece of the bins `1, …, n`
      set G' : Fin (k + 2) → List ℝ := fun i => (F i).map (fun x => x * (s / 2)) with hG'def
      have hG'sum : ∀ i : Fin (k + 2), (G' i).sum = (2 : ℝ) ^ (i : ℕ) / ((2 : ℝ) ^ (k + 2) - 1) := by
        intro i
        have hFi : F i = G (Fin.succ i) := by rw [hFdef]
        have hi : (G (Fin.succ i)).sum = (2 : ℝ) ^ (i : ℕ) * 2 * c := by
          rw [hsum (Fin.succ i), hcdef]
          simp only [Fin.val_succ]
          rw [pow_succ]
          field_simp
        have hG'i : G' i = (F i).map (fun x => x * (s / 2)) := by rw [hG'def]
        calc (G' i).sum = (F i).sum * (s / 2) := by rw [hG'i, sum_map_mul]
          _ = ((2 : ℝ) ^ (i : ℕ) * 2 * c) * (s / 2) := by rw [hFi, hi]
          _ = (2 : ℝ) ^ (i : ℕ) * (c * s) := by ring
          _ = (2 : ℝ) ^ (i : ℕ) * (1 / D1) := by rw [hcs]
          _ = (2 : ℝ) ^ (i : ℕ) / ((2 : ℝ) ^ (k + 2) - 1) := by
            rw [hD1def]
            ring
      have hG'pos : ∀ i : Fin (k + 2), ∀ x ∈ G' i, 0 < x := by
        intro i x hx
        have hG'i : G' i = (F i).map (fun x => x * (s / 2)) := by rw [hG'def]
        rw [hG'i] at hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        have hFi : F i = G (Fin.succ i) := by rw [hFdef]
        rw [hFi] at hy
        exact mul_pos (hpos (Fin.succ i) y hy) (half_pos hspos)
      have hG'flat : (List.ofFn G').flatten = L1.map (fun x => x * (s / 2)) := by
        have hG'eq : G' = fun i => (F i).map (fun x => x * (s / 2)) := hG'def
        rw [hG'eq, flatten_ofFn_map, hL1def]
      have hG'len : (List.ofFn G').flatten.length ≤ 2 * (k + 2) - 1 := by
        rw [hG'flat, List.length_map, hL1len]
        omega
      -- apply the induction hypothesis at level `k+2`
      have hIH := IH (k + 2) (by omega) (by omega) G' hG'sum hG'pos hG'len
      have hExp1 : 2 * (k + 2) - (List.ofFn G').flatten.length = k - 1 := by
        rw [hG'flat, List.length_map, hL1len]; omega
      have hExp2 : 2 * (k + 2) - (List.ofFn G').flatten.length - 1 = k - 2 := by
        rw [hG'flat, List.length_map, hL1len]; omega
      rw [hExp2, hExp1] at hIH
      -- the first-player share of `Q` in terms of that of `G'`
      have hscaled : firstPlayerShare L1 = (2 / s) * firstPlayerShare (List.ofFn G').flatten := by
        have h1 : firstPlayerShare (List.ofFn G').flatten = (s / 2) * firstPlayerShare L1 := by
          rw [hG'flat]
          exact firstPlayerShare_map_mul (by positivity : (0 : ℝ) < s / 2) L1
        rw [h1]
        field_simp
      have hfps_rel : firstPlayerShare (List.ofFn G).flatten
          = (2 / s) * firstPlayerShare (List.ofFn G').flatten
            + (if L1.length % 2 = 0 then c else 0) := by
        have hperm : List.Perm ((List.ofFn G).flatten) (L1 ++ [c]) := by
          rw [hQ]
          exact (List.perm_append_singleton c L1).symm
        rw [fps_perm hperm, firstPlayerShare_append_singleton_of_forall_ge hL1ge, hscaled]
      have hbound : (2 / s) * ((1 + ((2 : ℝ) ^ (k - 1) + (-1 : ℝ) ^ (k - 2)) / (3 * D1)) / 2)
            + (if L1.length % 2 = 0 then c else 0)
          ≤ firstPlayerShare (List.ofFn G).flatten := by
        rw [hfps_rel]
        have hcoef : (0 : ℝ) ≤ 2 / s := by positivity
        have h2 := mul_le_mul_of_nonneg_left hIH hcoef
        linarith
      -- ### the arithmetic identity
      set A : ℝ := (2 : ℝ) ^ (k - 2) with hAdef
      have hApos : (0 : ℝ) < A := by rw [hAdef]; positivity
      have hA1 : (1 : ℝ) ≤ A := by rw [hAdef]; exact one_le_pow₀ (by norm_num)
      have hD_eq : D = 32 * A - 1 := by
        rw [hDdef, hAdef, show (k + 2) + 1 = (k - 2) + 5 by omega, pow_add]
        norm_num
        ring
      have hD1_eq : D1 = 16 * A - 1 := by
        rw [hD1def, hAdef, show k + 2 = (k - 2) + 4 by omega, pow_add]
        norm_num
        ring
      have h2k1 : (2 : ℝ) ^ (k - 1) = 2 * A := by
        rw [show k - 1 = (k - 2) + 1 by omega, pow_add, hAdef]
        norm_num
        ring
      have h2k : (2 : ℝ) ^ k = 4 * A := by
        rw [show k = (k - 2) + 2 by omega, pow_add, hAdef]
        norm_num
        ring
      have hsA : s = (32 * A - 1) / (16 * A - 1) := by rw [hsdef, hD_eq, hD1_eq]
      have hcA : c = 1 / (32 * A - 1) := by rw [hcdef, hD_eq]
      have h16 : (0 : ℝ) < A * 16 - 1 := by nlinarith only [hA1]
      have h32 : (0 : ℝ) < A * 32 - 1 := by nlinarith only [hA1]
      have hp1 : (16 : ℝ) * A - 1 ≠ 0 := ne_of_gt (by linarith only [h16])
      have hp2 : A * 16 - 1 ≠ 0 := ne_of_gt h16
      have hp3 : -1 + A * 16 ≠ 0 := by linarith only [h16]
      have hq1 : (32 : ℝ) * A - 1 ≠ 0 := ne_of_gt (by linarith only [h32])
      have hq2 : A * 32 - 1 ≠ 0 := ne_of_gt h32
      have hq3 : -1 + A * 32 ≠ 0 := by linarith only [h32]
      have hmain : (2 / s) * ((1 + ((2 : ℝ) ^ (k - 1) + (-1 : ℝ) ^ (k - 2)) / (3 * D1)) / 2)
            + (if L1.length % 2 = 0 then c else 0)
          = (1 + ((2 : ℝ) ^ k + (-1 : ℝ) ^ (k - 1)) / (3 * D)) / 2 := by
        rw [h2k1, h2k, hD_eq, hD1_eq, hsA, hcA]
        have hpar : L1.length % 2 = (k + 5) % 2 := by rw [hL1len]
        rw [hpar]
        by_cases hkpar : k % 2 = 0
        · have hk2e : (k - 2) % 2 = 0 := by omega
          have hk1o : (k - 1) % 2 = 1 := by omega
          have h5o : ¬ (k + 5) % 2 = 0 := by omega
          rw [if_neg h5o,
            Even.neg_one_pow (Nat.even_iff.mpr hk2e),
            Odd.neg_one_pow (Nat.odd_iff.mpr hk1o)]
          field_simp
          ring
        · have hk2o : (k - 2) % 2 = 1 := by omega
          have hk1e : (k - 1) % 2 = 0 := by omega
          have h5e : (k + 5) % 2 = 0 := by omega
          rw [if_pos h5e,
            Odd.neg_one_pow (Nat.odd_iff.mpr hk2o),
            Even.neg_one_pow (Nat.even_iff.mpr hk1e)]
          field_simp
          ring
      -- ### conclusion
      have e1 : 2 * ((k + 2) + 1) - (List.ofFn G).flatten.length = k := by
        rw [hQlen]; omega
      have e2 : 2 * ((k + 2) + 1) - (List.ofFn G).flatten.length - 1 = k - 1 := by
        rw [hQlen]; omega
      rw [e2, e1]
      exact le_trans (le_of_eq hmain.symm) hbound
  · -- ### `n ≤ 1`
    have hn' : n ≤ 1 := by omega
    interval_cases n
    · -- `n = 0`
      exfalso
      have h2 : (G (Fin.last 0)).length = 2 := htwo (Fin.last 0) (by simp [Fin.last])
      have h3 : (G (Fin.last 0)).length = 3 := htop3 (Fin.last 0) (by simp [Fin.last])
      omega
    · -- `n = 1`
      exfalso
      have h0 : (G 0).length = 2 := by
        apply htwo
        norm_num
      have h1 : (G 1).length = 3 := by
        apply htop3
        norm_num
      have hdec : (List.ofFn G).flatten = G 0 ++ G 1 := by
        rw [List.ofFn_succ]
        simp
      rw [hdec, List.length_append, h0, h1] at hlen
      norm_num at hlen
