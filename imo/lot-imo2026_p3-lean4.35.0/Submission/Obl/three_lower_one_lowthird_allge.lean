import Mathlib
import ChallengeDeps
import Submission.Obl.push_step_two
import Submission.Obl.geom_core_top
import Submission.Obl.three_lower_one_highthird_allabove
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

/-!
# `Submission.three_lower_one_lowthird_allge`

The target for `n ≥ 4` when every piece of every bin is at least
`c = 1/(2^(n+1)-1)`.

Write `c = 1/(2^(n+1)-1)`, `s = 2^(n-2)c` and `F k = (2^k + (-1)^(k+1))/3`.
The shape hypotheses force

* bins `0..n-2`: one piece each, `c, 2c, ..., 2^(n-2)c = s`;
* bin `n-1`: two pieces `u, v` with `u + v = 2^(n-1)c`;
* bin `n`: `[t1, t2, t3]` with `t1 + t2 + t3 = 2^n c`.

Every piece is at least `c`, so the smallest staircase piece `c` is at most every
piece of the tail formed by bins `1..n`.  The peel identity

`alt (Y ++ Z) = alt Y + (-1)^(|Y|) alt Z`  (all of `Z` below all of `Y`)

gives `alt (flatten G) = alt tail + (-1)^(n+3) c`.  The tail is a configuration on
`n` bins (bins `1..n`); after rescaling it to sum `1`, the induction hypothesis
at `m' = n` bounds its alternating sum below by `2c F(n-3)`.  Finally
`F(n-2) = 2 F(n-3) + (-1)^(n+3)` closes the bound.  The `fps`/`alt` dictionary
`2 * fps = sum + alt` with `sum = 1` finishes.
-/

namespace Submission.Obl.three_lower_one_lowthird_allge

open LiuBangXiangYu Submission.Obl.push_step_two Submission.Obl.geom_core_top
open Submission.Obl.three_lower_one_highthird_allabove

/-! ## Splitting the staircase -/

/-- `sing n c = sing (i+1) c ++ sing (n-i) (2^i c)` when `i ≤ n-1`. -/
lemma sing_split {i n : ℕ} (h : i ≤ n - 1) (c : ℝ) :
    sing n c = sing (i + 1) c ++ sing (n - i) ((2 : ℝ) ^ i * c) := by
  unfold sing
  have hn : n - 1 = i + (n - i - 1) := by omega
  have hmap : (fun j => c * (2 : ℝ) ^ j) ∘ (fun x => i + x)
      = (fun j => (2 : ℝ) ^ i * c * (2 : ℝ) ^ j) := by
    funext x
    simp only [Function.comp_apply, pow_add]
    ring
  rw [hn, List.range_add, List.map_append, List.map_map, hmap]
  rfl

/-! ## Appending a block below -/

/-- If every element of `Z` is at most every element of `Y`, then the alternating
sum of `Y ++ Z` is `alt Y + (-1)^(|Y|) alt Z`. -/
lemma alt_append_of_forall_le {Y Z : List ℝ} (h : ∀ z ∈ Z, ∀ y ∈ Y, z ≤ y) :
    alt (Y ++ Z) = alt Y + (-1 : ℝ) ^ Y.length * alt Z := by
  have hperm : List.Perm (sortD Y ++ sortD Z) (Y ++ Z) :=
    List.Perm.append (sortD_perm Y) (sortD_perm Z)
  have hsorted : (sortD Y ++ sortD Z).SortedGE :=
    sortedGE_append (sortD_sorted Y) (sortD_sorted Z) (fun a ha b hb =>
      h b ((sortD_perm Z).mem_iff.mp hb) a ((sortD_perm Y).mem_iff.mp ha))
  have heq : sortD (Y ++ Z) = sortD Y ++ sortD Z :=
    List.Perm.eq_of_sortedGE (sortD_sorted (Y ++ Z)) hsorted
      ((sortD_perm (Y ++ Z)).trans hperm.symm)
  show altSum (sortD (Y ++ Z)) = altSum (sortD Y) + (-1 : ℝ) ^ Y.length * altSum (sortD Z)
  rw [heq, altSum_append, (sortD_perm Y).length_eq]

/-! ## The `F` step -/

/-- `F (n-2) = 2 F (n-3) + (-1)^(n+3) F 1` for `n ≥ 4`. -/
lemma F_step {n : ℕ} (hn : 4 ≤ n) :
    F (n - 2) = 2 * F (n - 3) + (-1 : ℝ) ^ (n + 3) * F 1 := by
  unfold F
  have h2 : (2 : ℝ) ^ (n - 2) = 2 * (2 : ℝ) ^ (n - 3) := by
    rw [show n - 2 = (n - 3) + 1 by omega, pow_succ]; ring
  have e1 : (-1 : ℝ) ^ (n - 2 + 1) = (-1 : ℝ) ^ (n - 3) := by
    rw [show n - 2 + 1 = (n - 3) + 2 by omega, pow_add]; norm_num
  have e2 : (-1 : ℝ) ^ (n - 3 + 1) = -((-1 : ℝ) ^ (n - 3)) := by
    rw [pow_succ]; ring
  have e3 : (-1 : ℝ) ^ (n + 3) = (-1 : ℝ) ^ (n - 3) := by
    rw [show n + 3 = (n - 3) + 6 by omega, pow_add]; norm_num
  rw [h2, e1, e2, e3]
  norm_num
  ring

end Submission.Obl.three_lower_one_lowthird_allge

open LiuBangXiangYu Submission.Obl.three_lower_one_lowthird_allge
open Submission.Obl.push_step_two Submission.Obl.geom_core_top
open Submission.Obl.three_lower_one_highthird_allabove

/-- The frozen obligation. -/
theorem Submission.three_lower_one_lowthird_allge : ∀ (n : ℕ), 0 < n + 1 → ∀ (G : Fin (n + 1) → List ℝ) (t1 t2 t3 : ℝ), (∀ (j : Fin (n + 1)), (G j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ (n + 1) - 1)) → (∀ (j : Fin (n + 1)) (x : ℝ), x ∈ G j → 0 < x) → (List.ofFn G).flatten.length ≤ 2 * (n + 1) - 1 → (∀ (j : Fin (n + 1)), (j : ℕ) = n → 3 ≤ (G j).length) → (∃ (j : Fin (n + 1)), (j : ℕ) < n ∧ 2 ≤ (G j).length) → (∀ (j : Fin (n + 1)), (j : ℕ) = n → (G j).length = 3) → (∀ (j : Fin (n + 1)), (j : ℕ) < n - 1 → (G j).length = 1) → (∀ (j : Fin (n + 1)), (j : ℕ) = n - 1 → (G j).length = 2) → (∀ (m' : ℕ), 0 < m' → m' < n + 1 → ∀ (G' : Fin m' → List ℝ), (∀ (j : Fin m'), (G' j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ m' - 1)) → (∀ (j : Fin m') (x : ℝ), x ∈ G' j → 0 < x) → (List.ofFn G').flatten.length ≤ 2 * m' - 1 → (1 + ((2 : ℝ) ^ (2 * m' - (List.ofFn G').flatten.length) + (-1 : ℝ) ^ (2 * m' - (List.ofFn G').flatten.length - 1)) / (3 * ((2 : ℝ) ^ m' - 1))) / 2 ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G').flatten) → G (Fin.last n) = [t1, t2, t3] → 2 * max (min t1 t2) (min (max t1 t2) t3) < (2 : ℝ) ^ n / ((2 : ℝ) ^ (n + 1) - 1) - ((2 : ℝ) ^ (n - 2) + 2 * (-1 : ℝ) ^ (n - 2)) / (3 * ((2 : ℝ) ^ (n + 1) - 1)) → t3 ≤ (2 : ℝ) ^ (n - 2) / ((2 : ℝ) ^ (n + 1) - 1) → (∀ (j : Fin (n + 1)) (x : ℝ), x ∈ G j → 1 / ((2 : ℝ) ^ (n + 1) - 1) ≤ x) → 4 ≤ n → (1 + ((2 : ℝ) ^ (2 * (n + 1) - (List.ofFn G).flatten.length) + (-1 : ℝ) ^ (2 * (n + 1) - (List.ofFn G).flatten.length - 1)) / (3 * ((2 : ℝ) ^ (n + 1) - 1))) / 2 ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G).flatten := by
  intro n hn1 G t1 t2 t3 hsum hpos hlen h3 hex htop3 hsingle htwo h_all hlast hmid ht3 hall h4
  -- ## Definitions
  set D : ℝ := (2 : ℝ) ^ (n + 1) - 1 with hDdef
  have hDpos : 0 < D := by
    rw [hDdef]
    have h2 : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by rw [pow_succ]; ring
    have h3' : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    nlinarith
  set c : ℝ := D⁻¹ with hcdef
  have hcpos : 0 < c := by rw [hcdef]; exact inv_pos.mpr hDpos
  have hnpos : 0 < n := by omega
  set Lf : List ℝ := (List.ofFn G).flatten with hLfdef
  have hc1 : c * ((2 : ℝ) ^ (n + 1) - 1) = 1 := by
    rw [hcdef, hDdef, inv_mul_cancel₀ (ne_of_gt hDpos)]
  -- ## Shape extraction (as in `three_lower_one_highthird_allabove`)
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
  have hlen2 : (Gr ⟨n - 1, by omega⟩).length = 2 := htwo ⟨n - 1, by omega⟩ rfl
  obtain ⟨u, v, huv⟩ := List.length_eq_two.mp hlen2
  have hu_mem : u ∈ Gr ⟨n - 1, by omega⟩ := by rw [huv]; simp
  have hv_mem : v ∈ Gr ⟨n - 1, by omega⟩ := by rw [huv]; simp
  have hu_pos : 0 < u :=
    hpos (Fin.castSucc ⟨n - 1, by omega⟩) u (by simpa [hGrdef] using hu_mem)
  have hv_pos : 0 < v :=
    hpos (Fin.castSucc ⟨n - 1, by omega⟩) v (by simpa [hGrdef] using hv_mem)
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
  have hsing_len : (sing n c).length = n - 1 := by simp [sing]
  have hLflen : Lf.length = n + 4 := by
    rw [hflatL, huv]
    simp only [List.length_append, List.length_cons, List.length_nil, hsing_len]
    omega
  have hsumL : Lf.sum = 1 := by
    rw [hflatL, huv]
    have e1 : ((sing n c ++ [u, v]) ++ [t1, t2, t3]).sum
        = (sing n c).sum + (u + v) + (t1 + t2 + t3) := by
      simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero]
      ring
    rw [e1, sum_sing n c hnpos, huv_sum, ht_sum]
    have hp1 : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by rw [pow_succ]; ring
    have hp2 : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega]
      rw [pow_succ]; ring
    have key : c * ((2 : ℝ) ^ (n - 1) - 1) + (2 : ℝ) ^ (n - 1) * c + (2 : ℝ) ^ n * c
        = c * ((2 : ℝ) ^ (n + 1) - 1) := by
      rw [hp1, hp2]; ring
    rw [key, hc1]
  -- ## Every piece is at least `c`
  have hc_le : ∀ (j : Fin (n + 1)) (x : ℝ), x ∈ G j → c ≤ x := by
    intro j x hx
    have h := hall j x hx
    rw [hcdef]
    simpa [one_div] using h
  have hu_ge : c ≤ u := hc_le (Fin.castSucc ⟨n - 1, by omega⟩) u hu_mem
  have hv_ge : c ≤ v := hc_le (Fin.castSucc ⟨n - 1, by omega⟩) v hv_mem
  have ht1_ge : c ≤ t1 := hc_le (Fin.last n) t1 (by rw [hlast]; simp)
  have ht2_ge : c ≤ t2 := hc_le (Fin.last n) t2 (by rw [hlast]; simp)
  have ht3_ge : c ≤ t3 := hc_le (Fin.last n) t3 (by rw [hlast]; simp)
  -- ## The peel: the smallest staircase piece `c` lies below the whole tail
  have hsing2 : sing 2 c = [c] := by simp [sing]
  have hsplit : sing n c = [c] ++ sing (n - 1) ((2 : ℝ) ^ 1 * c) := by
    have h := sing_split (i := 1) (n := n) (by omega) c
    rwa [hsing2] at h
  set TL : List ℝ := sing (n - 1) ((2 : ℝ) ^ 1 * c) ++ [u, v] ++ [t1, t2, t3] with hTLdef
  have hLf_cons : Lf = [c] ++ TL := by
    rw [hflatL, hsplit, huv]
    simp only [hTLdef, List.append_assoc]
  -- the tail configuration is provided by the original bins `1, ..., n`
  set Gt : Fin n → List ℝ := fun i => G i.succ with hGtdef
  have hG0 : G (0 : Fin (n + 1)) = [c] := by
    have hlen1 : (G (0 : Fin (n + 1))).length = 1 :=
      hsingle (0 : Fin (n + 1)) (by simp only [Fin.val_zero]; omega)
    obtain ⟨y, hy⟩ := List.length_eq_one_iff.mp hlen1
    have hysum : y = c := by
      have h := hsum (0 : Fin (n + 1))
      rw [hy] at h
      simp only [List.sum_cons, List.sum_nil, add_zero, Fin.val_zero, pow_zero] at h
      rw [hcdef]
      simpa [one_div, hDdef] using h
    rw [hy, hysum]
  have hofn : List.ofFn G = G (0 : Fin (n + 1)) :: List.ofFn Gt := List.ofFn_succ
  have hLf_flat : Lf = [c] ++ (List.ofFn Gt).flatten := by
    rw [hLfdef, hofn, List.flatten_cons, hG0]
  have hflatten_tail : (List.ofFn Gt).flatten = TL := by
    rw [hLf_cons] at hLf_flat
    exact (List.append_cancel_left hLf_flat).symm
  -- ## The rescaled tail
  set S : ℝ := 2 * c * ((2 : ℝ) ^ n - 1) with hSdef
  have h2n : (1 : ℝ) < (2 : ℝ) ^ n := by
    calc (1 : ℝ) = (2 : ℝ) ^ 0 := by norm_num
      _ < (2 : ℝ) ^ n := pow_lt_pow_right₀ (by norm_num) (by omega)
  have hSpos : 0 < S := by
    rw [hSdef]
    have : 0 < (2 : ℝ) ^ n - 1 := by linarith
    positivity
  set G' : Fin n → List ℝ := fun j => (Gt j).map (fun x => x * S⁻¹) with hG'def
  have hGt_sum : ∀ j : Fin n, (Gt j).sum = (2 : ℝ) ^ ((j : ℕ) + 1) * c := by
    intro j
    have h := hsum j.succ
    simp only [Fin.val_succ] at h
    rw [hDdef, div_eq_mul_inv] at h
    rw [hcdef]
    simpa [hGtdef] using h
  have hsum' : ∀ j : Fin n, (G' j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ n - 1) := by
    intro j
    have h1 : (G' j).sum = (Gt j).sum * S⁻¹ := by
      rw [hG'def]
      exact sum_map_mul _ _
    rw [h1, hGt_sum j, hSdef]
    have hp : (2 : ℝ) ^ ((j : ℕ) + 1) = (2 : ℝ) ^ (j : ℕ) * 2 := by rw [pow_succ]
    rw [hp]
    have hcne : c ≠ 0 := ne_of_gt hcpos
    have h2nne : (2 : ℝ) ^ n - 1 ≠ 0 := by
      intro h0
      linarith
    field_simp
  have hpos' : ∀ (j : Fin n) (x : ℝ), x ∈ G' j → 0 < x := by
    intro j x hx
    rw [hG'def] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have hy' : 0 < y := hpos j.succ y (by simpa [hGtdef] using hy)
    exact mul_pos hy' (inv_pos.mpr hSpos)
  have hGtlen : (List.ofFn Gt).flatten.length = n + 3 := by
    rw [hflatten_tail, hTLdef]
    have hsing_len' : (sing (n - 1) ((2 : ℝ) ^ 1 * c)).length = n - 2 := by
      simp only [sing, List.length_map, List.length_range]
      omega
    simp only [List.length_append, List.length_cons, List.length_nil, hsing_len']
    omega
  have hFlatG' : (List.ofFn G').flatten
      = (List.ofFn Gt).flatten.map (fun x => x * S⁻¹) :=
    flatten_ofFn_map Gt (fun x => x * S⁻¹)
  have hG'len : (List.ofFn G').flatten.length = n + 3 := by
    rw [hFlatG', List.length_map, hGtlen]
  have hlen' : (List.ofFn G').flatten.length ≤ 2 * n - 1 := by
    rw [hG'len]
    omega
  -- ## The induction hypothesis at `m' = n`
  have hIH := h_all n hnpos (Nat.lt_succ_self n) G' hsum' hpos' hlen'
  rw [hG'len] at hIH
  have he1 : 2 * n - (n + 3) = n - 3 := by omega
  have he2 : n - 3 - 1 = n - 4 := by omega
  rw [he1, he2] at hIH
  have hfps' : firstPlayerShare (List.ofFn G').flatten
      = S⁻¹ * firstPlayerShare (List.ofFn Gt).flatten := by
    rw [hFlatG']
    exact firstPlayerShare_map_mul (inv_pos.mpr hSpos) _
  rw [hfps', hflatten_tail] at hIH
  -- ## The tail bound
  set X : ℝ := ((2 : ℝ) ^ (n - 3) + (-1 : ℝ) ^ (n - 4)) / (3 * ((2 : ℝ) ^ n - 1))
    with hXdef
  have hstep : S * ((1 + X) / 2) ≤ firstPlayerShare TL := by
    have hmul := mul_le_mul_of_nonneg_left hIH (le_of_lt hSpos)
    have hSS : S * S⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hSpos)
    calc S * ((1 + X) / 2) ≤ S * (S⁻¹ * firstPlayerShare TL) := hmul
      _ = firstPlayerShare TL := by rw [← mul_assoc, hSS, one_mul]
  have hTLsum : TL.sum = S := by
    have h1 : Lf.sum = c + TL.sum := by
      rw [hLf_cons]
      simp
    rw [hsumL] at h1
    have hp : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by rw [pow_succ]; ring
    have key : c * (2 * (2 : ℝ) ^ n - 1) = 1 := by rw [← hp]; exact hc1
    have hS_eq : S = 1 - c := by
      rw [hSdef]
      nlinarith
    linarith
  have hXval : S * X = 2 * c * F (n - 3) := by
    rw [hXdef, hSdef]
    unfold F
    have hsign : (-1 : ℝ) ^ (n - 3 + 1) = (-1 : ℝ) ^ (n - 4) := by
      rw [show n - 3 + 1 = (n - 4) + 2 by omega, pow_add]; norm_num
    rw [hsign]
    have h2nne : (2 : ℝ) ^ n - 1 ≠ 0 := by
      intro h0
      linarith
    field_simp
  have haltTL : 2 * firstPlayerShare TL = TL.sum + alt TL := two_mul_firstPlayerShare TL
  have haltTL_ge : 2 * c * F (n - 3) ≤ alt TL := by
    have h2 : S * (1 + X) ≤ TL.sum + alt TL := by
      have hm := mul_le_mul_of_nonneg_left hstep (show (0 : ℝ) ≤ 2 by norm_num)
      have he : 2 * (S * ((1 + X) / 2)) = S * (1 + X) := by ring
      linarith
    rw [hTLsum] at h2
    nlinarith [h2, hXval]
  -- ## Assembling the peel identity
  have hc_le_TL : ∀ y ∈ TL, c ≤ y := by
    intro y hy
    rw [hTLdef] at hy
    rcases List.mem_append.mp hy with hy | hy
    · rcases List.mem_append.mp hy with hy | hy
      · obtain ⟨j, hj, rfl⟩ := sing_mem hy
        have hp1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        nlinarith [hcpos, hp1]
      · rw [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact hu_ge
        · rw [List.mem_singleton] at hy
          subst hy
          exact hv_ge
    · rw [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact ht1_ge
      rw [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact ht2_ge
      rw [List.mem_singleton] at hy
      subst hy
      exact ht3_ge
  have halt_sing : alt [c] = c := by
    have h := alt_sing 2 (by norm_num) c hcpos
    rw [show 2 - 1 = 1 by norm_num, F_one, one_mul] at h
    rwa [hsing2] at h
  have haltLf : alt Lf = alt TL + (-1 : ℝ) ^ TL.length * c := by
    have hperm : List.Perm Lf (TL ++ [c]) := by
      rw [hLf_cons]
      exact List.perm_append_comm
    rw [alt_perm hperm]
    have h := alt_append_of_forall_le (Y := TL) (Z := [c]) (fun z hz y hy => by
      rw [List.mem_singleton] at hz
      subst hz
      exact hc_le_TL y hy)
    rw [h, halt_sing]
  have hTLlen : TL.length = n + 3 := by
    rw [hTLdef]
    have hsing_len' : (sing (n - 1) ((2 : ℝ) ^ 1 * c)).length = n - 2 := by
      simp only [sing, List.length_map, List.length_range]
      omega
    simp only [List.length_append, List.length_cons, List.length_nil, hsing_len']
    omega
  have haltLf_ge : F (n - 2) * c ≤ alt Lf := by
    rw [haltLf, hTLlen]
    have hFid : F (n - 2) = 2 * F (n - 3) + (-1 : ℝ) ^ (n + 3) := by
      simpa [F_one] using F_step (n := n) h4
    rw [hFid]
    linarith [haltTL_ge]
  -- ## From `alt` to the first-player share
  have hfpsLf : firstPlayerShare Lf = (1 + alt Lf) / 2 := by
    have h := two_mul_firstPlayerShare Lf
    rw [hsumL] at h
    linarith
  have hexp1 : 2 * (n + 1) - Lf.length = n - 2 := by rw [hLflen]; omega
  have hexp2 : 2 * (n + 1) - Lf.length - 1 = n - 3 := by rw [hexp1]; omega
  have hfrac : ((2 : ℝ) ^ (n - 2) + (-1 : ℝ) ^ (n - 3)) / (3 * D) = F (n - 2) * c := by
    have hsign : (-1 : ℝ) ^ (n - 3) = (-1 : ℝ) ^ (n - 1) := by
      rw [show n - 1 = (n - 3) + 2 by omega, pow_add]; ring
    have hnum : (2 : ℝ) ^ (n - 2) + (-1 : ℝ) ^ (n - 1) = 3 * F (n - 2) := by
      unfold F
      have e : (-1 : ℝ) ^ (n - 2 + 1) = -((-1 : ℝ) ^ (n - 2)) := by rw [pow_succ]; ring
      rw [show n - 1 = n - 2 + 1 by omega, e]
      ring
    rw [hsign, hnum]
    have hDne : D ≠ 0 := ne_of_gt hDpos
    have h3 : (3 : ℝ) ≠ 0 := by norm_num
    rw [hcdef]
    field_simp
  rw [hexp2, hexp1, hfrac, hfpsLf]
  linarith
