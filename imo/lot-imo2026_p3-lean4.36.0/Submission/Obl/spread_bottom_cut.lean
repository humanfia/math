import Mathlib
import ChallengeDeps
import Submission.Obl.push_step_two
import Submission.Obl.fps_alt
import Submission.Obl.geom_core_top
import Submission.Obl.toponly_all_ge
set_option linter.unusedVariables false

/-!
# `Submission.spread_bottom_cut`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.spread_bottom_cut`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/spread_bottom_cut/`
belong to this obligation.

Strategy (the peel/halve induction step, PROOF.md §2 of the parent o046):

`firstPlayerShare` is determined by `alt(L) = alternatingSum` of the decreasing
sort through `2 fps(L) = L.sum + alt(L)`.  Let `c = 1/(2^m-1)` and let `B = G 0`
be the cut bottom bin, of total mass `c` and `k >= 2` pieces; write `R` for the
flattening of the remaining `m-1` bins and `Q = B ++ R` for the whole list.

* Halving and rescaling `R` by `s = (2^m-1)/(2(2^(m-1)-1))` gives a
  configuration `G'` of `m-1` geometric bins with `N' = N - k <= 2(m-1)-1`
  pieces, so the induction hypothesis gives `fps >= (1 + F(t+k-2)/(2^(m-1)-1))/2`
  with `t = 2m - N`, hence `alt(R) >= 2 F(t+k-2) c`.
* Adding the whole bin `B` (of mass `c`) back changes `alt` by at most `c`, so
  `alt(Q) >= (2 F(t+k-2) - 1) c >= F(t) c`, because `F` is nondecreasing on
  positive integers and `F(1) = 1`.
* Since `Q.sum = 1`, this is the target.
-/

namespace Submission.Obl.spread_bottom_cut

open LiuBangXiangYu
open Submission.Obl.push_step_two

noncomputable section

/-! ## Alternating sum: bridging the two definitions -/

/-- `altAux` of `geom_core_top` is the `altSum` of `push_step_two`. -/
lemma altAux_eq_altSum : ∀ l : List ℝ, Submission.Obl.geom_core_top.altAux l = altSum l
  | [] => rfl
  | [x] => by simp [Submission.Obl.geom_core_top.altAux, altSum]
  | x :: y :: t => by
      rw [Submission.Obl.geom_core_top.altAux_cons_cons, altAux_eq_altSum t,
        altSum_cons, altSum_cons]
      ring

lemma altSort_eq_alt (L : List ℝ) : Submission.Obl.geom_core_top.altSort L = alt L := by
  simp only [Submission.Obl.geom_core_top.altSort, alt, sortD]
  exact altAux_eq_altSum _

/-- Appending a zero does not change the alternating sum of the decreasing sort. -/
lemma alt_append_zero (L : List ℝ) (hL : ∀ z ∈ L, 0 ≤ z) : alt (L ++ [0]) = alt L := by
  have hsd : ∀ z ∈ sortD L, 0 ≤ z := fun z hz => hL z ((sortD_perm L).mem_iff.mp hz)
  have h1 : (sortD L).filter (fun x => decide ((0 : ℝ) ≤ x)) = sortD L :=
    List.filter_eq_self.mpr (fun x hx => by simpa using hsd x hx)
  have h2 : (sortD L).filter (fun x => !decide ((0 : ℝ) ≤ x)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    have hx0 : (0 : ℝ) ≤ x := hsd x hx
    simp [hx0]
  show altSum (sortD (L ++ [0])) = altSum (sortD L)
  rw [sortD_append_singleton_eq, h1, h2, List.append_nil]
  rw [altSum_append]
  simp

/-- Appending one nonnegative entry changes the alternating sum by at most it. -/
lemma alt_append_single_bound (L : List ℝ) (hL : ∀ z ∈ L, 0 ≤ z) {b : ℝ} (hb : 0 ≤ b) :
    |alt (L ++ [b]) - alt L| ≤ b := by
  have h1 := Submission.Obl.geom_core_top.altSort_append_lipschitz L hL 0 b le_rfl hb
  rw [altSort_eq_alt, alt_append_zero L hL, altSort_eq_alt] at h1
  rw [abs_sub_comm]
  simpa using h1

/-- Appending a list of nonnegative entries changes the alternating sum by at
most the total sum of that list. -/
lemma alt_append_list_bound : ∀ (B : List ℝ), (∀ z ∈ B, 0 ≤ z) →
    ∀ (L : List ℝ), (∀ z ∈ L, 0 ≤ z) → |alt (L ++ B) - alt L| ≤ B.sum
  | [], _, _, _ => by simp
  | b :: t, hB, L, hL => by
      have hb : 0 ≤ b := hB b (by simp)
      have ht : ∀ z ∈ t, 0 ≤ z := fun z hz => hB z (by simp [hz])
      have hL' : ∀ z ∈ L ++ [b], 0 ≤ z := by
        intro z hz
        rcases List.mem_append.mp hz with hz | hz
        · exact hL z hz
        · rw [List.mem_singleton] at hz
          subst hz
          exact hb
      have ih := alt_append_list_bound t ht (L ++ [b]) hL'
      have h2 := alt_append_single_bound L hL hb
      have hperm : L ++ (b :: t) = (L ++ [b]) ++ t := by simp
      rw [hperm, List.sum_cons]
      calc |alt ((L ++ [b]) ++ t) - alt L|
          = |(alt ((L ++ [b]) ++ t) - alt (L ++ [b])) + (alt (L ++ [b]) - alt L)| := by
            congr 1
            ring
        _ ≤ |alt ((L ++ [b]) ++ t) - alt (L ++ [b])| + |alt (L ++ [b]) - alt L| :=
            abs_add_le _ _
        _ ≤ t.sum + b := add_le_add ih h2
        _ = b + t.sum := by ring

/-- Adding a whole bin of nonnegative pieces lowers the alternating sum by at
most the mass of the bin. -/
lemma alt_append_le_of_nonneg (B R : List ℝ) (hB : ∀ z ∈ B, 0 ≤ z)
    (hR : ∀ z ∈ R, 0 ≤ z) : alt R - B.sum ≤ alt (B ++ R) := by
  have h := (abs_le.mp (alt_append_list_bound B hB R hR)).1
  have hperm : alt (R ++ B) = alt (B ++ R) :=
    alt_perm (List.perm_append_comm (l₁ := B) (l₂ := R)).symm
  rw [hperm] at h
  linarith

/-- Multiplying every entry by a positive constant multiplies the alternating
sum by it. -/
lemma alt_map_mul {s : ℝ} (hs : 0 < s) (L : List ℝ) :
    alt (L.map (fun x => x * s)) = s * alt L := by
  have h1 := two_mul_firstPlayerShare (L.map (fun x => x * s))
  have h2 := two_mul_firstPlayerShare L
  have hf := firstPlayerShare_map_mul hs L
  have hsum := sum_map_mul L s
  rw [hf, hsum] at h1
  have h2s : 2 * (s * firstPlayerShare L) = s * (L.sum + alt L) := by
    calc 2 * (s * firstPlayerShare L) = s * (2 * firstPlayerShare L) := by ring
      _ = s * (L.sum + alt L) := by rw [h2]
  linarith

/-! ## The function `F(n) = (2^n + (-1)^(n-1))/3` -/

/-- The arithmetic factor of the lower bound. -/
def F (n : ℕ) : ℝ := ((2 : ℝ) ^ n + (-1 : ℝ) ^ (n - 1)) / 3

lemma F_one : F 1 = 1 := by
  unfold F
  norm_num

lemma F_mono_step (n : ℕ) (hn : 1 ≤ n) : F n ≤ F (n + 1) := by
  unfold F
  rw [Nat.add_sub_cancel]
  have h1 : (-1 : ℝ) ^ n = -(-1 : ℝ) ^ (n - 1) := by
    have h : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    conv_lhs => rw [h]
    rw [pow_succ]
    ring
  have h2 : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by
    rw [pow_succ]
    ring
  have h3 : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
  have h4 : (-1 : ℝ) ^ (n - 1) ≤ 1 := by
    rcases neg_one_pow_eq_or ℝ (n - 1) with h | h
    · simp [h]
    · simp [h]
  have h5 : (-1 : ℝ) ^ (n - 1) ≥ -1 := by
    rcases neg_one_pow_eq_or ℝ (n - 1) with h | h
    · simp [h]
    · simp [h]
  rw [h1, h2, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) < 3)]
  nlinarith

lemma F_mono : ∀ {a b : ℕ}, 1 ≤ a → a ≤ b → F a ≤ F b := by
  intro a b ha hab
  induction b with
  | zero => omega
  | succ b ih =>
      rcases Nat.lt_or_ge a (b + 1) with h | h
      · have hab' : a ≤ b := by omega
        have hb1 : 1 ≤ b := by omega
        exact le_trans (ih hab') (F_mono_step b hb1)
      · have he : a = b + 1 := by omega
        rw [he]

/-- The key arithmetic comparison: one step of `F` with `k ≥ 2` covers the
factor `2` and the shift by `1` coming from adding the bottom bin back. -/
lemma F_arith (t k : ℕ) (ht : 1 ≤ t) (hk : 2 ≤ k) :
    (2 : ℝ) ^ t + (-1 : ℝ) ^ (t - 1) ≤
      2 * ((2 : ℝ) ^ (t + k - 2) + (-1 : ℝ) ^ (t + k - 2 - 1)) - 3 := by
  have ht' : 1 ≤ t + k - 2 := by omega
  have hle : t ≤ t + k - 2 := by omega
  have h1 : F t ≤ F (t + k - 2) := F_mono ht hle
  have h2 : (1 : ℝ) ≤ F (t + k - 2) := by
    rw [← F_one]
    exact F_mono (by norm_num) ht'
  unfold F at h1 h2
  have h3 : (0 : ℝ) < 3 := by norm_num
  nlinarith

end

end Submission.Obl.spread_bottom_cut

open LiuBangXiangYu Submission.Obl.push_step_two
open Submission.Obl.spread_bottom_cut

theorem Submission.spread_bottom_cut : ∀ (m : ℕ), 0 < m → ∀ (G : Fin m → List ℝ), (∀ (j : Fin m), (G j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ m - 1)) → (∀ (j : Fin m) (x : ℝ), x ∈ G j → 0 < x) → (List.ofFn G).flatten.length ≤ 2 * m - 1 → (∀ (j : Fin m), (j : ℕ) = m - 1 → 3 ≤ (G j).length) → (∃ (j : Fin m), (j : ℕ) < m - 1 ∧ 2 ≤ (G j).length) → (∀ (j : Fin m), (j : ℕ) = m - 1 → (G j).length = 3) → (∃ (j : Fin m), (j : ℕ) < m - 2 ∧ 2 ≤ (G j).length) → (∃ (j : Fin m), (j : ℕ) = 0 ∧ 2 ≤ (G j).length) → (∀ (m' : ℕ), 0 < m' → m' < m → ∀ (G' : Fin m' → List ℝ), (∀ (j : Fin m'), (G' j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ m' - 1)) → (∀ (j : Fin m') (x : ℝ), x ∈ G' j → 0 < x) → (List.ofFn G').flatten.length ≤ 2 * m' - 1 → (1 + ((2 : ℝ) ^ (2 * m' - (List.ofFn G').flatten.length) + (-1 : ℝ) ^ (2 * m' - (List.ofFn G').flatten.length - 1)) / (3 * ((2 : ℝ) ^ m' - 1))) / 2 ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G').flatten) → (1 + ((2 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length) + (-1 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length - 1)) / (3 * ((2 : ℝ) ^ m - 1))) / 2 ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G).flatten := by
  intro m hm G hsum hpos hN htop3 hcut htop3eq hcbelow h0 hIH
  rcases m with _ | _ | p
  · omega
  · -- m = 1 : the total length is the top bin, which has three pieces
    exfalso
    have hdec : List.ofFn G = [G (Fin.last 0)] := by
      rw [List.ofFn_succ_last]
      simp
    have hflat : (List.ofFn G).flatten = G (Fin.last 0) := by
      rw [hdec]
      simp
    have hlen3 : (G (Fin.last 0)).length = 3 := htop3eq (Fin.last 0) (by simp)
    rw [hflat, hlen3] at hN
    omega
  · -- m = p + 2
    have hD2pos : (0 : ℝ) < (2 : ℝ) ^ (p + 2) - 1 := by
      have h2 : (2 : ℝ) ^ (p + 2) = (2 : ℝ) ^ (p + 1) * 2 := by rw [pow_succ]
      have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ (p + 1) := one_le_pow₀ (by norm_num)
      rw [h2]
      nlinarith
    have hD1pos : (0 : ℝ) < (2 : ℝ) ^ (p + 1) - 1 := by
      have h2 : (2 : ℝ) ^ (p + 1) = (2 : ℝ) ^ p * 2 := by rw [pow_succ]
      have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ p := one_le_pow₀ (by norm_num)
      rw [h2]
      nlinarith
    set c : ℝ := 1 / ((2 : ℝ) ^ (p + 2) - 1) with hcdef
    have hcpos : 0 < c := by rw [hcdef]; positivity
    set s : ℝ := (1 / 2) * ((2 : ℝ) ^ (p + 2) - 1) / ((2 : ℝ) ^ (p + 1) - 1) with hsdef
    have hspos : 0 < s := by rw [hsdef]; positivity
    -- the cut bottom bin
    set B : List ℝ := G (0 : Fin (p + 2)) with hBdef
    set k : ℕ := B.length with hkdef
    have hk2 : 2 ≤ k := by
      obtain ⟨j0, hj0, hj0len⟩ := h0
      have hjeq : j0 = (0 : Fin (p + 2)) := Fin.ext (by simpa using hj0)
      rw [hkdef, hBdef]
      rw [← hjeq]
      exact hj0len
    -- the rest of the configuration
    set R : List ℝ := (List.ofFn (fun i : Fin (p + 1) => G i.succ)).flatten with hRdef
    set Q : List ℝ := (List.ofFn G).flatten with hQdef
    have hQ : Q = B ++ R := by
      have hdec : List.ofFn G =
          G (0 : Fin (p + 2)) :: List.ofFn (fun i : Fin (p + 1) => G i.succ) :=
        List.ofFn_succ
      rw [hQdef, hBdef, hRdef, hdec]
      simp
    have hBsum : B.sum = c := by
      rw [hBdef, hcdef]
      simpa using hsum (0 : Fin (p + 2))
    have hBnonneg : ∀ z ∈ B, 0 ≤ z := by
      intro z hz
      rw [hBdef] at hz
      exact le_of_lt (hpos (0 : Fin (p + 2)) z hz)
    have hRnonneg : ∀ z ∈ R, 0 ≤ z := by
      intro z hz
      rw [hRdef] at hz
      obtain ⟨bs, hbs, hzb⟩ := List.mem_flatten.mp hz
      rw [List.mem_ofFn] at hbs
      obtain ⟨i, rfl⟩ := hbs
      exact le_of_lt (hpos i.succ z hzb)
    have hQsum : Q.sum = 1 := by
      rw [hQdef]
      rw [Submission.Obl.toponly_all_ge.sum_flatten_ofFn]
      have hb : ∀ j : Fin (p + 2), (G j).sum = (2 : ℝ) ^ (j : ℕ) * c := by
        intro j
        rw [hsum j, hcdef]
        simp only [div_eq_mul_inv]
        ring
      simp only [hb]
      rw [← Finset.sum_mul, Submission.Obl.toponly_all_ge.geom_sum_two_fin, hcdef,
        div_eq_mul_inv, one_mul]
      exact mul_inv_cancel₀ (ne_of_gt hD2pos)
    -- the halved and rescaled configuration on `p + 1` bins
    set G' : Fin (p + 1) → List ℝ := fun i => (G i.succ).map (fun x => x * s) with hG'def
    have hG'sum : ∀ i : Fin (p + 1),
        (G' i).sum = (2 : ℝ) ^ (i : ℕ) / ((2 : ℝ) ^ (p + 1) - 1) := by
      intro i
      have h1 : (G' i).sum = (G i.succ).sum * s := by
        rw [hG'def]
        exact sum_map_mul _ _
      have h2 : (G i.succ).sum =
          (2 : ℝ) ^ ((i.succ : Fin (p + 2)) : ℕ) / ((2 : ℝ) ^ (p + 2) - 1) := by
        simpa using hsum i.succ
      have h3 : ((i.succ : Fin (p + 2)) : ℕ) = (i : ℕ) + 1 := Fin.val_succ i
      have hp : (2 : ℝ) ^ ((i : ℕ) + 1) = (2 : ℝ) ^ (i : ℕ) * 2 := by rw [pow_succ]
      rw [h1, h2, h3, hp, hsdef]
      field_simp
    have hG'pos : ∀ i : Fin (p + 1), ∀ x ∈ G' i, 0 < x := by
      intro i x hx
      rw [hG'def] at hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact mul_pos (hpos i.succ y hy) hspos
    have hG'flat : (List.ofFn G').flatten = R.map (fun x => x * s) := by
      rw [hG'def, hRdef]
      exact flatten_ofFn_map (fun i : Fin (p + 1) => G i.succ) (fun x => x * s)
    have hNQ : Q.length = k + R.length := by
      rw [hQ, List.length_append, hkdef]
    have hG'lenEq : (List.ofFn G').flatten.length = R.length := by
      rw [hG'flat, List.length_map]
    have hG'len : (List.ofFn G').flatten.length ≤ 2 * (p + 1) - 1 := by
      rw [hG'lenEq]
      have hN' : Q.length ≤ 2 * (p + 2) - 1 := by
        rw [hQdef]
        exact hN
      rw [hNQ] at hN'
      omega
    -- lengths and exponents
    set N : ℕ := Q.length with hNdef
    set N' : ℕ := (List.ofFn G').flatten.length with hN'def
    set t : ℕ := 2 * (p + 2) - N with htdef
    set t' : ℕ := 2 * (p + 1) - N' with ht'def
    set X : ℝ := (2 : ℝ) ^ t' + (-1 : ℝ) ^ (t' - 1) with hXdef
    have hNk : N = k + N' := by
      have h2 : N' = R.length := hN'def.trans hG'lenEq
      calc N = Q.length := hNdef
        _ = k + R.length := hNQ
        _ = k + N' := by rw [← h2]
    have ht1 : 1 ≤ t := by
      rw [htdef]
      have hNle : N ≤ 2 * (p + 2) - 1 := by
        rw [hNdef, hQdef]
        exact hN
      omega
    have ht'eq : t' = t + k - 2 := by
      rw [ht'def, htdef, hN'def]
      omega
    have ht'1 : 1 ≤ t' := by omega
    -- the induction hypothesis
    have hIH' := hIH (p + 1) (by omega) (by omega) G' hG'sum hG'pos hG'len
    have hIH'' : (1 + X / (3 * ((2 : ℝ) ^ (p + 1) - 1))) / 2 ≤
        LiuBangXiangYu.firstPlayerShare (List.ofFn G').flatten := by
      have h := hIH'
      rw [← hN'def, ← ht'def] at h
      simpa [X] using h
    -- the sum of the halved configuration is one
    have hG'sum1 : (List.ofFn G').flatten.sum = 1 := by
      rw [Submission.Obl.toponly_all_ge.sum_flatten_ofFn]
      simp only [hG'sum]
      rw [← Finset.sum_div, Submission.Obl.toponly_all_ge.geom_sum_two_fin]
      exact div_self (ne_of_gt hD1pos)
    -- alternating sum of the halved configuration
    have halt' : X / (3 * ((2 : ℝ) ^ (p + 1) - 1)) ≤ alt (List.ofFn G').flatten := by
      have h2 := two_mul_firstPlayerShare (List.ofFn G').flatten
      rw [hG'sum1] at h2
      linarith
    -- alternating sum of the rest, before halving
    have haltR : 2 * X / (3 * ((2 : ℝ) ^ (p + 2) - 1)) ≤ alt R := by
      have hmap : alt (R.map (fun x => x * s)) = s * alt R := alt_map_mul hspos R
      rw [← hG'flat] at hmap
      have h1 : X / (3 * ((2 : ℝ) ^ (p + 1) - 1)) ≤ s * alt R := by
        rw [← hmap]
        exact halt'
      have hD1 : (0 : ℝ) < 3 * ((2 : ℝ) ^ (p + 1) - 1) := by positivity
      have h2 : X ≤ s * alt R * (3 * ((2 : ℝ) ^ (p + 1) - 1)) :=
        (div_le_iff₀ hD1).mp h1
      have hsD : s * ((2 : ℝ) ^ (p + 1) - 1) = ((2 : ℝ) ^ (p + 2) - 1) / 2 := by
        rw [hsdef]
        field_simp
      have h3 : s * alt R * (3 * ((2 : ℝ) ^ (p + 1) - 1)) =
          alt R * (3 * ((2 : ℝ) ^ (p + 2) - 1) / 2) := by
        rw [show s * alt R * (3 * ((2 : ℝ) ^ (p + 1) - 1)) =
            alt R * (3 * (s * ((2 : ℝ) ^ (p + 1) - 1))) by ring, hsD]
        ring
      rw [h3] at h2
      have hpos2 : (0 : ℝ) < 3 * ((2 : ℝ) ^ (p + 2) - 1) / 2 := by positivity
      have h4 : X / (3 * ((2 : ℝ) ^ (p + 2) - 1) / 2) ≤ alt R :=
        (div_le_iff₀ hpos2).mpr h2
      have h5 : X / (3 * ((2 : ℝ) ^ (p + 2) - 1) / 2) =
          2 * X / (3 * ((2 : ℝ) ^ (p + 2) - 1)) := by
        field_simp
      rw [h5] at h4
      exact h4
    -- adding the bottom bin back
    have haltQ : (2 * X - 3) / (3 * ((2 : ℝ) ^ (p + 2) - 1)) ≤ alt Q := by
      have h1 : alt R - c ≤ alt Q := by
        have h := alt_append_le_of_nonneg B R hBnonneg hRnonneg
        rw [hBsum, ← hQ] at h
        exact h
      have h2 : c = 1 / ((2 : ℝ) ^ (p + 2) - 1) := hcdef
      have h3 : 2 * X / (3 * ((2 : ℝ) ^ (p + 2) - 1)) - c =
          (2 * X - 3) / (3 * ((2 : ℝ) ^ (p + 2) - 1)) := by
        rw [h2]
        field_simp
      linarith
    -- the arithmetic comparison
    have harith : (2 : ℝ) ^ t + (-1 : ℝ) ^ (t - 1) ≤ 2 * X - 3 := by
      have h := F_arith t k ht1 hk2
      rw [← ht'eq] at h
      simpa [X] using h
    -- the first-player share of `Q`
    have hfpsQ : 2 * LiuBangXiangYu.firstPlayerShare Q = 1 + alt Q := by
      have h := two_mul_firstPlayerShare Q
      rw [hQsum] at h
      exact h
    have hgoal : (1 + ((2 : ℝ) ^ t + (-1 : ℝ) ^ (t - 1)) /
        (3 * ((2 : ℝ) ^ (p + 2) - 1))) / 2 ≤ LiuBangXiangYu.firstPlayerShare Q := by
      have hden : (0 : ℝ) ≤ 3 * ((2 : ℝ) ^ (p + 2) - 1) := le_of_lt (by positivity)
      have hdiv : ((2 : ℝ) ^ t + (-1 : ℝ) ^ (t - 1)) /
          (3 * ((2 : ℝ) ^ (p + 2) - 1)) ≤ alt Q := by
        have hmono := div_le_div_of_nonneg_right harith hden
        linarith
      linarith
    have e3 : p + 2 = p + 1 + 1 := by omega
    rw [e3] at hgoal
    exact hgoal
