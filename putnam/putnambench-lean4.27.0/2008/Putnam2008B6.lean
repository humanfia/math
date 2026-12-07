import Mathlib

open Filter Topology Set Nat
open Matrix

def klimited (k n : ℕ) (s : Equiv.Perm (Fin n)) := ∀ i, |((s i) : ℤ) - i| ≤ k

private noncomputable def putnam_2008_b6_klimitedFinset (k n : ℕ) :
    Finset (Equiv.Perm (Fin n)) := by
  classical
  exact (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (klimited k n)

private def putnam_2008_b6_bandMatrix (k n : ℕ) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  fun i j => if |((i : ℤ) - (j : ℤ))| ≤ k then 1 else 0

private def putnam_2008_b6_diffBand (k n : ℕ) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  fun i j =>
    if (i : ℕ) = 0 then
      if (j : ℕ) ≤ k then 1 else 0
    else
      (if (i : ℕ) + k < n ∧ (j : ℕ) = (i : ℕ) + k then 1 else 0) +
      (if k < (i : ℕ) ∧ (j : ℕ) = (i : ℕ) - k - 1 then 1 else 0)

private def putnam_2008_b6_finGet {n : ℕ} (x : Fin n → ZMod 2) (t : ℕ) : ZMod 2 :=
  if h : t < n then x ⟨t, h⟩ else 0

private def putnam_2008_b6_badStart (k r : ℕ) : ℕ :=
  if r ≤ k + 1 then 0 else r - k - 1

private def putnam_2008_b6_badVec (k n : ℕ) : Fin n → ZMod 2 :=
  let m := 2 * k + 1
  let r := n % m
  let a := putnam_2008_b6_badStart k r
  fun j => if (j : ℕ) % m = a ∨ (j : ℕ) % m = a + 1 then 1 else 0

private lemma putnam_2008_b6_zmod2_add_eq_zero_iff_eq (a b : ZMod 2) :
    a + b = 0 ↔ a = b := by
  constructor
  · intro h
    calc
      a = -b := eq_neg_of_add_eq_zero_left h
      _ = b := ZMod.neg_eq_self_mod_two b
  · intro h
    subst a
    simpa [ZMod.neg_eq_self_mod_two b] using add_neg_cancel b

private lemma putnam_2008_b6_zmod2_eq_one_iff_ne_zero (a : ZMod 2) :
    a = 1 ↔ a ≠ 0 := by
  fin_cases a <;> norm_num

private lemma putnam_2008_b6_det_eq_permanent_zmod2
    {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n (ZMod 2)) :
    M.det = M.permanent := by
  rw [Matrix.det_apply', Matrix.permanent]
  apply Finset.sum_congr rfl
  intro σ _hσ
  have hsign : ((Equiv.Perm.sign σ : ℤˣ) : ZMod 2) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · simp [h]
    · simp [h, ZMod.neg_eq_self_mod_two]
  simp [hsign]

private lemma putnam_2008_b6_permanent_band_eq_filter_card (k n : ℕ) :
    (putnam_2008_b6_bandMatrix k n).permanent =
      ((putnam_2008_b6_klimitedFinset k n).card : ZMod 2) := by
  classical
  rw [Matrix.permanent]
  have hprod : ∀ s : Equiv.Perm (Fin n),
      (∏ i : Fin n, putnam_2008_b6_bandMatrix k n (s i) i) =
        (if klimited k n s then 1 else 0 : ZMod 2) := by
    intro s
    by_cases hs : klimited k n s
    · rw [if_pos hs]
      apply Finset.prod_eq_one
      intro i _hi
      simp [putnam_2008_b6_bandMatrix, hs i]
    · rw [if_neg hs]
      simp only [klimited] at hs
      push_neg at hs
      rcases hs with ⟨i, hi⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by
        simp [putnam_2008_b6_bandMatrix, hi])
  simp_rw [hprod]
  rw [putnam_2008_b6_klimitedFinset]
  rw [Finset.card_eq_sum_ones]
  rw [Finset.sum_filter]
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro a _ha
  by_cases h : klimited k n a <;> simp [h]

private lemma putnam_2008_b6_ncard_klimited_eq_filter_card (k n : ℕ) :
    Set.ncard {s : Equiv.Perm (Fin n) | klimited k n s} =
      (putnam_2008_b6_klimitedFinset k n).card := by
  classical
  rw [Set.ncard_eq_toFinset_card']
  simp [putnam_2008_b6_klimitedFinset]

private lemma putnam_2008_b6_diffBand_apply_zero
    (k n : ℕ) (i j : Fin n) (hi : (i : ℕ) = 0) :
    putnam_2008_b6_diffBand k n i j = putnam_2008_b6_bandMatrix k n i j := by
  classical
  simp [putnam_2008_b6_diffBand, putnam_2008_b6_bandMatrix, hi]

private lemma putnam_2008_b6_diffBand_apply_ne_zero
    (k n : ℕ) (i j : Fin n) (hi : (i : ℕ) ≠ 0) :
    putnam_2008_b6_diffBand k n i j =
      putnam_2008_b6_bandMatrix k n i j +
        putnam_2008_b6_bandMatrix k n ⟨(i : ℕ) - 1, by omega⟩ j := by
  classical
  simp [putnam_2008_b6_diffBand, putnam_2008_b6_bandMatrix, hi]
  split_ifs <;> simp only [abs_le] at * <;> first | omega | decide

private lemma putnam_2008_b6_diffBand_mulVec_zero
    (k n : ℕ) (x : Fin n → ZMod 2) (i : Fin n) (hi : (i : ℕ) = 0) :
    (putnam_2008_b6_diffBand k n *ᵥ x) i =
      (putnam_2008_b6_bandMatrix k n *ᵥ x) i := by
  classical
  simp only [Matrix.mulVec, dotProduct]
  simp_rw [putnam_2008_b6_diffBand_apply_zero k n i _ hi]

private lemma putnam_2008_b6_diffBand_mulVec_ne_zero
    (k n : ℕ) (x : Fin n → ZMod 2) (i : Fin n) (hi : (i : ℕ) ≠ 0) :
    (putnam_2008_b6_diffBand k n *ᵥ x) i =
      (putnam_2008_b6_bandMatrix k n *ᵥ x) i +
        (putnam_2008_b6_bandMatrix k n *ᵥ x) ⟨(i : ℕ) - 1, by omega⟩ := by
  classical
  simp only [Matrix.mulVec, dotProduct]
  simp_rw [putnam_2008_b6_diffBand_apply_ne_zero k n i _ hi]
  simp_rw [add_mul]
  rw [Finset.sum_add_distrib]

private lemma putnam_2008_b6_fin_sum_ite_val_eq_of_cond {c : Prop} [Decidable c]
    (n t : ℕ) (x : Fin n → ZMod 2) (ht : c → t < n) :
    (∑ j : Fin n, (if c ∧ (j : ℕ) = t then (1 : ZMod 2) else 0) * x j) =
      (if hc : c then x ⟨t, ht hc⟩ else 0) := by
  classical
  by_cases hc : c
  · simp only [hc, true_and, dite_true, ite_mul, one_mul, zero_mul]
    have hsingle : (Finset.univ.filter fun j : Fin n => (j : ℕ) = t) = {⟨t, ht hc⟩} := by
      ext j
      simp [Fin.ext_iff]
    rw [← Finset.sum_filter]
    simp [hsingle]
  · simp [hc]

private lemma putnam_2008_b6_diffBand_row_ne_zero
    (k n : ℕ) (x : Fin n → ZMod 2) (i : Fin n) (hi : (i : ℕ) ≠ 0) :
    (putnam_2008_b6_diffBand k n *ᵥ x) i =
      (if h : (i : ℕ) + k < n then x ⟨(i : ℕ) + k, h⟩ else 0) +
      (if h : k < (i : ℕ) then x ⟨(i : ℕ) - k - 1, by omega⟩ else 0) := by
  classical
  simp only [Matrix.mulVec, dotProduct, putnam_2008_b6_diffBand, hi, if_false]
  simp_rw [add_mul]
  rw [Finset.sum_add_distrib]
  congr 1
  · exact putnam_2008_b6_fin_sum_ite_val_eq_of_cond n ((i : ℕ) + k) x (fun h => h)
  · exact putnam_2008_b6_fin_sum_ite_val_eq_of_cond n ((i : ℕ) - k - 1) x (fun h => by omega)

private lemma putnam_2008_b6_band_det_zero_iff_exists_kernel
    (k n : ℕ) :
    (putnam_2008_b6_bandMatrix k n).det = 0 ↔
      ∃ x : Fin n → ZMod 2, putnam_2008_b6_bandMatrix k n *ᵥ x = 0 ∧ x ≠ 0 := by
  rw [← LinearMap.det_toLin']
  rw [LinearMap.det_eq_zero_iff_ker_ne_bot]
  constructor
  · intro h
    rw [Submodule.ne_bot_iff] at h
    rcases h with ⟨x, hxker, hxne⟩
    exact ⟨x, by simpa [Matrix.toLin'_apply] using hxker, hxne⟩
  · rintro ⟨x, hx, hxne⟩
    rw [Submodule.ne_bot_iff]
    exact ⟨x, by simpa [Matrix.toLin'_apply] using hx, hxne⟩

private lemma putnam_2008_b6_finGet_mod
    {n m : ℕ} (x : Fin n → ZMod 2) (hmpos : 0 < m)
    (hperiod : ∀ t, t + m < n →
      putnam_2008_b6_finGet x (t + m) = putnam_2008_b6_finGet x t) :
    ∀ t, t < n → putnam_2008_b6_finGet x t =
      putnam_2008_b6_finGet x (t % m) := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht
    by_cases htm : t < m
    · rw [Nat.mod_eq_of_lt htm]
    · have hle : m ≤ t := le_of_not_gt htm
      have hsub_lt : t - m < t := Nat.sub_lt (lt_of_lt_of_le hmpos hle) hmpos
      have hsub_add : t - m + m = t := Nat.sub_add_cancel hle
      calc
        putnam_2008_b6_finGet x t = putnam_2008_b6_finGet x (t - m) := by
          simpa [hsub_add] using (hperiod (t - m) (by simpa [hsub_add] using ht))
        _ = putnam_2008_b6_finGet x ((t - m) % m) := ih (t - m) hsub_lt (by omega)
        _ = putnam_2008_b6_finGet x (t % m) := by
          have hmod : (t - m) % m = t % m := by
            conv_rhs => rw [← Nat.sub_add_cancel hle]
            rw [Nat.add_mod_right]
          rw [hmod]

private lemma putnam_2008_b6_finGet_eq_zero_of_ge {n : ℕ} (x : Fin n → ZMod 2)
    {t : ℕ} (ht : n ≤ t) :
    putnam_2008_b6_finGet x t = 0 := by
  simp [putnam_2008_b6_finGet, not_lt_of_ge ht]

private lemma putnam_2008_b6_boundary_residue_contra
    {m r s d k : ℕ} (hrlt : r < m) (hslt : s < r)
    (hdle : d ≤ m) (hmod : r = (s + d) % m)
    (hsrow : r ≤ s + k + 1) (hdk : k + 1 < d) : False := by
  by_cases hsmall : s + d < m
  · have hmod' : (s + d) % m = s + d := Nat.mod_eq_of_lt hsmall
    omega
  · have hrepr : s + d = (s + d - m) + m := by omega
    have hsublt : s + d - m < m := by omega
    have hmod' : (s + d) % m = s + d - m := by
      conv_lhs => rw [hrepr]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsublt]
    omega

private lemma putnam_2008_b6_bad_row_zero_sum
    (n k m a : ℕ) (hmk : k < m) (ha : a + 1 ≤ k) (han : a + 1 < n) :
    (∑ j : Fin n,
      if (j : ℕ) ≤ k then
        (if (j : ℕ) % m = a ∨ (j : ℕ) % m = a + 1 then (1 : ZMod 2) else 0)
      else 0) = 0 := by
  classical
  let ia : Fin n := ⟨a, by omega⟩
  let ib : Fin n := ⟨a + 1, han⟩
  trans ∑ j : Fin n, (if j = ia then (1 : ZMod 2) else if j = ib then 1 else 0)
  · apply Finset.sum_congr rfl
    intro j _hj
    by_cases hja : j = ia
    · subst j
      have ham : a < m := by omega
      have hak : a ≤ k := by omega
      simp [ia, hak, Nat.mod_eq_of_lt ham]
    · by_cases hjb : j = ib
      · subst j
        have ha1m : a + 1 < m := by omega
        have ha1k : a + 1 ≤ k := ha
        simp [ib, ha1k, Nat.mod_eq_of_lt ha1m]
      · have hjne_a : (j : ℕ) ≠ a := by
          intro hv
          exact hja (Fin.ext hv)
        have hjne_b : (j : ℕ) ≠ a + 1 := by
          intro hv
          exact hjb (Fin.ext hv)
        by_cases hjk : (j : ℕ) ≤ k
        · have hjltm : (j : ℕ) < m := lt_of_le_of_lt hjk hmk
          simp [hja, hjb, hjk, Nat.mod_eq_of_lt hjltm, hjne_a, hjne_b]
        · simp [hja, hjb, hjk]
  · have hfun : ∀ j : Fin n,
        (if j = ia then (1 : ZMod 2) else if j = ib then 1 else 0) =
          (if j ∈ ({ia, ib} : Finset (Fin n)) then 1 else 0) := by
      intro j
      by_cases hja : j = ia
      · simp [hja]
      · by_cases hjb : j = ib
        · simp [hjb]
        · simp [hja, hjb]
    simp_rw [hfun]
    rw [← Finset.sum_filter]
    have hfilter : (Finset.univ.filter fun j : Fin n => j ∈ ({ia, ib} : Finset (Fin n))) =
        {ia, ib} := by
      ext j
      simp
    rw [hfilter]
    have hne : ia ≠ ib := by
      intro h
      have hv := congrArg Fin.val h
      dsimp [ia, ib] at hv
      omega
    simp [hne]
    native_decide

private lemma putnam_2008_b6_band_mulVec_zero_of_diffBand_mulVec_zero
    (k n : ℕ) (x : Fin n → ZMod 2)
    (hB : putnam_2008_b6_diffBand k n *ᵥ x = 0) :
    putnam_2008_b6_bandMatrix k n *ᵥ x = 0 := by
  classical
  ext i
  have hrow : ∀ t (ht : t < n),
      (putnam_2008_b6_bandMatrix k n *ᵥ x) ⟨t, ht⟩ = 0 := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro ht
      by_cases ht0 : t = 0
      · subst t
        have hd := congrFun hB (⟨0, ht⟩ : Fin n)
        simpa [putnam_2008_b6_diffBand_mulVec_zero k n x ⟨0, ht⟩ rfl] using hd
      · have hprev_lt : t - 1 < t := Nat.sub_lt (by omega : 0 < t) (by omega)
        have hprev_n : t - 1 < n := by omega
        have hprev := ih (t - 1) hprev_lt hprev_n
        have hd := congrFun hB (⟨t, ht⟩ : Fin n)
        have hdiff := putnam_2008_b6_diffBand_mulVec_ne_zero k n x (⟨t, ht⟩ : Fin n)
          (by simpa using ht0)
        rw [hdiff] at hd
        have hpred_eq : (⟨(⟨t, ht⟩ : Fin n).val - 1, by omega⟩ : Fin n) =
            ⟨t - 1, hprev_n⟩ := by
          apply Fin.ext
          simp
        rw [hpred_eq, hprev, add_zero] at hd
        exact hd
  exact hrow i i.isLt

private lemma putnam_2008_b6_kernel_trivial_of_good
    (n k : ℕ) (hn : 0 < n)
    (hgood : n % (2 * k + 1) = 0 ∨ n % (2 * k + 1) = 1)
    {x : Fin n → ZMod 2}
    (hMx : putnam_2008_b6_bandMatrix k n *ᵥ x = 0) :
    x = 0 := by
  classical
  let m := 2 * k + 1
  have hmpos : 0 < m := by dsimp [m]; omega
  have hBzero : putnam_2008_b6_diffBand k n *ᵥ x = 0 := by
    ext i
    by_cases hi : (i : ℕ) = 0
    · rw [putnam_2008_b6_diffBand_mulVec_zero k n x i hi, hMx]
    · rw [putnam_2008_b6_diffBand_mulVec_ne_zero k n x i hi, hMx]
      simp
  have hrow : ∀ i, i < n → i ≠ 0 →
      (if h : i + k < n then putnam_2008_b6_finGet x (i + k) else 0) +
      (if h : k < i then putnam_2008_b6_finGet x (i - k - 1) else 0) = 0 := by
    intro i hin hi0
    have hfin : (⟨i, hin⟩ : Fin n).val ≠ 0 := by simpa using hi0
    have h := congrFun hBzero (⟨i, hin⟩ : Fin n)
    rw [putnam_2008_b6_diffBand_row_ne_zero k n x ⟨i, hin⟩ hfin] at h
    by_cases h1 : i + k < n
    · by_cases h2 : k < i
      · have hsub : i - k - 1 < n := by omega
        simp [h1, h2, putnam_2008_b6_finGet, hsub] at h ⊢
        exact h
      · simp [h1, h2, putnam_2008_b6_finGet] at h ⊢
        exact h
    · by_cases h2 : k < i
      · have hsub : i - k - 1 < n := by omega
        simp [h1, h2, putnam_2008_b6_finGet, hsub] at h ⊢
        exact h
      · simp [h1, h2] at h ⊢
  have hperiod : ∀ t, t + m < n →
      putnam_2008_b6_finGet x (t + m) = putnam_2008_b6_finGet x t := by
    intro t ht
    let i := t + k + 1
    have hi_n : i < n := by dsimp [i, m] at *; omega
    have hi0 : i ≠ 0 := by dsimp [i]; omega
    have hrowi := hrow i hi_n hi0
    have hright : i + k < n := by dsimp [i, m] at *; omega
    have hleft : k < i := by dsimp [i]; omega
    simp [hright, hleft, i] at hrowi
    have hidx1 : t + k + 1 + k = t + m := by dsimp [m]; omega
    have hidx0 : t + k + 1 - k - 1 = t := by omega
    simpa [hidx1, hidx0] using
      (putnam_2008_b6_zmod2_add_eq_zero_iff_eq _ _).mp hrowi
  have hred := putnam_2008_b6_finGet_mod x hmpos hperiod
  have hleftzero : ∀ r, k < r → r < m → r < n →
      putnam_2008_b6_finGet x r = 0 := by
    intro r hkr hrm hrn
    have hi_n : r - k < n := by omega
    have hi0 : r - k ≠ 0 := by omega
    have hrowi := hrow (r - k) hi_n hi0
    have hright : r - k + k < n := by omega
    have hnotleft : ¬ k < r - k := by dsimp [m] at hrm; omega
    simp [hright, hnotleft] at hrowi
    simpa [Nat.sub_add_cancel (le_of_lt hkr)] using hrowi
  have hrow0sum : ∀ h0 : 0 < n,
      (∑ j : Fin n, if (j : ℕ) ≤ k then x j else 0) = 0 := by
    intro h0
    have h := congrFun hBzero (⟨0, h0⟩ : Fin n)
    simpa [Matrix.mulVec, dotProduct, putnam_2008_b6_diffBand] using h
  rcases hgood with hmod0 | hmod1
  · have hmod0m : n % m = 0 := by simpa [m] using hmod0
    have hmle : m ≤ n := by
      by_contra hmn
      have hnlt : n < m := lt_of_not_ge hmn
      have hsmall := Nat.mod_eq_of_lt hnlt
      omega
    have hrightzero : ∀ r, r < k → putnam_2008_b6_finGet x r = 0 := by
      intro r hr
      let t := n - m + r
      have ht_lt : t < n := by dsimp [t]; omega
      let i := t + k + 1
      have hi_n : i < n := by dsimp [i, t, m] at *; omega
      have hi0 : i ≠ 0 := by dsimp [i, t]; omega
      have hrowi := hrow i hi_n hi0
      have hnotright : ¬ i + k < n := by dsimp [i, t, m] at *; omega
      have hleft : k < i := by dsimp [i, t]; omega
      simp [hnotright, hleft] at hrowi
      have htzero : putnam_2008_b6_finGet x t = 0 := by
        have hidx : n - m + r + k + 1 - k - 1 = t := by dsimp [t]; omega
        simpa [i, t, hidx] using hrowi
      have hnm_mod : (n - m) % m = 0 := by
        have hsame : (n - m) % m = n % m := by
          conv_rhs => rw [← Nat.sub_add_cancel hmle]
          rw [Nat.add_mod_right]
        simp [hsame, hmod0m]
      have htmod : t % m = r := by
        dsimp [t]
        rw [Nat.add_mod, hnm_mod, zero_add, Nat.mod_eq_of_lt (by omega : r < m)]
        exact Nat.mod_eq_of_lt (by omega : r < m)
      have hrt := hred t ht_lt
      rw [htmod] at hrt
      simpa [hrt] using htzero
    have hreszero : ∀ r, r < m → r ≠ k → putnam_2008_b6_finGet x r = 0 := by
      intro r hrm hrne
      by_cases hrlt : r < k
      · exact hrightzero r hrlt
      · have hgt : k < r := by omega
        exact hleftzero r hgt hrm (by omega)
    have hk_lt_n : k < n := by dsimp [m] at hmle; omega
    have hkzero : putnam_2008_b6_finGet x k = 0 := by
      have hsum := hrow0sum hn
      have hsum_eq : (∑ j : Fin n, if (j : ℕ) ≤ k then x j else 0) =
          x ⟨k, hk_lt_n⟩ := by
        trans (if ((⟨k, hk_lt_n⟩ : Fin n) : ℕ) ≤ k then x ⟨k, hk_lt_n⟩ else 0)
        · apply Finset.sum_eq_single (s := Finset.univ) (a := (⟨k, hk_lt_n⟩ : Fin n))
            (f := fun j : Fin n => if (j : ℕ) ≤ k then x j else 0)
          · intro b _hb hbne
            by_cases hbk : (b : ℕ) ≤ k
            · have hbval_ne : (b : ℕ) ≠ k := by
                intro hbval
                exact hbne (Fin.ext hbval)
              have hblt : (b : ℕ) < k := lt_of_le_of_ne hbk hbval_ne
              have hbzero := hrightzero (b : ℕ) hblt
              have hbzero' : x b = 0 := by
                simpa [putnam_2008_b6_finGet, b.isLt] using hbzero
              simp [hbk, hbzero']
            · simp [hbk]
          · intro hnot
            exact False.elim (hnot (Finset.mem_univ _))
        · simp
      have hxk : x ⟨k, hk_lt_n⟩ = 0 := by simpa [hsum_eq] using hsum
      simpa [putnam_2008_b6_finGet, hk_lt_n] using hxk
    funext i
    have hi_red := hred (i : ℕ) i.isLt
    have hres : putnam_2008_b6_finGet x ((i : ℕ) % m) = 0 := by
      by_cases hmk : (i : ℕ) % m = k
      · simpa [hmk] using hkzero
      · exact hreszero ((i : ℕ) % m) (Nat.mod_lt _ hmpos) hmk
    have hival : putnam_2008_b6_finGet x (i : ℕ) = 0 := by
      rw [hi_red]
      exact hres
    simpa [putnam_2008_b6_finGet, i.isLt] using hival
  · have hmod1m : n % m = 1 := by simpa [m] using hmod1
    have hzero_one : ∀ r, 1 ≤ r → r ≤ k → putnam_2008_b6_finGet x r = 0 := by
      intro r hrpos hrle
      by_cases hrn : r < n
      · have hm1le : m + 1 ≤ n := by
          by_contra hmn
          have hn_le_m : n ≤ m := by omega
          rcases lt_or_eq_of_le hn_le_m with hnlt | hneq
          · have hsmall := Nat.mod_eq_of_lt hnlt
            omega
          · subst n
            rw [Nat.mod_self] at hmod1m
            norm_num at hmod1m
        let t := n - (m + 1) + r
        have ht_lt : t < n := by dsimp [t]; omega
        let i := t + k + 1
        have hi_n : i < n := by dsimp [i, t, m] at *; omega
        have hi0 : i ≠ 0 := by dsimp [i, t]; omega
        have hrowi := hrow i hi_n hi0
        have hnotright : ¬ i + k < n := by dsimp [i, t, m] at *; omega
        have hleft : k < i := by dsimp [i, t]; omega
        simp [hnotright, hleft] at hrowi
        have htzero : putnam_2008_b6_finGet x t = 0 := by
          have hidx : n - (m + 1) + r + k + 1 - k - 1 = t := by dsimp [t]; omega
          simpa [i, t, hidx] using hrowi
        have hnm_mod : (n - (m + 1)) % m = 0 := by
          have hle : m + 1 ≤ n := hm1le
          have hsame : (n - (m + 1)) % m = (n - 1) % m := by
            have hrewrite : n - (m + 1) + m = n - 1 := by omega
            conv_rhs => rw [← hrewrite]
            rw [Nat.add_mod_right]
          have hn1mod : (n - 1) % m = 0 := by
            have hn_eq : n = 1 + m * (n / m) := by
              calc
                n = n % m + m * (n / m) := (Nat.mod_add_div n m).symm
                _ = 1 + m * (n / m) := by rw [hmod1m]
            have hn1_eq : n - 1 = m * (n / m) := by omega
            rw [hn1_eq, Nat.mul_mod_right]
          simp [hsame, hn1mod]
        have htmod : t % m = r := by
          dsimp [t]
          rw [Nat.add_mod, hnm_mod, zero_add, Nat.mod_eq_of_lt (by omega : r < m)]
          exact Nat.mod_eq_of_lt (by omega : r < m)
        have hrt := hred t ht_lt
        rw [htmod] at hrt
        simpa [hrt] using htzero
      · exact putnam_2008_b6_finGet_eq_zero_of_ge x (le_of_not_gt hrn)
    have hreszero : ∀ r, r < m → r ≠ 0 → putnam_2008_b6_finGet x r = 0 := by
      intro r hrm hrne
      by_cases hrle : r ≤ k
      · have hrpos : 1 ≤ r := by omega
        exact hzero_one r hrpos hrle
      · have hgt : k < r := by omega
        by_cases hrn : r < n
        · exact hleftzero r hgt hrm hrn
        · exact putnam_2008_b6_finGet_eq_zero_of_ge x (le_of_not_gt hrn)
    have hzero_lt_n : (0 : ℕ) < n := hn
    have h0zero : putnam_2008_b6_finGet x 0 = 0 := by
      have hsum := hrow0sum hn
      have hsum_eq : (∑ j : Fin n, if (j : ℕ) ≤ k then x j else 0) =
          x ⟨0, hzero_lt_n⟩ := by
        trans (if ((⟨0, hzero_lt_n⟩ : Fin n) : ℕ) ≤ k then x ⟨0, hzero_lt_n⟩ else 0)
        · apply Finset.sum_eq_single (s := Finset.univ) (a := (⟨0, hzero_lt_n⟩ : Fin n))
            (f := fun j : Fin n => if (j : ℕ) ≤ k then x j else 0)
          · intro b _hb hbne
            by_cases hbk : (b : ℕ) ≤ k
            · have hbval_ne : (b : ℕ) ≠ 0 := by
                intro hbval
                exact hbne (Fin.ext hbval)
              have hbpos : 1 ≤ (b : ℕ) := by omega
              have hbzero := hzero_one (b : ℕ) hbpos hbk
              have hbzero' : x b = 0 := by
                simpa [putnam_2008_b6_finGet, b.isLt] using hbzero
              simp [hbk, hbzero']
            · simp [hbk]
          · intro hnot
            exact False.elim (hnot (Finset.mem_univ _))
        · simp
      have hx0 : x ⟨0, hzero_lt_n⟩ = 0 := by simpa [hsum_eq] using hsum
      simpa [putnam_2008_b6_finGet, hzero_lt_n] using hx0
    funext i
    have hi_red := hred (i : ℕ) i.isLt
    have hres : putnam_2008_b6_finGet x ((i : ℕ) % m) = 0 := by
      by_cases hm0 : (i : ℕ) % m = 0
      · simpa [hm0] using h0zero
      · exact hreszero ((i : ℕ) % m) (Nat.mod_lt _ hmpos) hm0
    have hival : putnam_2008_b6_finGet x (i : ℕ) = 0 := by
      rw [hi_red]
      exact hres
    simpa [putnam_2008_b6_finGet, i.isLt] using hival

private lemma putnam_2008_b6_exists_kernel_of_bad
    (n k : ℕ)
    (hbad : ¬(n % (2 * k + 1) = 0 ∨ n % (2 * k + 1) = 1)) :
    ∃ x : Fin n → ZMod 2, putnam_2008_b6_bandMatrix k n *ᵥ x = 0 ∧ x ≠ 0 := by
  classical
  let m := 2 * k + 1
  let r := n % m
  let a := putnam_2008_b6_badStart k r
  let x := putnam_2008_b6_badVec k n
  have hmpos : 0 < m := by dsimp [m]; omega
  have hbadm : ¬(n % m = 0 ∨ n % m = 1) := by simpa [m] using hbad
  have hrlt : r < m := by simpa [r] using Nat.mod_lt n hmpos
  have hrne0 : r ≠ 0 := by
    intro h
    exact hbadm (Or.inl (by simpa [r] using h))
  have hrne1 : r ≠ 1 := by
    intro h
    exact hbadm (Or.inr (by simpa [r] using h))
  have hrge2 : 2 ≤ r := by omega
  have hrle2k : r ≤ 2 * k := by dsimp [m] at hrlt; omega
  have ha1le : a + 1 ≤ k := by
    dsimp [a, putnam_2008_b6_badStart]
    split_ifs with hcase <;> omega
  have haltm : a + 1 < m := by dsimp [m] at ha1le ⊢; omega
  have halt : a < m := by omega
  have ha1lt_n : a + 1 < n := by
    by_cases hmn : m ≤ n
    · omega
    · have hnlt : n < m := lt_of_not_ge hmn
      have hsmall : r = n := by simpa [r] using Nat.mod_eq_of_lt hnlt
      dsimp [a, putnam_2008_b6_badStart]
      split_ifs with hcase <;> omega
  have ha_lt_r : a < r := by
    dsimp [a, putnam_2008_b6_badStart]
    split_ifs with hcase <;> omega
  have ha1_lt_r : a + 1 < r := by
    dsimp [a, putnam_2008_b6_badStart]
    split_ifs with hcase <;> omega
  have hr_le_a_row : r ≤ a + k + 1 := by
    dsimp [a, putnam_2008_b6_badStart]
    split_ifs with hcase <;> omega
  have hr_le_a1_row : r ≤ (a + 1) + k + 1 := by
    omega
  have hrow0 : ∀ i : Fin n, (i : ℕ) = 0 →
      (putnam_2008_b6_diffBand k n *ᵥ x) i = 0 := by
    intro i hi
    simp only [Matrix.mulVec, dotProduct, putnam_2008_b6_diffBand, hi, if_true,
      ite_mul, one_mul, zero_mul]
    simpa [x, putnam_2008_b6_badVec, m, r, a] using
      putnam_2008_b6_bad_row_zero_sum n k m a (by dsimp [m]; omega) ha1le ha1lt_n
  have hrow_ne : ∀ i : Fin n, (i : ℕ) ≠ 0 →
      (putnam_2008_b6_diffBand k n *ᵥ x) i = 0 := by
    intro i hi0
    rw [putnam_2008_b6_diffBand_row_ne_zero k n x i hi0]
    by_cases hR : (i : ℕ) + k < n
    · by_cases hL : k < (i : ℕ)
      · simp [hR, hL]
        have hidx : (i : ℕ) + k = ((i : ℕ) - k - 1) + m := by dsimp [m]; omega
        have hmod : ((i : ℕ) + k) % m = (((i : ℕ) - k - 1) % m) := by
          rw [hidx, Nat.add_mod_right]
        by_cases hs :
            ((i : ℕ) - k - 1) % m = a ∨ ((i : ℕ) - k - 1) % m = a + 1
        · simp [x, putnam_2008_b6_badVec, m, r, a, hmod, hs]
          native_decide
        · simp [x, putnam_2008_b6_badVec, m, r, a, hmod, hs]
      · simp [hR, hL]
        have htltm : (i : ℕ) + k < m := by dsimp [m]; omega
        have htgt : k < (i : ℕ) + k := by omega
        have hne_a : ((i : ℕ) + k) % m ≠ a := by
          rw [Nat.mod_eq_of_lt htltm]
          omega
        have hne_a1 : ((i : ℕ) + k) % m ≠ a + 1 := by
          rw [Nat.mod_eq_of_lt htltm]
          omega
        simp [x, putnam_2008_b6_badVec, m, r, a, hne_a, hne_a1]
    · by_cases hL : k < (i : ℕ)
      · simp [hR, hL]
        let t := (i : ℕ) - k - 1
        have ht_lt_n : t < n := by dsimp [t]; omega
        have ht_i : t + k + 1 < n := by dsimp [t]; omega
        have hnot_sel : ¬(t % m = a ∨ t % m = a + 1) := by
          intro hs
          have htadd : n = t + (n - t) := by
            rw [Nat.add_sub_of_le (le_of_lt ht_lt_n)]
          have hdle : n - t ≤ m := by dsimp [t, m] at *; omega
          rcases hs with hs | hs
          · have hmod : r = (a + (n - t)) % m := by
              rw [← show n % m = r from rfl, htadd]
              rw [Nat.add_mod, hs]
              conv_rhs => rw [Nat.add_mod, Nat.mod_eq_of_lt halt]
              rw [show t + (n - t) - t = n - t by omega]
            exact putnam_2008_b6_boundary_residue_contra hrlt ha_lt_r hdle hmod
              hr_le_a_row (by dsimp [t] at *; omega)
          · have hmod : r = ((a + 1) + (n - t)) % m := by
              rw [← show n % m = r from rfl, htadd]
              rw [Nat.add_mod, hs]
              conv_rhs => rw [Nat.add_mod, Nat.mod_eq_of_lt haltm]
              rw [show t + (n - t) - t = n - t by omega]
            exact putnam_2008_b6_boundary_residue_contra hrlt ha1_lt_r hdle hmod
              hr_le_a1_row (by dsimp [t] at *; omega)
        simp [x, putnam_2008_b6_badVec, m, r, a, t, hnot_sel]
      · simp [hR, hL]
  have hB : putnam_2008_b6_diffBand k n *ᵥ x = 0 := by
    ext i
    by_cases hi : (i : ℕ) = 0
    · exact hrow0 i hi
    · exact hrow_ne i hi
  refine ⟨x, putnam_2008_b6_band_mulVec_zero_of_diffBand_mulVec_zero k n x hB, ?_⟩
  intro hx0
  have ha_lt_n : a < n := by omega
  have hx0at := congrFun hx0 (⟨a, ha_lt_n⟩ : Fin n)
  have hxaval : x ⟨a, ha_lt_n⟩ = 1 := by
    dsimp [x, putnam_2008_b6_badVec, m, r, a]
    rw [Nat.mod_eq_of_lt halt]
    simp [a, r, m]
  rw [hx0at] at hxaval
  norm_num at hxaval
/--
Let $n$ and $k$ be positive integers. Say that a permutation $\sigma$ of $\{1,2,\dots,n\} is $k-limited$ if \|\sigma(i) - i\| \leq k$ for all $i$. Prove that the number of $k-limited$ permutations $\{1,2,\dots,n\}$ is odd if and only if $n \equiv 0$ or $1 (mod 2k+1)$.
-/
theorem putnam_2008_b6
(n k : ℕ)
(hnk : n > 0 ∧ k > 0)
: Odd (Set.ncard {s : Equiv.Perm (Fin n) | klimited k n s}) ↔ (n ≡ 0 [MOD 2*k+1] ∨ n ≡ 1 [MOD 2*k+1]) :=
by
  classical
  have hn : 0 < n := hnk.1
  have hk : 0 < k := hnk.2
  have hcount_det :
      ((Set.ncard {s : Equiv.Perm (Fin n) | klimited k n s} : ℕ) : ZMod 2) =
        (putnam_2008_b6_bandMatrix k n).det := by
    rw [putnam_2008_b6_ncard_klimited_eq_filter_card k n]
    rw [← putnam_2008_b6_permanent_band_eq_filter_card k n]
    rw [← putnam_2008_b6_det_eq_permanent_zmod2 (putnam_2008_b6_bandMatrix k n)]
  have hdet_good :
      (putnam_2008_b6_bandMatrix k n).det = 1 ↔
        n % (2 * k + 1) = 0 ∨ n % (2 * k + 1) = 1 := by
    constructor
    · intro hdet1
      by_contra hbad
      have hker := putnam_2008_b6_exists_kernel_of_bad n k hbad
      have hdet0 := (putnam_2008_b6_band_det_zero_iff_exists_kernel k n).2 hker
      rw [hdet1] at hdet0
      exact (one_ne_zero : (1 : ZMod 2) ≠ 0) hdet0
    · intro hgood
      have hdet_ne_zero : (putnam_2008_b6_bandMatrix k n).det ≠ 0 := by
        intro hdet0
        rcases (putnam_2008_b6_band_det_zero_iff_exists_kernel k n).1 hdet0 with
          ⟨x, hMx, hxne⟩
        exact hxne (putnam_2008_b6_kernel_trivial_of_good n k hn hgood hMx)
      exact (putnam_2008_b6_zmod2_eq_one_iff_ne_zero _).2 hdet_ne_zero
  have hmodEq :
      (n ≡ 0 [MOD 2 * k + 1] ∨ n ≡ 1 [MOD 2 * k + 1]) ↔
        n % (2 * k + 1) = 0 ∨ n % (2 * k + 1) = 1 := by
    have hm1 : 1 < 2 * k + 1 := by omega
    constructor
    · rintro (h0 | h1)
      · exact Or.inl ((by simpa [Nat.ModEq] using h0) : n % (2 * k + 1) = 0)
      · exact Or.inr ((by
          simpa [Nat.ModEq, Nat.mod_eq_of_lt hm1] using h1) :
          n % (2 * k + 1) = 1)
    · rintro (h0 | h1)
      · exact Or.inl (by simpa [Nat.ModEq] using h0)
      · exact Or.inr (by
          simpa [Nat.ModEq, Nat.mod_eq_of_lt hm1] using h1)
  rw [← ZMod.natCast_eq_one_iff_odd]
  rw [hcount_det]
  rw [hdet_good]
  exact hmodEq.symm
