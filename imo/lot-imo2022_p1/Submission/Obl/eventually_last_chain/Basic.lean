import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.Obl.eventually_last_chain.Basic`

Auxiliary material for `Submission.eventually_last_chain`: the number of maximal
runs of equal coins in a list and in a row, the elementary theory of the chains
`Row.chainLeft`/`Row.chainRight`, and the fact that moving a chain to the front
never increases the number of maximal runs, and strictly decreases it unless the
moved chain was the last one.
-/

namespace Submission.Obl.eventually_last_chain

open Imo2022P1

variable {n : ℕ}

/-! ### Runs of a list -/

def descCount : List Coin → ℕ
  | [] => 0
  | [_] => 0
  | x :: y :: t => (if x = y then 0 else 1) + descCount (y :: t)

def numRuns : List Coin → ℕ
  | [] => 0
  | [_] => 1
  | x :: y :: t => (if x = y then 0 else 1) + numRuns (y :: t)

def joinCost (l₁ l₂ : List Coin) : ℕ :=
  match l₁.getLast?, l₂.head? with
  | some a, some b => if a = b then 0 else 1
  | _, _ => 0

theorem descCount_nil : descCount ([] : List Coin) = 0 := rfl
theorem descCount_cons_cons (x y : Coin) (t : List Coin) :
    descCount (x :: y :: t) = (if x = y then 0 else 1) + descCount (y :: t) := rfl

theorem numRuns_nil : numRuns ([] : List Coin) = 0 := rfl
theorem numRuns_singleton (x : Coin) : numRuns [x] = 1 := rfl
theorem numRuns_cons_cons (x y : Coin) (t : List Coin) :
    numRuns (x :: y :: t) = (if x = y then 0 else 1) + numRuns (y :: t) := rfl

theorem joinCost_nil_right (l : List Coin) : joinCost l [] = 0 := by simp [joinCost]
theorem joinCost_nil_left (l : List Coin) : joinCost [] l = 0 := by simp [joinCost]

theorem joinCost_cons_cons (x y : Coin) (t l₂ : List Coin) :
    joinCost (x :: y :: t) l₂ = joinCost (y :: t) l₂ := by
  simp [joinCost]

theorem numRuns_eq_descCount (l : List Coin) :
    numRuns l = descCount l + if l = [] then 0 else 1 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases l with
    | nil => rfl
    | cons y t =>
      rw [numRuns_cons_cons, descCount_cons_cons, ih]
      have h1 : (x :: y :: t) ≠ [] := List.cons_ne_nil _ _
      have h2 : (y :: t) ≠ [] := List.cons_ne_nil _ _
      simp only [h1, h2, ↓reduceIte]
      omega

theorem numRuns_eq_descCount_add_one (l : List Coin) (h : l ≠ []) :
    numRuns l = descCount l + 1 := by
  rw [numRuns_eq_descCount]
  simp [h]

theorem descCount_append (l₁ l₂ : List Coin) :
    descCount (l₁ ++ l₂) = descCount l₁ + descCount l₂ + joinCost l₁ l₂ := by
  induction l₁ with
  | nil => simp [descCount, joinCost]
  | cons x l ih =>
    cases l with
    | nil =>
      cases l₂ with
      | nil => simp [descCount, joinCost]
      | cons y t => simp [descCount, joinCost]; omega
    | cons y t =>
      have ih' := ih
      simp only [List.cons_append] at ih'
      have step1 : descCount ((x :: y :: t) ++ l₂) =
          (if x = y then 0 else 1) + descCount (y :: (t ++ l₂)) := by
        simp only [List.cons_append, descCount_cons_cons]
      rw [step1, ih', descCount_cons_cons, joinCost_cons_cons]
      omega

theorem coin_eq_of_ne_of_ne (x y z : Coin) (hy : y ≠ x) (hz : z ≠ x) : y = z := by
  cases x <;> cases y <;> cases z <;> simp_all

theorem descCount_rotate_le {x : Coin} {M L S : List Coin}
    (hM : M ≠ [])
    (hMx : ∀ y ∈ M, y = x)
    (hLx : ∀ y, L.getLast? = some y → y ≠ x)
    (hSx : ∀ z, S.head? = some z → z ≠ x)
    (htwo : ∀ y z : Coin, y ≠ x → z ≠ x → y = z) :
    descCount (M ++ L ++ S) ≤ descCount (L ++ M ++ S) := by
  have hlastM : M.getLast? = some x := by
    rw [List.getLast?_eq_some_getLast hM]
    exact congrArg some (hMx _ (List.getLast_mem hM))
  have hheadM : M.head? = some x := by
    rw [List.head?_eq_some_head hM]
    exact congrArg some (hMx _ (List.head_mem hM))
  rw [descCount_append (M ++ L) S, descCount_append M L,
      descCount_append (L ++ M) S, descCount_append L M]
  have key : joinCost M L + joinCost (M ++ L) S ≤ joinCost L M + joinCost (L ++ M) S := by
    by_cases hL : L = []
    · subst hL
      simp [joinCost, hlastM]
    · have hlastL : L.getLast? = some (L.getLast hL) := List.getLast?_eq_some_getLast hL
      have hlastLne : L.getLast hL ≠ x := hLx _ hlastL
      have hheadL : L.head? = some (L.head hL) := List.head?_eq_some_head hL
      have hML : joinCost M L = if x = L.head hL then 0 else 1 := by
        rw [joinCost, hlastM, hheadL]
      have hLM : joinCost L M = 1 := by
        rw [joinCost, hlastL, hheadM]
        simp [hlastLne]
      rw [hML, hLM]
      by_cases hS : S = []
      · subst hS
        simp [joinCost]
        split_ifs <;> omega
      · have hheadS : S.head? = some (S.head hS) := List.head?_eq_some_head hS
        have hheadSne : S.head hS ≠ x := hSx _ hheadS
        have hlastML : (M ++ L).getLast? = some (L.getLast hL) := by
          rw [List.getLast?_append_of_ne_nil M hL, hlastL]
        have hlastLM : (L ++ M).getLast? = some x := by
          rw [List.getLast?_append_of_ne_nil L hM, hlastM]
        have hj1 : joinCost (M ++ L) S = 0 := by
          rw [joinCost, hlastML, hheadS]
          have : L.getLast hL = S.head hS := htwo _ _ hlastLne hheadSne
          simp [this]
        have hxne : x ≠ S.head hS := fun h => hheadSne h.symm
        have hj2 : joinCost (L ++ M) S = 1 := by
          rw [joinCost, hlastLM, hheadS]
          simp [hxne]
        rw [hj1, hj2]
        split_ifs <;> omega
  omega

theorem descCount_rotate_lt {x : Coin} {M L S : List Coin}
    (hM : M ≠ [])
    (hMx : ∀ y ∈ M, y = x)
    (hLx : ∀ y, L.getLast? = some y → y ≠ x)
    (hSx : ∀ z, S.head? = some z → z ≠ x)
    (htwo : ∀ y z : Coin, y ≠ x → z ≠ x → y = z)
    (hL : L ≠ []) (hS : S ≠ []) :
    descCount (M ++ L ++ S) < descCount (L ++ M ++ S) := by
  have hlastM : M.getLast? = some x := by
    rw [List.getLast?_eq_some_getLast hM]
    exact congrArg some (hMx _ (List.getLast_mem hM))
  have hheadM : M.head? = some x := by
    rw [List.head?_eq_some_head hM]
    exact congrArg some (hMx _ (List.head_mem hM))
  rw [descCount_append (M ++ L) S, descCount_append M L,
      descCount_append (L ++ M) S, descCount_append L M]
  have hlastL : L.getLast? = some (L.getLast hL) := List.getLast?_eq_some_getLast hL
  have hlastLne : L.getLast hL ≠ x := hLx _ hlastL
  have hheadS : S.head? = some (S.head hS) := List.head?_eq_some_head hS
  have hheadSne : S.head hS ≠ x := hSx _ hheadS
  have hheadL : L.head? = some (L.head hL) := List.head?_eq_some_head hL
  have hML : joinCost M L = if x = L.head hL then 0 else 1 := by
    rw [joinCost, hlastM, hheadL]
  have hLM : joinCost L M = 1 := by
    rw [joinCost, hlastL, hheadM]
    simp [hlastLne]
  have hlastML : (M ++ L).getLast? = some (L.getLast hL) := by
    rw [List.getLast?_append_of_ne_nil M hL, hlastL]
  have hlastLM : (L ++ M).getLast? = some x := by
    rw [List.getLast?_append_of_ne_nil L hM, hlastM]
  have hj1 : joinCost (M ++ L) S = 0 := by
    rw [joinCost, hlastML, hheadS]
    have : L.getLast hL = S.head hS := htwo _ _ hlastLne hheadSne
    simp [this]
  have hxne : x ≠ S.head hS := fun h => hheadSne h.symm
  have hj2 : joinCost (L ++ M) S = 1 := by
    rw [joinCost, hlastLM, hheadS]
    simp [hxne]
  rw [hML, hLM, hj1, hj2]
  split_ifs <;> omega

/-! ### Chains of a row -/

theorem chainLeft_le (c : Row n) (k : Fin (2 * n)) : c.chainLeft k ≤ k := by
  unfold Row.chainLeft
  exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr le_rfl, by
    intro i hki hik; rw [le_antisymm hki hik]⟩)

theorem chainLeft_prop (c : Row n) (k : Fin (2 * n)) {i : Fin (2 * n)}
    (h1 : c.chainLeft k ≤ i) (h2 : i ≤ k) : c i = c k := by
  have hmem : c.chainLeft k ∈ Finset.filter
      (fun j : Fin (2 * n) => ∀ i : Fin (2 * n), j ≤ i → i ≤ k → c i = c k)
      (Finset.Iic k) := by
    show (Finset.filter (fun j : Fin (2 * n) => ∀ i : Fin (2 * n), j ≤ i → i ≤ k → c i = c k)
      (Finset.Iic k)).min' _ ∈ _
    exact Finset.min'_mem _ _
  exact (Finset.mem_filter.mp hmem).2 i h1 h2

theorem chainLeft_min (c : Row n) (k : Fin (2 * n)) {j : Fin (2 * n)} (hj : j ≤ k)
    (h : ∀ i, j ≤ i → i ≤ k → c i = c k) : c.chainLeft k ≤ j := by
  unfold Row.chainLeft
  exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hj, h⟩)

theorem le_chainRight (c : Row n) (k : Fin (2 * n)) : k ≤ c.chainRight k := by
  unfold Row.chainRight
  exact Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_Ici.mpr le_rfl, by
    intro i hki hik; rw [le_antisymm hik hki]⟩)

theorem chainRight_prop (c : Row n) (k : Fin (2 * n)) {i : Fin (2 * n)}
    (h1 : k ≤ i) (h2 : i ≤ c.chainRight k) : c i = c k := by
  have hmem : c.chainRight k ∈ Finset.filter
      (fun j : Fin (2 * n) => ∀ i : Fin (2 * n), k ≤ i → i ≤ j → c i = c k)
      (Finset.Ici k) := by
    show (Finset.filter (fun j : Fin (2 * n) => ∀ i : Fin (2 * n), k ≤ i → i ≤ j → c i = c k)
      (Finset.Ici k)).max' _ ∈ _
    exact Finset.max'_mem _ _
  exact (Finset.mem_filter.mp hmem).2 i h1 h2

theorem chainRight_max (c : Row n) (k : Fin (2 * n)) {j : Fin (2 * n)} (hj : k ≤ j)
    (h : ∀ i, k ≤ i → i ≤ j → c i = c k) : j ≤ c.chainRight k := by
  unfold Row.chainRight
  exact Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_Ici.mpr hj, h⟩)

theorem ne_of_chainLeft_pos (c : Row n) (k : Fin (2 * n))
    (h : 0 < (c.chainLeft k).val) :
    c ⟨(c.chainLeft k).val - 1, by have := (c.chainLeft k).isLt; omega⟩ ≠ c (c.chainLeft k) := by
  intro heq
  have hca : c (c.chainLeft k) = c k := chainLeft_prop c k le_rfl (chainLeft_le c k)
  have hle : c.chainLeft k ≤ ⟨(c.chainLeft k).val - 1, by
      have := (c.chainLeft k).isLt; omega⟩ := by
    apply chainLeft_min
    · have hk : (c.chainLeft k).val ≤ k.val := chainLeft_le c k
      show (c.chainLeft k).val - 1 ≤ k.val
      omega
    · intro i hi1 hi2
      by_cases hia : i.val = (c.chainLeft k).val - 1
      · have hie : i = ⟨(c.chainLeft k).val - 1, by
            have := (c.chainLeft k).isLt; omega⟩ := Fin.ext hia
        rw [hie]
        exact heq.trans hca
      · have hi1' : (c.chainLeft k).val - 1 ≤ i.val := hi1
        have hge : c.chainLeft k ≤ i := by
          show (c.chainLeft k).val ≤ i.val
          omega
        exact chainLeft_prop c k hge hi2
  have hb : (c.chainLeft k).val ≤ (c.chainLeft k).val - 1 := hle
  omega

theorem ne_of_chainRight_lt (c : Row n) (k : Fin (2 * n))
    (h : (c.chainRight k).val + 1 < 2 * n) :
    c ⟨(c.chainRight k).val + 1, by omega⟩ ≠ c (c.chainRight k) := by
  intro heq
  have hcb : c (c.chainRight k) = c k := chainRight_prop c k (le_chainRight c k) le_rfl
  have hle : ⟨(c.chainRight k).val + 1, by omega⟩ ≤ c.chainRight k := by
    apply chainRight_max
    · have hk : k.val ≤ (c.chainRight k).val := le_chainRight c k
      show k.val ≤ (c.chainRight k).val + 1
      omega
    · intro i hi1 hi2
      by_cases hib : i.val = (c.chainRight k).val + 1
      · have hie : i = ⟨(c.chainRight k).val + 1, by omega⟩ := Fin.ext hib
        rw [hie]
        exact heq.trans hcb
      · have hi2' : i.val ≤ (c.chainRight k).val + 1 := hi2
        have hle' : i ≤ c.chainRight k := by
          show i.val ≤ (c.chainRight k).val
          omega
        exact chainRight_prop c k hi1 hle'
  have hb : (c.chainRight k).val + 1 ≤ (c.chainRight k).val := hle
  omega

theorem leftmostNSame_iff_chainRight_zero (c : Row n) (hn : 0 < n) :
    c.leftmostNSame ↔ n - 1 ≤ (c.chainRight ⟨0, by omega⟩).val := by
  constructor
  · intro h
    have hle : (⟨n - 1, by omega⟩ : Fin (2 * n)) ≤ c.chainRight ⟨0, by omega⟩ := by
      apply chainRight_max
      · rw [Fin.mk_le_mk]
        omega
      · intro i hi1 hi2
        have hi1' : (0:ℕ) ≤ i.val := hi1
        have hi2' : i.val ≤ n - 1 := hi2
        have hi_lt : i.val < n := by omega
        exact (h ⟨0, by omega⟩ i (by change (0:ℕ) < n; omega) hi_lt).symm
    exact hle
  · intro h j₁ j₂ hj₁ hj₂
    have h1 : j₁ ≤ c.chainRight ⟨0, by omega⟩ := by
      show j₁.val ≤ (c.chainRight ⟨0, by omega⟩).val
      omega
    have h2 : j₂ ≤ c.chainRight ⟨0, by omega⟩ := by
      show j₂.val ≤ (c.chainRight ⟨0, by omega⟩).val
      omega
    have e1 : c j₁ = c ⟨0, by omega⟩ :=
      chainRight_prop c ⟨0, by omega⟩ (by show (0:ℕ) ≤ j₁.val; omega) h1
    have e2 : c j₂ = c ⟨0, by omega⟩ :=
      chainRight_prop c ⟨0, by omega⟩ (by show (0:ℕ) ≤ j₂.val; omega) h2
    rw [e1, e2]

theorem chainRight_zero_lt_of_not_leftmostNSame (c : Row n) (hn : 0 < n)
    (h : ¬ c.leftmostNSame) :
    (c.chainRight ⟨0, by omega⟩).val + 1 < n := by
  have := (leftmostNSame_iff_chainRight_zero c hn).not.mp h
  omega

theorem chainLeft_pos_of (c : Row n) (hn : 0 < n) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ 2 * n)
    (hnk : n ≤ k) (h : ¬ c.leftmostNSame) :
    0 < (c.chainLeft ⟨k - 1, by omega⟩).val := by
  have hcr : (c.chainRight ⟨0, by omega⟩).val + 1 < n :=
    chainRight_zero_lt_of_not_leftmostNSame c hn h
  by_contra hpos
  have h0 : (c.chainLeft ⟨k - 1, by omega⟩).val = 0 := by omega
  have hall : ∀ i : Fin (2 * n), (0:ℕ) ≤ i.val → i.val ≤ k - 1 →
      c i = c ⟨0, by omega⟩ := by
    intro i hi1 hi2
    have hle : c.chainLeft ⟨k - 1, by omega⟩ ≤ i := by
      show (c.chainLeft ⟨k - 1, by omega⟩).val ≤ i.val
      omega
    have hip : i ≤ ⟨k - 1, by omega⟩ := by
      show i.val ≤ (k - 1)
      exact hi2
    have e1 : c i = c ⟨k - 1, by omega⟩ := chainLeft_prop c ⟨k - 1, by omega⟩ hle hip
    have e0 : c ⟨0, by omega⟩ = c ⟨k - 1, by omega⟩ := by
      apply chainLeft_prop c ⟨k - 1, by omega⟩
      · show (c.chainLeft ⟨k - 1, by omega⟩).val ≤ 0
        omega
      · show (0:ℕ) ≤ k - 1
        omega
    rw [e1, ← e0]
  have hge : (⟨k - 1, by omega⟩ : Fin (2 * n)) ≤ c.chainRight ⟨0, by omega⟩ := by
    apply chainRight_max
    · rw [Fin.mk_le_mk]
      omega
    · intro i hi1 hi2
      exact hall i hi1 hi2
  have hge' : k - 1 ≤ (c.chainRight ⟨0, by omega⟩).val := hge
  omega

end Submission.Obl.eventually_last_chain

namespace Submission.Obl.eventually_last_chain

open Imo2022P1

variable {n : ℕ}

/-! ### Moving a chain to the front -/

theorem ofFn_move (c : Row n) (a b : Fin (2 * n)) :
    List.ofFn (c.move a b) =
      (((List.ofFn c).take (b.val + 1)).rotate a.val) ++ (List.ofFn c).drop (b.val + 1) := by
  apply List.ext_getElem?
  intro i
  have hb1 : b.val + 1 ≤ 2 * n := by have := b.isLt; omega
  have hlen_take : ((List.ofFn c).take (b.val + 1)).length = b.val + 1 := by
    simp only [List.length_take, List.length_ofFn]
    omega
  have hlen_rot : (((List.ofFn c).take (b.val + 1)).rotate a.val).length = b.val + 1 := by
    rw [List.length_rotate, hlen_take]
  rw [List.getElem?_append, hlen_rot]
  by_cases hib : i < b.val + 1
  · rw [if_pos hib]
    rw [List.getElem?_rotate (hml := by rw [hlen_take]; exact hib)]
    rw [hlen_take]
    have hmod : (i + a.val) % (b.val + 1) < b.val + 1 := Nat.mod_lt _ (by omega)
    rw [List.getElem?_take, if_pos hmod]
    rw [List.getElem?_ofFn, List.getElem?_ofFn]
    rw [dif_pos (by omega : i < 2 * n),
      dif_pos (by omega : (i + a.val) % (b.val + 1) < 2 * n)]
    congr 1
    rw [Row.move]
    have hnot : ¬ b.val < i := by omega
    simp only [Fin.lt_def]
    rw [if_neg hnot]
  · rw [if_neg hib]
    rw [List.getElem?_drop]
    have hidx : b.val + 1 + (i - (b.val + 1)) = i := by omega
    rw [hidx]
    by_cases hi2n : i < 2 * n
    · rw [List.getElem?_ofFn, dif_pos hi2n]
      rw [List.getElem?_ofFn, dif_pos hi2n]
      congr 1
      rw [Row.move]
      have hlt : b.val < i := by omega
      simp only [Fin.lt_def]
      rw [if_pos hlt]
    · rw [List.getElem?_ofFn, dif_neg hi2n]
      rw [List.getElem?_ofFn, dif_neg hi2n]

theorem operation_numRuns_le (c : Row n) (hn : 0 < n) (k : Fin (2 * n))
    (hpos : 0 < (c.chainLeft k).val) :
    numRuns (List.ofFn (c.operation k)) ≤ numRuns (List.ofFn c) := by
  set a := c.chainLeft k with ha
  set b := c.chainRight k with hb
  have hab : a ≤ b := le_trans (chainLeft_le c k) (le_chainRight c k)
  have habv : a.val ≤ b.val := hab
  set l := List.ofFn c with hl
  set L := l.take a.val with hL
  set M := (l.drop a.val).take (b.val + 1 - a.val) with hM
  set S := l.drop (b.val + 1) with hS
  have hl_len : l.length = 2 * n := List.length_ofFn
  have hMlen : M.length = b.val + 1 - a.val := by
    rw [hM]
    simp only [List.length_take, List.length_drop, hl_len]
    omega
  have hLlen : L.length = a.val := by
    rw [hL]
    simp only [List.length_take, hl_len]
    omega
  have hdd : (l.drop a.val).drop (b.val + 1 - a.val) = l.drop (b.val + 1) := by
    rw [List.drop_drop]
    congr 1
    omega
  have hMS : M ++ S = l.drop a.val := by
    rw [hM, hS, ← hdd]
    exact List.take_append_drop (b.val + 1 - a.val) (l.drop a.val)
  have hdec : l = L ++ M ++ S := by
    rw [hL, List.append_assoc, hMS]
    exact (List.take_append_drop a.val l).symm
  have hmove : List.ofFn (c.operation k) = M ++ L ++ S := by
    have hc : c.operation k = c.move a b := rfl
    rw [hc, ofFn_move]
    have hrot : ((l.take (b.val + 1)).rotate a.val) = M ++ L := by
      rw [hM, hL, List.rotate_eq_drop_append_take (by
        simp only [List.length_take, hl_len]
        omega)]
      rw [List.drop_take, List.take_take]
      have hmin : min a.val (b.val + 1) = a.val := by omega
      rw [hmin]
    rw [hrot, hS]
  have hMne : M ≠ [] := by
    intro h
    rw [h] at hMlen
    simp at hMlen
    omega
  have hMx : ∀ y ∈ M, y = c a := by
    intro y hy
    obtain ⟨i, hi, hiy⟩ := List.mem_iff_getElem.mp hy
    have hi' : i < b.val + 1 - a.val := by rw [← hMlen]; exact hi
    have hb1 : b.val + 1 ≤ 2 * n := by have := b.isLt; omega
    have hidx : a.val + i < 2 * n := by omega
    have hdrop : i < (l.drop a.val).length := by
      rw [List.length_drop, hl_len]; omega
    have e1 : M[i] = (l.drop a.val)[i] := (List.getElem_take' hdrop hi').symm
    have e2 : (l.drop a.val)[i] = l[a.val + i] := List.getElem_drop
    have e3 : l[a.val + i] = c ⟨a.val + i, hidx⟩ :=
      List.getElem_ofFn (by rw [List.length_ofFn]; exact hidx)
    rw [← hiy, e1, e2]
    have hck : c a = c k := by rw [ha]; exact chainLeft_prop c k le_rfl (chainLeft_le c k)
    have hmain : c ⟨a.val + i, hidx⟩ = c a := by
      have hle_ai : a ≤ (⟨a.val + i, hidx⟩ : Fin (2 * n)) := by
        show a.val ≤ a.val + i
        omega
      by_cases hik : (⟨a.val + i, hidx⟩ : Fin (2 * n)) ≤ k
      · exact (chainLeft_prop c k hle_ai hik).trans hck.symm
      · have hki : k ≤ (⟨a.val + i, hidx⟩ : Fin (2 * n)) := le_of_lt (not_le.mp hik)
        have hle_b : (⟨a.val + i, hidx⟩ : Fin (2 * n)) ≤ b := by
          show a.val + i ≤ b.val
          omega
        exact (chainRight_prop c k hki hle_b).trans hck.symm
    exact e3.trans hmain
  have hLx : ∀ y, L.getLast? = some y → y ≠ c a := by
    intro y hy
    rw [hL] at hy
    rw [List.getLast?_take] at hy
    have ha0 : a.val ≠ 0 := by omega
    rw [if_neg ha0] at hy
    have hidx : a.val - 1 < 2 * n := by
      have := a.isLt; omega
    have hlget : l[a.val - 1]? = some (c ⟨a.val - 1, hidx⟩) := by
      rw [hl]
      rw [List.getElem?_ofFn, dif_pos hidx]
    rw [hlget] at hy
    simp only [Option.or] at hy
    have hyy : y = c ⟨a.val - 1, hidx⟩ := (Option.some.inj hy).symm
    rw [hyy]
    exact ne_of_chainLeft_pos c k hpos
  have hSx : ∀ z, S.head? = some z → z ≠ c a := by
    intro z hz
    rw [hS] at hz
    rw [List.head?_drop] at hz
    have hca : c a = c k := by rw [ha]; exact chainLeft_prop c k le_rfl (chainLeft_le c k)
    have hcb : c b = c k := by rw [hb]; exact chainRight_prop c k (le_chainRight c k) le_rfl
    by_cases hb2 : b.val + 1 < 2 * n
    · have hlget : l[b.val + 1]? = some (c ⟨b.val + 1, hb2⟩) := by
        rw [hl]
        rw [List.getElem?_ofFn, dif_pos hb2]
      rw [hlget] at hz
      have hzz : z = c ⟨b.val + 1, hb2⟩ := (Option.some.inj hz).symm
      rw [hzz]
      have hne := ne_of_chainRight_lt c k hb2
      intro hcon
      apply hne
      rw [hcon, hca, hcb]
    · have hnone : l[b.val + 1]? = none := by
        rw [hl]
        rw [List.getElem?_ofFn, dif_neg (by omega : ¬ b.val + 1 < 2 * n)]
      rw [hnone] at hz
      simp at hz
  have htwo : ∀ y z : Coin, y ≠ c a → z ≠ c a → y = z :=
    fun y z hy hz => coin_eq_of_ne_of_ne (c a) y z hy hz
  have hmeq : descCount (M ++ L ++ S) ≤ descCount (L ++ M ++ S) :=
    descCount_rotate_le hMne hMx hLx hSx htwo
  rw [← hmove, ← hdec, hl] at hmeq
  have hne1 : List.ofFn (c.operation k) ≠ [] :=
    List.ne_nil_of_length_pos (by rw [List.length_ofFn]; omega)
  have hne2 : List.ofFn c ≠ [] :=
    List.ne_nil_of_length_pos (by rw [List.length_ofFn]; omega)
  rw [numRuns_eq_descCount_add_one _ hne1, numRuns_eq_descCount_add_one _ hne2]
  exact Nat.add_le_add_right hmeq 1

theorem operation_numRuns_lt (c : Row n) (hn : 0 < n) (k : Fin (2 * n))
    (hpos : 0 < (c.chainLeft k).val)
    (hlast : (c.chainRight k).val + 1 < 2 * n) :
    numRuns (List.ofFn (c.operation k)) < numRuns (List.ofFn c) := by
  set a := c.chainLeft k with ha
  set b := c.chainRight k with hb
  have hab : a ≤ b := le_trans (chainLeft_le c k) (le_chainRight c k)
  have habv : a.val ≤ b.val := hab
  set l := List.ofFn c with hl
  set L := l.take a.val with hL
  set M := (l.drop a.val).take (b.val + 1 - a.val) with hM
  set S := l.drop (b.val + 1) with hS
  have hl_len : l.length = 2 * n := List.length_ofFn
  have hMlen : M.length = b.val + 1 - a.val := by
    rw [hM]
    simp only [List.length_take, List.length_drop, hl_len]
    omega
  have hLlen : L.length = a.val := by
    rw [hL]
    simp only [List.length_take, hl_len]
    omega
  have hdd : (l.drop a.val).drop (b.val + 1 - a.val) = l.drop (b.val + 1) := by
    rw [List.drop_drop]
    congr 1
    omega
  have hMS : M ++ S = l.drop a.val := by
    rw [hM, hS, ← hdd]
    exact List.take_append_drop (b.val + 1 - a.val) (l.drop a.val)
  have hdec : l = L ++ M ++ S := by
    rw [hL, List.append_assoc, hMS]
    exact (List.take_append_drop a.val l).symm
  have hmove : List.ofFn (c.operation k) = M ++ L ++ S := by
    have hc : c.operation k = c.move a b := rfl
    rw [hc, ofFn_move]
    have hrot : ((l.take (b.val + 1)).rotate a.val) = M ++ L := by
      rw [hM, hL, List.rotate_eq_drop_append_take (by
        simp only [List.length_take, hl_len]
        omega)]
      rw [List.drop_take, List.take_take]
      have hmin : min a.val (b.val + 1) = a.val := by omega
      rw [hmin]
    rw [hrot, hS]
  have hMne : M ≠ [] := by
    intro h
    rw [h] at hMlen
    simp at hMlen
    omega
  have hMx : ∀ y ∈ M, y = c a := by
    intro y hy
    obtain ⟨i, hi, hiy⟩ := List.mem_iff_getElem.mp hy
    have hi' : i < b.val + 1 - a.val := by rw [← hMlen]; exact hi
    have hb1 : b.val + 1 ≤ 2 * n := by have := b.isLt; omega
    have hidx : a.val + i < 2 * n := by omega
    have hdrop : i < (l.drop a.val).length := by
      rw [List.length_drop, hl_len]; omega
    have e1 : M[i] = (l.drop a.val)[i] := (List.getElem_take' hdrop hi').symm
    have e2 : (l.drop a.val)[i] = l[a.val + i] := List.getElem_drop
    have e3 : l[a.val + i] = c ⟨a.val + i, hidx⟩ :=
      List.getElem_ofFn (by rw [List.length_ofFn]; exact hidx)
    rw [← hiy, e1, e2]
    have hck : c a = c k := by rw [ha]; exact chainLeft_prop c k le_rfl (chainLeft_le c k)
    have hmain : c ⟨a.val + i, hidx⟩ = c a := by
      have hle_ai : a ≤ (⟨a.val + i, hidx⟩ : Fin (2 * n)) := by
        show a.val ≤ a.val + i
        omega
      by_cases hik : (⟨a.val + i, hidx⟩ : Fin (2 * n)) ≤ k
      · exact (chainLeft_prop c k hle_ai hik).trans hck.symm
      · have hki : k ≤ (⟨a.val + i, hidx⟩ : Fin (2 * n)) := le_of_lt (not_le.mp hik)
        have hle_b : (⟨a.val + i, hidx⟩ : Fin (2 * n)) ≤ b := by
          show a.val + i ≤ b.val
          omega
        exact (chainRight_prop c k hki hle_b).trans hck.symm
    exact e3.trans hmain
  have hLx : ∀ y, L.getLast? = some y → y ≠ c a := by
    intro y hy
    rw [hL] at hy
    rw [List.getLast?_take] at hy
    have ha0 : a.val ≠ 0 := by omega
    rw [if_neg ha0] at hy
    have hidx : a.val - 1 < 2 * n := by
      have := a.isLt; omega
    have hlget : l[a.val - 1]? = some (c ⟨a.val - 1, hidx⟩) := by
      rw [hl]
      rw [List.getElem?_ofFn, dif_pos hidx]
    rw [hlget] at hy
    simp only [Option.or] at hy
    have hyy : y = c ⟨a.val - 1, hidx⟩ := (Option.some.inj hy).symm
    rw [hyy]
    exact ne_of_chainLeft_pos c k hpos
  have hSx : ∀ z, S.head? = some z → z ≠ c a := by
    intro z hz
    rw [hS] at hz
    rw [List.head?_drop] at hz
    have hca : c a = c k := by rw [ha]; exact chainLeft_prop c k le_rfl (chainLeft_le c k)
    have hcb : c b = c k := by rw [hb]; exact chainRight_prop c k (le_chainRight c k) le_rfl
    have hlget : l[b.val + 1]? = some (c ⟨b.val + 1, hlast⟩) := by
      rw [hl]
      rw [List.getElem?_ofFn, dif_pos hlast]
    rw [hlget] at hz
    have hzz : z = c ⟨b.val + 1, hlast⟩ := (Option.some.inj hz).symm
    rw [hzz]
    have hne := ne_of_chainRight_lt c k hlast
    intro hcon
    apply hne
    rw [hcon, hca, hcb]
  have htwo : ∀ y z : Coin, y ≠ c a → z ≠ c a → y = z :=
    fun y z hy hz => coin_eq_of_ne_of_ne (c a) y z hy hz
  have hLne : L ≠ [] := by
    intro h
    rw [h] at hLlen
    simp at hLlen
    omega
  have hSne : S ≠ [] := by
    intro h
    have hlen : S.length = 0 := by simp [h]
    rw [hS] at hlen
    rw [List.length_drop, hl_len] at hlen
    omega
  have hmeq : descCount (M ++ L ++ S) < descCount (L ++ M ++ S) :=
    descCount_rotate_lt hMne hMx hLx hSx htwo hLne hSne
  rw [← hmove, ← hdec, hl] at hmeq
  have hne1 : List.ofFn (c.operation k) ≠ [] :=
    List.ne_nil_of_length_pos (by rw [List.length_ofFn]; omega)
  have hne2 : List.ofFn c ≠ [] :=
    List.ne_nil_of_length_pos (by rw [List.length_ofFn]; omega)
  rw [numRuns_eq_descCount_add_one _ hne1, numRuns_eq_descCount_add_one _ hne2]
  exact Nat.add_lt_add_right hmeq 1


end Submission.Obl.eventually_last_chain
