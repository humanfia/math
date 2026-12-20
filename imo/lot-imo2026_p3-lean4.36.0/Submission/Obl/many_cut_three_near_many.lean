import Mathlib
import ChallengeDeps
import Submission.Obl.push_step_two
import Submission.Obl.geom_core_top
import Submission.Obl.toponly_all_ge
set_option linter.unusedVariables false

/-!
# `Submission.many_cut_three_near_many`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.many_cut_three_near_many`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/many_cut_three_near_many/`
belong to this obligation.

The theorem is proved from a stronger, self-contained statement (the "core
lemma"): for `c > 0`, bins `G j` of positive pieces with `(G j).sum ≤ 2^j c`,
`N = |flatten G| ≤ 2m` and `δ = (2^m - 1)c - (flatten G).sum`, one has
`alt (flatten G) ≥ F(2m - N) c - δ` where `F 0 = 0`, `F (n+1) = (2^(n+1) + (-1)^n)/3`.
It is proved by strong induction on `m` and an inner strong induction on `N`
(peeling the zeroth bin, halving the rest).
-/

namespace Submission.Obl.many_cut_three_near_many

open LiuBangXiangYu
open Submission.Obl.push_step_two

noncomputable section

/-! ## The extremal value `F` -/

/-- `F 0 = 0` and `F (n+1) = (2^(n+1) + (-1)^n)/3`; for `n ≥ 1` this is
`(2^n + (-1)^(n-1))/3`. -/
def F : ℕ → ℝ
  | 0 => 0
  | n + 1 => ((2 : ℝ) ^ (n + 1) + (-1 : ℝ) ^ n) / 3

@[simp] lemma F_zero : F 0 = 0 := rfl

lemma F_succ (n : ℕ) : F (n + 1) = ((2 : ℝ) ^ (n + 1) + (-1 : ℝ) ^ n) / 3 := rfl

lemma F_one : F 1 = 1 := by norm_num [F]

lemma F_two : F 2 = 1 := by norm_num [F]

lemma F_succ_sub (n : ℕ) (hn : 1 ≤ n) :
    F (n + 1) - F n = ((2 : ℝ) ^ n + 2 * (-1 : ℝ) ^ n) / 3 := by
  rcases n with _ | k
  · omega
  · rw [F_succ, F_succ]
    have h1 : ((-1 : ℝ) ^ (k + 1)) = -((-1 : ℝ) ^ k) := by rw [pow_succ]; ring
    rw [show k + 1 + 1 = (k + 1) + 1 from rfl, pow_succ, h1]
    ring

lemma F_rec (n : ℕ) (hn : 1 ≤ n) : F (n + 1) = 2 * F n + (-1 : ℝ) ^ n := by
  have h := F_succ_sub n hn
  have h2 : F n = ((2 : ℝ) ^ n - (-1 : ℝ) ^ n) / 3 := by
    rcases n with _ | k
    · omega
    · rw [F_succ]
      have h1 : ((-1 : ℝ) ^ (k + 1)) = -((-1 : ℝ) ^ k) := by rw [pow_succ]; ring
      rw [h1]; ring
  rw [h2]; linarith

lemma F_rec' (n : ℕ) : F (n + 1) = 2 * F n + (-1 : ℝ) ^ n := by
  rcases n with _ | k
  · norm_num [F]
  · exact F_rec (k + 1) (by omega)

lemma F_le_succ (n : ℕ) (hn : 1 ≤ n) : F n ≤ F (n + 1) := by
  have h := F_succ_sub n hn
  have h2 : 0 ≤ (2 : ℝ) ^ n + 2 * (-1 : ℝ) ^ n := by
    rcases n with _ | _ | k
    · omega
    · norm_num
    · have hp : (4 : ℝ) ≤ (2 : ℝ) ^ (k + 2) := by
        have h4 : (2 : ℝ) ^ (k + 2) = 4 * (2 : ℝ) ^ k := by ring
        rw [h4]
        have hk : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        nlinarith
      have hs : (-1 : ℝ) ^ (k + 2) = (-1 : ℝ) ^ k := by
        have : (-1 : ℝ) ^ (k + 2) = (-1 : ℝ) ^ k * ((-1 : ℝ) ^ 2) := by rw [← pow_add]
        rw [this]; norm_num
      rw [hs]
      have hb : (-1 : ℝ) ^ k = 1 ∨ (-1 : ℝ) ^ k = -1 := by
        rcases Nat.even_or_odd k with he | ho
        · exact Or.inl (he.neg_one_pow)
        · exact Or.inr (ho.neg_one_pow)
      rcases hb with hb | hb <;> rw [hb] <;> linarith
  linarith

lemma F_mono {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : F a ≤ F b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hb ih => exact le_trans ih (F_le_succ b (le_trans ha hb))

lemma F_ge_one (n : ℕ) (hn : 1 ≤ n) : 1 ≤ F n := by
  rcases n with _ | _ | k
  · omega
  · simpa using le_of_eq F_one.symm
  · have h := F_mono (a := 2) (b := k + 2) (by norm_num) (by omega)
    rw [F_two] at h
    exact h

/-! ## The alternating sum toolkit -/

lemma altSum_eq_altAux : ∀ l : List ℝ, altSum l = Submission.Obl.geom_core_top.altAux l
  | [] => rfl
  | a :: t => by
      rw [altSum_cons, Submission.Obl.geom_core_top.altAux_cons, altSum_eq_altAux t]

lemma alt_eq_altSort (L : List ℝ) : alt L = Submission.Obl.geom_core_top.altSort L := by
  unfold alt Submission.Obl.geom_core_top.altSort sortD
  exact altSum_eq_altAux _

lemma alt_nonneg {L : List ℝ} (h : ∀ x ∈ L, 0 ≤ x) : 0 ≤ alt L := by
  rw [alt_eq_altSort]
  exact Submission.Obl.geom_core_top.altSort_nonneg L h

lemma alt_append_zero (L : List ℝ) (hL : ∀ x ∈ L, 0 ≤ x) : alt (L ++ [0]) = alt L := by
  rw [Submission.Obl.toponly_all_ge.alt_append_singleton_of_forall_ge (h := fun x hx => hL x hx)]
  ring

lemma abs_alt_append_singleton_sub_le {L : List ℝ} (hL : ∀ x ∈ L, 0 ≤ x) {y : ℝ} (hy : 0 ≤ y) :
    |alt (L ++ [y]) - alt L| ≤ y := by
  have h := Submission.Obl.geom_core_top.altSort_append_lipschitz L hL 0 y le_rfl hy
  rw [sub_zero] at h
  have hz : Submission.Obl.geom_core_top.altSort (L ++ [0]) = Submission.Obl.geom_core_top.altSort L := by
    rw [← alt_eq_altSort, ← alt_eq_altSort, alt_append_zero L hL]
  rw [hz, ← alt_eq_altSort, ← alt_eq_altSort] at h
  rwa [abs_sub_comm]

/-- Appending a list of nonnegative entries lowers the alternating sum by at
most the sum of those entries. -/
lemma alt_append_sub_le {X : List ℝ} (hX : ∀ x ∈ X, 0 ≤ x) :
    ∀ (Y : List ℝ), (∀ y ∈ Y, 0 ≤ y) → alt X - Y.sum ≤ alt (X ++ Y)
  | [], _ => by simp
  | y :: t, hY => by
      have hy : 0 ≤ y := hY y (by simp)
      have ht : ∀ z ∈ t, 0 ≤ z := fun z hz => hY z (by simp [hz])
      have hX' : ∀ z ∈ X ++ [y], 0 ≤ z := by
        intro z hz
        rcases List.mem_append.mp hz with hz | hz
        · exact hX z hz
        · rw [List.mem_singleton] at hz; subst hz; exact hy
      have h1 : alt X - y ≤ alt (X ++ [y]) := by
        have h := abs_alt_append_singleton_sub_le hX hy
        rw [abs_le] at h
        linarith [h.1]
      have h2 : alt (X ++ [y]) - t.sum ≤ alt ((X ++ [y]) ++ t) := alt_append_sub_le hX' t ht
      rw [List.append_assoc] at h2
      simp only [List.singleton_append] at h2
      rw [List.sum_cons]
      linarith

lemma altSum_map_mul : ∀ (l : List ℝ) (k : ℝ), altSum (l.map (fun x => x * k)) = altSum l * k
  | [], k => by simp
  | a :: t, k => by
      rw [List.map_cons, altSum_cons, altSum_cons, altSum_map_mul t k]
      ring

lemma alt_map_mul {k : ℝ} (hk : 0 ≤ k) (L : List ℝ) :
    alt (L.map (fun x => x * k)) = alt L * k := by
  unfold alt
  have hsorted : ((sortD L).map (fun x => x * k)).SortedGE := by
    rw [List.sortedGE_iff_pairwise]
    exact List.Pairwise.map (fun x => x * k) (fun a b hab => by nlinarith)
      (List.sortedGE_iff_pairwise.mp (sortD_sorted L))
  have hperm1 : List.Perm (sortD (L.map (fun x => x * k))) ((sortD L).map (fun x => x * k)) := by
    have hp : List.Perm (sortD (L.map (fun x => x * k))) (L.map (fun x => x * k)) := sortD_perm _
    have hm : List.Perm ((sortD L).map (fun x => x * k)) (L.map (fun x => x * k)) :=
      List.Perm.map (fun x => x * k) (sortD_perm L)
    exact hp.trans hm.symm
  have heq : sortD (L.map (fun x => x * k)) = (sortD L).map (fun x => x * k) :=
    List.Perm.eq_of_sortedGE (sortD_sorted _) hsorted hperm1
  rw [heq, altSum_map_mul]

/-- `(-1)^a = (-1)^b` when `a + b` is even. -/
lemma neg_one_pow_eq_of_add_eq_two_mul {a b n : ℕ} (h : a + b = 2 * n) :
    (-1 : ℝ) ^ a = (-1 : ℝ) ^ b := by
  have h1 : (-1 : ℝ) ^ a * (-1 : ℝ) ^ b = 1 := by
    rw [← pow_add, h]
    exact Even.neg_one_pow ⟨n, by ring⟩
  have h2 : ((-1 : ℝ) ^ a) * ((-1 : ℝ) ^ a) = 1 := by
    rw [← pow_add, show a + a = 2 * a from by ring]
    exact Even.neg_one_pow ⟨a, by ring⟩
  calc (-1 : ℝ) ^ a = (-1 : ℝ) ^ a * 1 := by ring
    _ = (-1 : ℝ) ^ a * ((-1 : ℝ) ^ a * (-1 : ℝ) ^ b) := by rw [h1]
    _ = ((-1 : ℝ) ^ a * (-1 : ℝ) ^ a) * (-1 : ℝ) ^ b := by ring
    _ = (-1 : ℝ) ^ b := by rw [h2, one_mul]

/-! ## Erasing one occurrence, and rewriting one bin -/

/-- Removing one occurrence of `q` and putting `q` back in front is a
permutation. -/
lemma perm_erase_cons {q : ℝ} {l : List ℝ} (hq : q ∈ l) :
    List.Perm (q :: l.erase q) l := by
  induction l with
  | nil => simp at hq
  | cons a t ih =>
      by_cases h : (a == q) = true
      · have haq : a = q := LawfulBEq.eq_of_beq h
        subst haq
        simp
      · have hne : a ≠ q := fun h' => h (by rw [h']; simp)
        rw [List.erase_cons_tail (by simpa using h)]
        have hq' : q ∈ t := by
          rcases List.mem_cons.mp hq with h' | h'
          · exact absurd h'.symm hne
          · exact h'
        exact (List.Perm.swap a q (t.erase q)).trans (List.Perm.cons a (ih hq'))

lemma ofFn_update_eq_set {m : ℕ} (f : Fin m → List ℝ) (i : Fin m) (v : List ℝ) :
    List.ofFn (Function.update f i v) = (List.ofFn f).set i.val v := by
  apply List.ext_getElem
  · rw [List.length_ofFn, List.length_set, List.length_ofFn]
  · intro j hj1 hj2
    have hj : j < m := by rw [List.length_ofFn] at hj1; exact hj1
    rw [List.getElem_ofFn, List.getElem_set]
    by_cases h : i.val = j
    · have hfin : (⟨j, hj⟩ : Fin m) = i := Fin.ext h.symm
      subst hfin
      rw [if_pos h.symm, Function.update_self]
    · rw [if_neg h, Function.update_of_ne (a := (⟨j, hj⟩ : Fin m)) (a' := i) (by
        intro h'
        exact h (congrArg Fin.val h').symm)]
      rw [List.getElem_ofFn]

lemma flatten_set_eq {l : List (List ℝ)} (i : ℕ) (hi : i < l.length) (v : List ℝ) :
    (l.set i v).flatten = (l.take i).flatten ++ v ++ (l.drop (i + 1)).flatten := by
  rw [List.set_eq_take_cons_drop v hi, List.flatten_append, List.flatten_cons,
    List.append_assoc]

/-- Replacing the `i`-th bin by the same bin with one occurrence of `q` erased,
and pulling `q` out in front. -/
lemma perm_flatten_update_erase {m : ℕ} (f : Fin m → List ℝ) (i : Fin m) {q : ℝ}
    (hq : q ∈ f i) :
    List.Perm ((List.ofFn f).flatten)
      (q :: (List.ofFn (Function.update f i ((f i).erase q))).flatten) := by
  have hi : i.val < (List.ofFn f).length := by rw [List.length_ofFn]; exact i.isLt
  have hfi : (List.ofFn f)[i.val] = f i := List.getElem_ofFn hi
  have hset : (List.ofFn f).set i.val (f i) = List.ofFn f := by
    rw [← hfi]
    exact List.set_getElem_self hi
  have hL : (List.ofFn f).flatten
      = (List.take i.val (List.ofFn f)).flatten ++ f i ++
        (List.drop (i.val + 1) (List.ofFn f)).flatten := by
    conv_lhs => rw [← hset]
    rw [flatten_set_eq (l := List.ofFn f) i.val hi (f i)]
  have hR : (List.ofFn (Function.update f i ((f i).erase q))).flatten
      = (List.take i.val (List.ofFn f)).flatten ++ (f i).erase q ++
        (List.drop (i.val + 1) (List.ofFn f)).flatten := by
    rw [ofFn_update_eq_set]
    rw [flatten_set_eq (l := List.ofFn f) i.val hi ((f i).erase q)]
  rw [hL, hR]
  have hp : List.Perm (q :: (f i).erase q) (f i) := perm_erase_cons hq
  have h1 : List.Perm ((List.take i.val (List.ofFn f)).flatten ++ f i ++
      (List.drop (i.val + 1) (List.ofFn f)).flatten)
      ((List.take i.val (List.ofFn f)).flatten ++ (q :: (f i).erase q) ++
        (List.drop (i.val + 1) (List.ofFn f)).flatten) :=
    List.Perm.append (List.Perm.append (List.Perm.refl _) hp.symm) (List.Perm.refl _)
  have h2 : List.Perm ((List.take i.val (List.ofFn f)).flatten ++ (q :: (f i).erase q) ++
      (List.drop (i.val + 1) (List.ofFn f)).flatten)
      (q :: ((List.take i.val (List.ofFn f)).flatten ++ (f i).erase q ++
        (List.drop (i.val + 1) (List.ofFn f)).flatten)) := by
    have := List.perm_middle (a := q) (l₁ := (List.take i.val (List.ofFn f)).flatten)
      (l₂ := (f i).erase q ++ (List.drop (i.val + 1) (List.ofFn f)).flatten)
    simpa [List.append_assoc] using this
  exact h1.trans h2

/-! ## The core statement -/

/-- The bound claimed for a configuration on `m` bins at scale `c`. -/
def Good (m : ℕ) (c : ℝ) (G : Fin m → List ℝ) : Prop :=
  F (2 * m - (List.ofFn G).flatten.length) * c
    - (((2 : ℝ) ^ m - 1) * c - (List.ofFn G).flatten.sum)
    ≤ alt (List.ofFn G).flatten

/-- `GoodN m c N` is the core statement for configurations with exactly `N`
pieces. -/
def GoodN (m : ℕ) (c : ℝ) (N : ℕ) : Prop :=
  ∀ (G : Fin m → List ℝ), (∀ j, G j ≠ []) →
    (∀ j, (G j).sum ≤ (2 : ℝ) ^ (j : ℕ) * c) →
    (∀ j (x : ℝ), x ∈ G j → 0 < x) →
    (List.ofFn G).flatten.length = N → Good m c G

/-! ## The rest configuration and its halving -/

/-- The block list of bins `1, …, m-1`. -/
def restF {n : ℕ} (G : Fin (n + 1) → List ℝ) : List (List ℝ) :=
  List.ofFn (fun i : Fin n => G i.succ)

/-- The flattened pieces of bins `1, …, m-1`. -/
def rest {n : ℕ} (G : Fin (n + 1) → List ℝ) : List ℝ := (restF G).flatten

/-- The configuration on `n` bins obtained by halving every bin of the rest. -/
def halveG {n : ℕ} (G : Fin (n + 1) → List ℝ) : Fin n → List ℝ :=
  fun i => (G i.succ).map (fun x => x * (1 / 2))

lemma ofFn_eq_cons {n : ℕ} (G : Fin (n + 1) → List ℝ) :
    List.ofFn G = G 0 :: restF G := by
  rw [restF]
  exact List.ofFn_succ

lemma flatten_eq_append {n : ℕ} (G : Fin (n + 1) → List ℝ) :
    (List.ofFn G).flatten = G 0 ++ rest G := by
  rw [ofFn_eq_cons, rest, List.flatten_cons]

lemma halveG_ne {n : ℕ} (G : Fin (n + 1) → List ℝ) (hne : ∀ j, G j ≠ []) :
    ∀ i, halveG G i ≠ [] := by
  intro i h
  apply hne i.succ
  have hlen : (G i.succ).length = 0 := by
    have := congrArg List.length h
    simpa [halveG, List.length_map] using this
  exact List.length_eq_zero_iff.mp hlen

lemma halveG_sum_le {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (G : Fin (n + 1) → List ℝ)
    (hcap : ∀ j, (G j).sum ≤ (2 : ℝ) ^ (j : ℕ) * c) :
    ∀ i, (halveG G i).sum ≤ (2 : ℝ) ^ (i : ℕ) * c := by
  intro i
  have h : (G i.succ).sum ≤ (2 : ℝ) ^ (i : ℕ) * 2 * c := by
    have hh := hcap i.succ
    have hv : ((i.succ : Fin (n + 1)) : ℕ) = (i : ℕ) + 1 := Fin.val_succ i
    rw [hv, pow_succ] at hh
    linarith
  calc (halveG G i).sum = (G i.succ).sum * (1 / 2) := by
        rw [halveG, sum_map_mul]
    _ ≤ ((2 : ℝ) ^ (i : ℕ) * 2 * c) * (1 / 2) := by
        apply mul_le_mul_of_nonneg_right h (by norm_num)
    _ = (2 : ℝ) ^ (i : ℕ) * c := by ring

lemma halveG_pos {n : ℕ} (G : Fin (n + 1) → List ℝ)
    (hpos : ∀ j (x : ℝ), x ∈ G j → 0 < x) :
    ∀ i (x : ℝ), x ∈ halveG G i → 0 < x := by
  intro i x hx
  have hx' : x ∈ (G i.succ).map (fun x => x * (1 / 2)) := hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx'
  exact mul_pos (hpos i.succ y hy) (by norm_num)

lemma halveG_flat {n : ℕ} (G : Fin (n + 1) → List ℝ) :
    (List.ofFn (halveG G)).flatten = (rest G).map (fun x => x * (1 / 2)) := by
  change (List.ofFn (fun i : Fin n => (G i.succ).map (fun x => x * (1 / 2)))).flatten
    = (rest G).map (fun x => x * (1 / 2))
  rw [rest, restF]
  exact Submission.Obl.push_step_two.flatten_ofFn_map (fun i : Fin n => G i.succ) (fun x => x * (1/2))

lemma alt_rest {n : ℕ} (G : Fin (n + 1) → List ℝ) :
    alt (rest G) = 2 * alt (List.ofFn (halveG G)).flatten := by
  rw [halveG_flat, alt_map_mul (by norm_num : (0:ℝ) ≤ 1/2)]
  ring

/-! ## Arithmetic of `F` -/

/-- The arithmetic of the singleton-minimum case. -/
lemma arith_min {t : ℕ} {c s : ℝ} (ht : 1 ≤ t) (hsc : s ≤ c) :
    F t * c ≤ 2 * F (t - 1) * c + c - s + (-1 : ℝ) ^ (t - 1) * s := by
  have hrec := F_rec' (t - 1)
  rw [show t - 1 + 1 = t from by omega] at hrec
  rw [hrec]
  rcases Nat.even_or_odd (t - 1) with he | ho
  · rw [he.neg_one_pow]
    nlinarith
  · rw [ho.neg_one_pow]
    nlinarith

/-- The arithmetic of the `k ≥ 2` case. -/
lemma arith_k2 {t k : ℕ} {c s : ℝ} (hc : 0 < c) (hk : 2 ≤ k) (ht : 1 ≤ t)
    (hsc : s ≤ c) :
    F t * c ≤ 2 * F (t + k - 2) * c + c - 2 * s := by
  have hmono : F t ≤ F (t + k - 2) := F_mono ht (by omega)
  have hge : 1 ≤ F t := F_ge_one t ht
  have h1 : 2 * F t ≤ 2 * F (t + k - 2) := by linarith
  have h2 : F t * c + c ≤ 2 * F t * c := by nlinarith
  nlinarith

/-- The arithmetic of the `k = 1`, even `t` case (Lipschitz bound). -/
lemma arith_k1_even {t : ℕ} {c s : ℝ} (ht : 1 ≤ t) (hte : t % 2 = 0) (hsc : s ≤ c) :
    F t * c ≤ 2 * F (t - 1) * c + c - 2 * s := by
  have hodd : Odd (t - 1) := by
    rw [Nat.odd_iff]; omega
  have hrec := F_rec' (t - 1)
  rw [show t - 1 + 1 = t from by omega, hodd.neg_one_pow] at hrec
  rw [hrec]
  nlinarith

/-- The case `k = 1` where the piece of the zeroth bin is a global minimum:
peel it off (exact append-minimum rule) and apply the outer induction
hypothesis to the halved rest. -/
lemma step_min {n : ℕ} {c : ℝ} (hc : 0 < c)
    (IH : ∀ (m' : ℕ), m' < n + 1 → ∀ (c' : ℝ), 0 < c' → ∀ (N' : ℕ), GoodN m' c' N')
    (G : Fin (n + 1) → List ℝ) (hne : ∀ j, G j ≠ [])
    (hcap : ∀ j, (G j).sum ≤ (2 : ℝ) ^ (j : ℕ) * c)
    (hpos : ∀ j (x : ℝ), x ∈ G j → 0 < x)
    (hNlt : (List.ofFn G).flatten.length < 2 * (n + 1))
    (hB1 : (G 0).length = 1) (s : ℝ) (hs : G 0 = [s])
    (hmin : ∀ y ∈ (List.ofFn G).flatten, s ≤ y ∨ y = s) :
    Good (n + 1) c G := by
  show F (2 * (n + 1) - (List.ofFn G).flatten.length) * c
    - (((2 : ℝ) ^ (n + 1) - 1) * c - (List.ofFn G).flatten.sum)
    ≤ alt (List.ofFn G).flatten
  have hQ : (List.ofFn G).flatten = [s] ++ rest G := by
    rw [flatten_eq_append (G := G), hs]
  have hlen : (List.ofFn G).flatten.length = (rest G).length + 1 := by
    rw [hQ]; simp
  have hsle : s ≤ c := by
    have h := hcap 0
    rw [hs] at h
    simpa using h
  have hRle : (rest G).length ≤ 2 * n := by omega
  have hHN : (List.ofFn (halveG G)).flatten.length = (rest G).length := by
    rw [halveG_flat, List.length_map]
  have hIH := IH n (by omega) c hc (rest G).length (halveG G) (halveG_ne G hne)
    (halveG_sum_le (le_of_lt hc) G hcap) (halveG_pos G hpos) hHN
  unfold Good at hIH
  rw [hHN] at hIH
  have hexp : 2 * n - (rest G).length
      = 2 * (n + 1) - (List.ofFn G).flatten.length - 1 := by omega
  rw [hexp] at hIH
  have hs_le_rest : ∀ y ∈ rest G, s ≤ y := by
    intro y hy
    have hyQ : y ∈ (List.ofFn G).flatten := by
      rw [hQ]; exact List.mem_append.mpr (Or.inr hy)
    rcases hmin y hyQ with h | h
    · exact h
    · rw [h]
  have haltQ : alt (List.ofFn G).flatten
      = alt (rest G) + (-1 : ℝ) ^ (rest G).length * s := by
    rw [hQ]
    have hperm : List.Perm ([s] ++ rest G) (rest G ++ [s]) := List.perm_append_comm
    rw [alt_perm hperm]
    exact Submission.Obl.toponly_all_ge.alt_append_singleton_of_forall_ge hs_le_rest
  have haltR : alt (rest G) = 2 * alt (List.ofFn (halveG G)).flatten := alt_rest G
  have hDH2 : 2 * (((2 : ℝ) ^ n - 1) * c - (List.ofFn (halveG G)).flatten.sum)
      = (((2 : ℝ) ^ (n + 1) - 1) * c - (List.ofFn G).flatten.sum) + s - c := by
    rw [halveG_flat, sum_map_mul, hQ, List.sum_append, List.sum_singleton]
    ring
  have hsign : (-1 : ℝ) ^ (rest G).length
      = (-1 : ℝ) ^ (2 * (n + 1) - (List.ofFn G).flatten.length - 1) := by
    exact neg_one_pow_eq_of_add_eq_two_mul (n := n) (by omega)
  have harith := arith_min (t := 2 * (n + 1) - (List.ofFn G).flatten.length) (by omega) hsle
  have h1 : 2 * (F (2 * (n + 1) - (List.ofFn G).flatten.length - 1) * c
      - (((2 : ℝ) ^ n - 1) * c - (List.ofFn (halveG G)).flatten.sum))
      ≤ alt (rest G) := by rw [haltR]; linarith
  rw [haltQ, hsign]
  linarith

/-- The induction step at `m = n + 1`. -/
lemma step {n : ℕ} {c : ℝ} (hc : 0 < c)
    (IH : ∀ (m' : ℕ), m' < n + 1 → ∀ (c' : ℝ), 0 < c' → ∀ (N' : ℕ), GoodN m' c' N')
    (N : ℕ) : GoodN (n + 1) c N := by
  induction N using Nat.strong_induction_on with
  | ind N ihN =>
    intro G hne hcap hpos hlen
    show F (2 * (n + 1) - (List.ofFn G).flatten.length) * c
      - (((2 : ℝ) ^ (n + 1) - 1) * c - (List.ofFn G).flatten.sum)
      ≤ alt (List.ofFn G).flatten
    rw [hlen]
    by_cases hNge : 2 * (n + 1) ≤ N
    · have hzero : 2 * (n + 1) - N = 0 := by omega
      rw [hzero]
      have hsum_cap : (List.ofFn G).flatten.sum ≤ ((2 : ℝ) ^ (n + 1) - 1) * c := by
        rw [Submission.Obl.toponly_all_ge.sum_flatten_ofFn]
        calc Finset.univ.sum (fun j : Fin (n + 1) => (G j).sum)
            ≤ Finset.univ.sum (fun j : Fin (n + 1) => (2 : ℝ) ^ (j : ℕ) * c) :=
              Finset.sum_le_sum (fun j _ => hcap j)
          _ = ((2 : ℝ) ^ (n + 1) - 1) * c := by
              rw [← Finset.sum_mul, Submission.Obl.toponly_all_ge.geom_sum_two_fin]
      have hposQ : ∀ x ∈ (List.ofFn G).flatten, 0 ≤ x := by
        intro x hx
        rw [List.mem_flatten] at hx
        obtain ⟨l, hl, hxl⟩ := hx
        rw [List.mem_ofFn] at hl
        obtain ⟨j, rfl⟩ := hl
        exact le_of_lt (hpos j x hxl)
      have halt := alt_nonneg hposQ
      rw [F_zero, zero_mul]
      linarith
    · have hNlt : N < 2 * (n + 1) := by omega
      have ht : 1 ≤ 2 * (n + 1) - N := by omega
      set B : List ℝ := G 0 with hBdef
      set R : List ℝ := rest G with hRdef
      have hQ : (List.ofFn G).flatten = B ++ R := by
        rw [hBdef, hRdef]; exact flatten_eq_append G
      have hNQ : N = B.length + R.length := by rw [← hlen, hQ, List.length_append]
      have hBne : B ≠ [] := by rw [hBdef]; exact hne 0
      have hBpos : ∀ x ∈ B, 0 < x := by
        intro x hx; rw [hBdef] at hx; exact hpos 0 x hx
      have hBnonneg : ∀ x ∈ B, 0 ≤ x := fun x hx => le_of_lt (hBpos x hx)
      have hBsum_le : B.sum ≤ c := by
        have h := hcap 0
        simpa using h
      have hRpos : ∀ x ∈ R, 0 < x := by
        intro x hx
        rw [hRdef, rest, restF, List.mem_flatten] at hx
        obtain ⟨l, hl, hxl⟩ := hx
        rw [List.mem_ofFn] at hl
        obtain ⟨i, rfl⟩ := hl
        exact hpos i.succ x hxl
      have hRnonneg : ∀ x ∈ R, 0 ≤ x := fun x hx => le_of_lt (hRpos x hx)
      have hkpos : 0 < B.length := by
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil B hBne
        exact List.length_pos_iff_exists_mem.mpr ⟨x, hx⟩
      rcases Nat.lt_or_ge B.length 2 with hk1 | hk2
      · -- `B` has exactly one piece
        have hk1' : B.length = 1 := by omega
        obtain ⟨s, hs⟩ := List.length_eq_one_iff.mp hk1'
        have hG0 : G 0 = [s] := by rw [← hBdef]; exact hs
        have hs_pos : 0 < s := hBpos s (by rw [hs]; simp)
        have hsle_c : s ≤ c := by
          have h := hBsum_le
          rw [hs] at h
          simpa using h
        by_cases hmin : ∀ y ∈ R, s ≤ y
        · have hminQ : ∀ y ∈ (List.ofFn G).flatten, s ≤ y ∨ y = s := by
            intro y hy
            rw [hQ] at hy
            rcases List.mem_append.mp hy with hy | hy
            · rw [hs] at hy
              rw [List.mem_singleton] at hy
              exact Or.inr hy
            · exact Or.inl (hmin y hy)
          have hsm := step_min hc IH G hne hcap hpos (by rw [hlen]; exact hNlt)
            (by rw [← hBdef]; exact hk1') s hG0 hminQ
          unfold Good at hsm
          rw [hlen] at hsm
          exact hsm
        · push_neg at hmin
          obtain ⟨y0, hy0R, hy0s⟩ := hmin
          have hRne : R ≠ [] := by intro h; rw [h] at hy0R; simp at hy0R
          by_cases hteven : (2 * (n + 1) - N) % 2 = 0
          · -- `t` even: the Lipschitz bound suffices
            have hRle : R.length ≤ 2 * n := by omega
            have hHN : (List.ofFn (halveG G)).flatten.length = R.length := by
              rw [halveG_flat, List.length_map, hRdef]
            have hIH := IH n (by omega) c hc R.length (halveG G) (halveG_ne G hne)
              (halveG_sum_le (le_of_lt hc) G hcap) (halveG_pos G hpos) hHN
            unfold Good at hIH
            rw [hHN] at hIH
            have hexp : 2 * n - R.length = 2 * (n + 1) - N - 1 := by omega
            rw [hexp] at hIH
            have haltR : alt R = 2 * alt (List.ofFn (halveG G)).flatten := alt_rest G
            have hDH2 : 2 * (((2 : ℝ) ^ n - 1) * c - (List.ofFn (halveG G)).flatten.sum)
                = (((2 : ℝ) ^ (n + 1) - 1) * c - (List.ofFn G).flatten.sum) + B.sum - c := by
              rw [halveG_flat, sum_map_mul, hQ, List.sum_append]
              ring
            have h1 : alt R - B.sum ≤ alt (List.ofFn G).flatten := by
              rw [hQ]
              rw [show alt (B ++ R) = alt (R ++ B) from alt_perm (List.perm_append_comm)]
              exact alt_append_sub_le hRnonneg B hBnonneg
            have h2 : 2 * (F (2 * (n + 1) - N - 1) * c
                - (((2 : ℝ) ^ n - 1) * c - (List.ofFn (halveG G)).flatten.sum))
                ≤ alt R := by rw [haltR]; linarith
            have harith := arith_k1_even ht hteven hBsum_le
            linarith
          · -- `t` odd: find the global minimum
            have htodd : (2 * (n + 1) - N) % 2 = 1 := by omega
            obtain ⟨q, hq_eq⟩ : ∃ q, R.min? = some q := by
              cases h : R.min? with
              | none => exact absurd (List.min?_eq_none_iff.mp h) hRne
              | some q => exact ⟨q, rfl⟩
            obtain ⟨hqR, hqle⟩ := List.min?_eq_some_iff.mp hq_eq
            have hqs : q < s := lt_of_le_of_lt (hqle y0 hy0R) hy0s
            have hqQ : ∀ y ∈ (List.ofFn G).flatten, q ≤ y := by
              intro y hy
              rw [hQ] at hy
              rcases List.mem_append.mp hy with hy | hy
              · rw [hs] at hy
                rw [List.mem_singleton] at hy
                subst hy
                exact le_of_lt hqs
              · exact hqle y hy
            have hqpos : 0 < q := hRpos q hqR
            have hqrest : q ∈ (restF G).flatten := by
              have h := hqR
              rw [hRdef] at h
              exact h
            rw [restF, List.mem_flatten] at hqrest
            obtain ⟨l, hl, hql⟩ := hqrest
            rw [List.mem_ofFn] at hl
            obtain ⟨i, rfl⟩ := hl
            rcases Nat.lt_or_ge (G i.succ).length 2 with hglen1 | hglen2
            · -- the bin of `q` is a singleton: swap bins `0` and `i.succ`
              have hglenpos : 0 < (G i.succ).length := by
                rcases Nat.lt_or_ge 0 (G i.succ).length with h | h
                · exact h
                · exfalso
                  have h0 : (G i.succ) = [] := List.length_eq_zero_iff.mp (by omega)
                  rw [h0] at hql
                  simp at hql
              have hglen1' : (G i.succ).length = 1 := by omega
              obtain ⟨q', hq'⟩ := List.length_eq_one_iff.mp hglen1'
              have hqq : q = q' := by
                rw [hq'] at hql
                simpa using hql
              have hGi : G i.succ = [q] := by rw [hq', ← hqq]
              set σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap (0 : Fin (n + 1)) i.succ with hσdef
              set G' : Fin (n + 1) → List ℝ := G ∘ σ with hG'def
              have hG'apply : ∀ j, G' j = G (σ j) := by
                intro j; rw [hG'def]; rfl
              have hσ0 : σ (0 : Fin (n + 1)) = i.succ := by
                rw [hσdef]; exact Equiv.swap_apply_left _ _
              have hblocks : List.Perm (List.ofFn G') (List.ofFn G) := by
                have h := Equiv.Perm.ofFn_comp_perm σ G
                rwa [← hG'def] at h
              have hQperm : List.Perm (List.ofFn G').flatten (List.ofFn G).flatten := hblocks.flatten
              have hne' : ∀ j, G' j ≠ [] := by
                intro j; rw [hG'apply j]; exact hne (σ j)
              have hpos' : ∀ j (x : ℝ), x ∈ G' j → 0 < x := by
                intro j x hx; rw [hG'apply j] at hx; exact hpos (σ j) x hx
              have hcap' : ∀ j, (G' j).sum ≤ (2 : ℝ) ^ (j : ℕ) * c := by
                intro j
                rw [hG'apply j]
                by_cases hj0 : j = 0
                · have hσj : σ j = i.succ := by rw [hj0, hσdef]; exact Equiv.swap_apply_left _ _
                  rw [hσj, hGi, hj0]
                  simpa using le_trans (le_of_lt hqs) hsle_c
                · by_cases hji : j = i.succ
                  · have hσj : σ j = 0 := by rw [hji, hσdef]; exact Equiv.swap_apply_right _ _
                    rw [hσj, hG0]
                    simp only [List.sum_singleton]
                    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (j : ℕ) := one_le_pow₀ (by norm_num)
                    nlinarith [hsle_c, hc, hpow]
                  · have hσj : σ j = j := by
                      rw [hσdef]
                      exact Equiv.swap_apply_of_ne_of_ne hj0 hji
                    rw [hσj]
                    exact hcap j
              have hB1' : (G' 0).length = 1 := by
                rw [hG'apply 0, hσ0, hGi]; simp
              have hs' : G' 0 = [q] := by
                rw [hG'apply 0, hσ0, hGi]
              have hmin' : ∀ y ∈ (List.ofFn G').flatten, q ≤ y ∨ y = q := by
                intro y hy
                exact Or.inl (hqQ y (hQperm.mem_iff.mp hy))
              have hNlt' : (List.ofFn G').flatten.length < 2 * (n + 1) := by
                rw [hQperm.length_eq, hlen]; exact hNlt
              have hGood' := step_min hc IH G' hne' hcap' hpos' hNlt' hB1' q hs' hmin'
              unfold Good at hGood'
              rw [hQperm.length_eq, hQperm.sum_eq, alt_perm hQperm] at hGood'
              rw [hlen] at hGood'
              exact hGood'
            · -- the bin of `q` is cut: remove `q` and use the inner induction
              set G'' : Fin (n + 1) → List ℝ :=
                Function.update G i.succ ((G i.succ).erase q) with hG''def
              have hperm : List.Perm ((List.ofFn G).flatten) (q :: (List.ofFn G'').flatten) := by
                rw [hG''def]
                exact perm_flatten_update_erase G i.succ hql
              have hne'' : ∀ j, G'' j ≠ [] := by
                intro j
                by_cases hj : j = i.succ
                · subst hj
                  rw [hG''def, Function.update_self]
                  intro h
                  have h0 : ((G i.succ).erase q).length = 0 := by rw [h]; simp
                  have h1 := List.length_erase_of_mem hql
                  omega
                · rw [hG''def, Function.update_of_ne hj]
                  exact hne j
              have hcap'' : ∀ j, (G'' j).sum ≤ (2 : ℝ) ^ (j : ℕ) * c := by
                intro j
                by_cases hj : j = i.succ
                · subst hj
                  rw [hG''def, Function.update_self]
                  have hsum_e := List.sum_erase (a := q) (l := G i.succ) hql
                  have hc' := hcap i.succ
                  linarith [hqpos]
                · rw [hG''def, Function.update_of_ne hj]
                  exact hcap j
              have hpos'' : ∀ j (x : ℝ), x ∈ G'' j → 0 < x := by
                intro j x hx
                by_cases hj : j = i.succ
                · subst hj
                  rw [hG''def, Function.update_self] at hx
                  exact hpos i.succ x (List.mem_of_mem_erase hx)
                · rw [hG''def, Function.update_of_ne hj] at hx
                  exact hpos j x hx
              have hlen'' : (List.ofFn G'').flatten.length = N - 1 := by
                have hl := hperm.length_eq
                rw [hlen, List.length_cons] at hl
                omega
              have hIH'' := ihN (N - 1) (by omega) G'' hne'' hcap'' hpos'' hlen''
              unfold Good at hIH''
              rw [hlen''] at hIH''
              have hexp'' : 2 * (n + 1) - (N - 1) = 2 * (n + 1) - N + 1 := by omega
              rw [hexp''] at hIH''
              have hsum'' : (List.ofFn G'').flatten.sum
                  = (List.ofFn G).flatten.sum - q := by
                have hs := hperm.sum_eq
                rw [List.sum_cons] at hs
                linarith
              have haltQ'' : alt (List.ofFn G).flatten
                  = alt (List.ofFn G'').flatten + (-1 : ℝ) ^ (N - 1) * q := by
                rw [alt_perm hperm]
                have hperm2 : List.Perm (q :: (List.ofFn G'').flatten)
                    ((List.ofFn G'').flatten ++ [q]) :=
                  (List.perm_append_singleton q _).symm
                rw [alt_perm hperm2]
                rw [Submission.Obl.toponly_all_ge.alt_append_singleton_of_forall_ge
                  (h := fun y hy => hqQ y (hperm.mem_iff.mpr (List.mem_cons_of_mem q hy)))]
                rw [hlen'']
              have hsign : (-1 : ℝ) ^ (N - 1) = 1 := by
                apply Even.neg_one_pow
                rw [Nat.even_iff]
                omega
              rw [hsign, one_mul] at haltQ''
              have hD'' : ((2 : ℝ) ^ (n + 1) - 1) * c - (List.ofFn G'').flatten.sum
                  = (((2 : ℝ) ^ (n + 1) - 1) * c - (List.ofFn G).flatten.sum) + q := by
                rw [hsum'']; ring
              have hmono : F (2 * (n + 1) - N) ≤ F (2 * (n + 1) - N + 1) :=
                F_le_succ (2 * (n + 1) - N) ht
              rw [haltQ'']
              nlinarith [hIH'', hD'', hmono, hc]
      · -- `B` has at least two pieces
        have hRle : R.length ≤ 2 * n := by omega
        have hHN : (List.ofFn (halveG G)).flatten.length = R.length := by
          rw [halveG_flat, List.length_map, hRdef]
        have hIH := IH n (by omega) c hc R.length (halveG G) (halveG_ne G hne)
          (halveG_sum_le (le_of_lt hc) G hcap) (halveG_pos G hpos) hHN
        unfold Good at hIH
        rw [hHN] at hIH
        have hexp : 2 * n - R.length = 2 * (n + 1) - N + B.length - 2 := by omega
        rw [hexp] at hIH
        have haltR : alt R = 2 * alt (List.ofFn (halveG G)).flatten := alt_rest G
        have hDH2 : 2 * (((2 : ℝ) ^ n - 1) * c - (List.ofFn (halveG G)).flatten.sum)
            = (((2 : ℝ) ^ (n + 1) - 1) * c - (List.ofFn G).flatten.sum) + B.sum - c := by
          rw [halveG_flat, sum_map_mul, hQ, List.sum_append]
          ring
        have h1 : alt R - B.sum ≤ alt (List.ofFn G).flatten := by
          rw [hQ]
          rw [show alt (B ++ R) = alt (R ++ B) from alt_perm (List.perm_append_comm)]
          exact alt_append_sub_le hRnonneg B hBnonneg
        have h2 : 2 * (F (2 * (n + 1) - N + B.length - 2) * c
            - (((2 : ℝ) ^ n - 1) * c - (List.ofFn (halveG G)).flatten.sum))
            ≤ alt R := by rw [haltR]; linarith
        have harith := arith_k2 hc hk2 ht hBsum_le
        linarith

/-- The core lemma. -/
theorem coreN : ∀ (m : ℕ), ∀ (c : ℝ), 0 < c → ∀ (N : ℕ), GoodN m c N := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro c hc N
    rcases m with _ | n
    · intro G hne hcap hpos hlen
      have hQ0 : (List.ofFn G).flatten = [] := by simp
      unfold Good
      rw [hQ0]
      simp [alt, sortD]
    · exact step hc (fun m' hm' c' hc' N' => ih m' hm' c' hc' N') N


end

end Submission.Obl.many_cut_three_near_many

theorem Submission.many_cut_three_near_many : ∀ (m : ℕ), 0 < m → ∀ (G : Fin m → List ℝ), (∀ (j : Fin m), (G j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ m - 1)) → (∀ (j : Fin m) (x : ℝ), x ∈ G j → 0 < x) → (List.ofFn G).flatten.length ≤ 2 * m - 1 → (∀ (j : Fin m), (j : ℕ) = m - 1 → 3 ≤ (G j).length) → (∃ (j : Fin m), (j : ℕ) < m - 1 ∧ 2 ≤ (G j).length) → ¬ (((List.ofFn (fun j : Fin m => (G j).length)).take (m - 1)).sum = m) ∧ ¬ (((List.ofFn (fun j : Fin m => (G j).length)).take (m - 1)).sum = m + 1) → (∀ (j : Fin m), (j : ℕ) = m - 1 → 4 ≤ (G j).length) → (∀ (j : Fin m), (j : ℕ) < m - 2 → (G j).length = 1) → ¬ (((List.ofFn (fun j : Fin m => (G j).length)).take (m - 1)).sum = m + 2) → (∀ (m' : ℕ), 0 < m' → m' < m → ∀ (G' : Fin m' → List ℝ), (∀ (j : Fin m'), (G' j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ m' - 1)) → (∀ (j : Fin m') (x : ℝ), x ∈ G' j → 0 < x) → (List.ofFn G').flatten.length ≤ 2 * m' - 1 → (1 + ((2 : ℝ) ^ (2 * m' - (List.ofFn G').flatten.length) + (-1 : ℝ) ^ (2 * m' - (List.ofFn G').flatten.length - 1)) / (3 * ((2 : ℝ) ^ m' - 1))) / 2 ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G').flatten) → (1 + ((2 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length) + (-1 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length - 1)) / (3 * ((2 : ℝ) ^ m - 1))) / 2 ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G).flatten := by
  intro m hm G hsum hpos hlen htop3 hcut hne1 htop4 hsingle hne2 hIH
  set c : ℝ := 1 / ((2 : ℝ) ^ m - 1) with hcdef
  have hDpos : (0 : ℝ) < (2 : ℝ) ^ m - 1 := by
    have h2 : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - 1) * 2 := by
      have h := pow_succ (2 : ℝ) (m - 1)
      rwa [Nat.sub_add_cancel hm] at h
    have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ (m - 1) := one_le_pow₀ (by norm_num)
    rw [h2]; nlinarith
  have hDne : ((2 : ℝ) ^ m - 1) ≠ 0 := ne_of_gt hDpos
  have hcpos : 0 < c := by rw [hcdef]; exact one_div_pos.mpr hDpos
  have hne : ∀ j : Fin m, G j ≠ [] := by
    intro j hj
    have h := hsum j
    rw [hj] at h
    simp at h
    exact (div_ne_zero (pow_ne_zero _ (by norm_num)) hDne) h.symm
  have hcap : ∀ j : Fin m, (G j).sum ≤ (2 : ℝ) ^ (j : ℕ) * c := by
    intro j
    rw [hsum j, hcdef, div_eq_mul_inv, one_div]
  have hcore := Submission.Obl.many_cut_three_near_many.coreN m c hcpos
    (List.ofFn G).flatten.length G hne hcap hpos rfl
  unfold Submission.Obl.many_cut_three_near_many.Good at hcore
  have hsumQ : (List.ofFn G).flatten.sum = 1 := by
    rw [Submission.Obl.toponly_all_ge.sum_flatten_ofFn]
    have hb : ∀ j : Fin m, (G j).sum = (2 : ℝ) ^ (j : ℕ) * c := by
      intro j
      rw [hsum j, hcdef, div_eq_mul_inv, one_div]
    simp only [hb]
    rw [← Finset.sum_mul, Submission.Obl.toponly_all_ge.geom_sum_two_fin, hcdef]
    field_simp
  have hdelta0 : ((2 : ℝ) ^ m - 1) * c - (List.ofFn G).flatten.sum = 0 := by
    rw [hsumQ, hcdef]
    field_simp
    ring
  have hF : Submission.Obl.many_cut_three_near_many.F
      (2 * m - (List.ofFn G).flatten.length) * c
      ≤ Submission.Obl.push_step_two.alt (List.ofFn G).flatten := by
    linarith
  have ht : 1 ≤ 2 * m - (List.ofFn G).flatten.length := by omega
  have hFval : Submission.Obl.many_cut_three_near_many.F
        (2 * m - (List.ofFn G).flatten.length) * c
      = ((2 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length) +
          (-1 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length - 1))
        / (3 * ((2 : ℝ) ^ m - 1)) := by
    have e : 2 * m - (List.ofFn G).flatten.length
        = (2 * m - (List.ofFn G).flatten.length - 1) + 1 := by omega
    rw [e, Submission.Obl.many_cut_three_near_many.F_succ, hcdef]
    rw [show 2 * m - (List.ofFn G).flatten.length - 1 + 1
        = 2 * m - (List.ofFn G).flatten.length from by omega]
    field_simp [hDne]
  have htwo := Submission.Obl.push_step_two.two_mul_firstPlayerShare (List.ofFn G).flatten
  have hsum1 : (List.ofFn G).flatten.sum = 1 := hsumQ
  have hfin : (1 + ((2 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length) +
        (-1 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length - 1)) / (3 * ((2 : ℝ) ^ m - 1))) / 2
      ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G).flatten := by
    rw [← hFval]
    linarith
  exact hfin
