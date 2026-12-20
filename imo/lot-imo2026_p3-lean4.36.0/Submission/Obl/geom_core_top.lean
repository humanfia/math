import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.geom_core_top`
-/

namespace Submission.Obl.geom_core_top

/-! ## Alternating sums of lists -/

/-- The alternating sum of a list, `a - b + c - ...` -/
def altAux : List ℝ → ℝ
  | [] => 0
  | [x] => x
  | x :: y :: t => x - y + altAux t

lemma altAux_nil : altAux [] = 0 := rfl

lemma altAux_cons_cons (x y : ℝ) (t : List ℝ) : altAux (x :: y :: t) = x - y + altAux t := rfl

lemma altAux_cons (x : ℝ) (t : List ℝ) : altAux (x :: t) = x - altAux t := by
  induction t generalizing x with
  | nil => simp [altAux]
  | cons y t ih =>
    rw [altAux_cons_cons, ih y]
    ring


/-- The alternating sum of the descending sort of `L`. -/
noncomputable def altSort (L : List ℝ) : ℝ := altAux (L.mergeSort (· ≥ ·))

/-- Insert `x` into a list sorted non-increasingly. -/
noncomputable def ins (x : ℝ) : List ℝ → List ℝ
  | [] => [x]
  | y :: t => if x ≥ y then x :: y :: t else y :: ins x t

lemma ins_perm (x : ℝ) (L : List ℝ) : (ins x L).Perm (x :: L) := by
  induction L with
  | nil => simp [ins]
  | cons y t ih =>
    unfold ins
    split_ifs with h
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y t)

lemma ins_pairwise (x : ℝ) (L : List ℝ) (hL : L.Pairwise (· ≥ ·)) :
    (ins x L).Pairwise (· ≥ ·) := by
  induction L with
  | nil => simp [ins]
  | cons y t ih =>
    have hyt : ∀ z ∈ t, y ≥ z := (List.pairwise_cons.mp hL).1
    have ht : t.Pairwise (· ≥ ·) := (List.pairwise_cons.mp hL).2
    unfold ins
    split_ifs with h
    · rw [List.pairwise_cons]
      refine ⟨?_, hL⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hzt
      · exact h
      · exact le_trans (hyt z hzt) h
    · rw [List.pairwise_cons]
      refine ⟨?_, ih ht⟩
      intro z hz
      have hz' : z ∈ x :: t := (ins_perm x t).mem_iff.mp hz
      rcases List.mem_cons.mp hz' with rfl | hzt
      · exact le_of_lt (lt_of_not_ge h)
      · exact hyt z hzt

lemma ins_of_forall_ge (x : ℝ) (L : List ℝ) (h : ∀ z ∈ L, x ≥ z) : ins x L = x :: L := by
  induction L with
  | nil => simp [ins]
  | cons y t ih =>
    unfold ins
    split_ifs with hxy
    · rfl
    · exact absurd (h y (by simp)) hxy

lemma ins_altAux_lipschitz (q : List ℝ) (hq : q.Pairwise (· ≥ ·))
    (hq0 : ∀ z ∈ q, 0 ≤ z) :
    ∀ x y : ℝ, 0 ≤ x → x ≤ y → |altAux (ins y q) - altAux (ins x q)| ≤ y - x := by
  induction q with
  | nil =>
    intro x y hx hxy
    rw [ins, ins, altAux_cons, altAux_cons]
    simp only [altAux_nil]
    have he : y - 0 - (x - 0) = y - x := by ring
    rw [he, abs_of_nonneg (by linarith : (0:ℝ) ≤ y - x)]
  | cons q1 t ih =>
    intro x y hx hxy
    have hpair := List.pairwise_cons.mp hq
    have hq1t : ∀ z ∈ t, q1 ≥ z := hpair.1
    have ht : t.Pairwise (· ≥ ·) := hpair.2
    have hq10 : 0 ≤ q1 := hq0 q1 (by simp)
    have ht0 : ∀ z ∈ t, 0 ≤ z := fun z hz => hq0 z (by simp [hz])
    by_cases hx1 : x ≥ q1
    · have hy1 : y ≥ q1 := le_trans hx1 hxy
      rw [ins, ins, if_pos hy1, if_pos hx1, altAux_cons_cons, altAux_cons_cons]
      have he : y - q1 + altAux t - (x - q1 + altAux t) = y - x := by ring
      rw [he, abs_of_nonneg (by linarith : (0:ℝ) ≤ y - x)]
    · have hxlt : x < q1 := lt_of_not_ge hx1
      by_cases hy1 : y ≥ q1
      · rw [ins, ins, if_pos hy1, if_neg hx1]
        rw [altAux_cons_cons, altAux_cons]
        have hins_q1 : ins q1 t = q1 :: t := ins_of_forall_ge q1 t hq1t
        have ih' := ih ht ht0 x q1 hx (le_of_lt hxlt)
        rw [hins_q1, altAux_cons] at ih'
        rw [abs_le] at ih' ⊢
        constructor <;> linarith [ih'.1, ih'.2]
      · have hylt : y < q1 := lt_of_not_ge hy1
        rw [ins, ins, if_neg hy1, if_neg hx1]
        rw [altAux_cons, altAux_cons]
        have ih' := ih ht ht0 x y hx hxy
        have he : q1 - altAux (ins y t) - (q1 - altAux (ins x t))
            = altAux (ins x t) - altAux (ins y t) := by ring
        rw [he, abs_sub_comm]
        exact ih'

lemma altSort_perm {L L' : List ℝ} (h : L.Perm L') : altSort L = altSort L' := by
  unfold altSort
  have heq : L.mergeSort (· ≥ ·) = L'.mergeSort (· ≥ ·) :=
    List.Perm.eq_of_pairwise' (List.pairwise_mergeSort' _ L) (List.pairwise_mergeSort' _ L')
      ((List.mergeSort_perm L _).trans (h.trans (List.mergeSort_perm L' _).symm))
  rw [heq]

lemma altSort_append_singleton (L : List ℝ) (x : ℝ) :
    altSort (L ++ [x]) = altAux (ins x (L.mergeSort (· ≥ ·))) := by
  unfold altSort
  have hq : (L.mergeSort (· ≥ ·)).Pairwise (· ≥ ·) := List.pairwise_mergeSort' _ L
  have h1 : (ins x (L.mergeSort (· ≥ ·))).Pairwise (· ≥ ·) := ins_pairwise x _ hq
  have h2 : ((L ++ [x]).mergeSort (· ≥ ·)).Pairwise (· ≥ ·) := List.pairwise_mergeSort' _ _
  have hp : (ins x (L.mergeSort (· ≥ ·))).Perm ((L ++ [x]).mergeSort (· ≥ ·)) := by
    refine (ins_perm x _).trans ?_
    refine (List.Perm.cons x (List.mergeSort_perm L _)).trans ?_
    refine (List.perm_append_comm (l₁ := [x]) (l₂ := L)).trans ?_
    exact (List.mergeSort_perm (L ++ [x]) _).symm
  have heq := List.Perm.eq_of_pairwise' h1 h2 hp
  rw [heq]

lemma altSort_append_lipschitz (L : List ℝ) (hL : ∀ z ∈ L, 0 ≤ z)
    (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    |altSort (L ++ [x]) - altSort (L ++ [y])| ≤ y - x := by
  rw [altSort_append_singleton, altSort_append_singleton]
  rw [abs_sub_comm]
  exact ins_altAux_lipschitz (L.mergeSort (· ≥ ·)) (List.pairwise_mergeSort' _ L)
    (fun z hz => hL z ((List.mergeSort_perm L _).mem_iff.mp hz)) x y hx hxy

lemma altSort_cons_cons_of_ge (x y : ℝ) (L : List ℝ) (hxy : x ≥ y)
    (hL : ∀ z ∈ L, z ≤ y) :
    altSort (x :: y :: L) = x - y + altSort L := by
  unfold altSort
  have hq : (L.mergeSort (· ≥ ·)).Pairwise (· ≥ ·) := List.pairwise_mergeSort' _ L
  have hsorted : (x :: y :: L.mergeSort (· ≥ ·)).Pairwise (· ≥ ·) := by
    rw [List.pairwise_cons]
    refine ⟨?_, ?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hzL
      · exact hxy
      · exact le_trans (hL z ((List.mergeSort_perm L _).mem_iff.mp hzL)) hxy
    · rw [List.pairwise_cons]
      exact ⟨fun z hz => hL z ((List.mergeSort_perm L _).mem_iff.mp hz), hq⟩
  have hperm : ((x :: y :: L).mergeSort (· ≥ ·)).Perm (x :: y :: L.mergeSort (· ≥ ·)) :=
    (List.mergeSort_perm (x :: y :: L) _).trans
      ((List.Perm.cons x (List.Perm.cons y (List.mergeSort_perm L _))).symm)
  have heq : (x :: y :: L).mergeSort (· ≥ ·) = x :: y :: L.mergeSort (· ≥ ·) :=
    List.Perm.eq_of_pairwise' (List.pairwise_mergeSort' _ _) hsorted hperm
  rw [heq]
  exact altAux_cons_cons x y _

lemma altAux_nonneg (L : List ℝ) (hL : L.Pairwise (· ≥ ·)) (h0 : ∀ z ∈ L, 0 ≤ z) :
    0 ≤ altAux L := by
  match L with
  | [] => simp [altAux]
  | [x] => simpa [altAux] using h0 x (by simp)
  | x :: y :: t =>
    have hpair := List.pairwise_cons.mp hL
    have hxy : x ≥ y := hpair.1 y (by simp)
    have ht : t.Pairwise (· ≥ ·) := (List.pairwise_cons.mp hpair.2).2
    have ht0 : ∀ z ∈ t, 0 ≤ z := fun z hz => h0 z (by simp [hz])
    have ih := altAux_nonneg t ht ht0
    rw [altAux_cons_cons]
    linarith

lemma altSort_nonneg (L : List ℝ) (h0 : ∀ z ∈ L, 0 ≤ z) : 0 ≤ altSort L := by
  unfold altSort
  exact altAux_nonneg _ (List.pairwise_mergeSort' _ L)
    (fun z hz => h0 z ((List.mergeSort_perm L _).mem_iff.mp hz))

/-! ## The singleton list `c, 2c, ..., 2^(m-2) c` -/

/-- The list of singleton values `c * 2^0, c * 2^1, ..., c * 2^(m-2)`. -/
def sing (m : ℕ) (c : ℝ) : List ℝ := (List.range (m - 1)).map (fun j => c * (2:ℝ)^j)

lemma sing_mem {m : ℕ} {c x : ℝ} (hx : x ∈ sing m c) :
    ∃ j, j < m - 1 ∧ x = c * (2:ℝ)^j := by
  unfold sing at hx
  rcases List.mem_map.mp hx with ⟨j, hj, rfl⟩
  exact ⟨j, List.mem_range.mp hj, rfl⟩

lemma sing_pos {m : ℕ} {c : ℝ} (hc : 0 < c) {x : ℝ} (hx : x ∈ sing m c) : 0 < x := by
  obtain ⟨j, _, rfl⟩ := sing_mem hx
  positivity

lemma sing_succ (c : ℝ) (m : ℕ) (hm : 1 ≤ m) :
    sing (m + 1) c = sing m c ++ [c * (2:ℝ)^(m-1)] := by
  unfold sing
  rw [show m + 1 - 1 = m by omega]
  rw [show List.range m = List.range (m - 1) ++ [m - 1] by
    conv_lhs => rw [show m = (m - 1) + 1 by omega]
    rw [List.range_succ]]
  rw [List.map_append, List.map_singleton]

lemma sing_le_top {m : ℕ} {c : ℝ} (hc : 0 < c) {x : ℝ} (hx : x ∈ sing m c) :
    x ≤ c * (2:ℝ)^(m-2) := by
  obtain ⟨j, hj, rfl⟩ := sing_mem hx
  have hjc : j ≤ m - 2 := by omega
  have hp : (2:ℝ)^j ≤ (2:ℝ)^(m-2) := pow_le_pow_right₀ (by norm_num) hjc
  exact mul_le_mul_of_nonneg_left hp (le_of_lt hc)

lemma sing_zero (c : ℝ) : sing 0 c = [] := by simp [sing]

/-! ## Elementary list-sum bounds -/

lemma sum_nonneg_of_pos (L : List ℝ) (h : ∀ x ∈ L, 0 < x) : 0 ≤ L.sum := by
  induction L with
  | nil => simp
  | cons x t ih =>
    rw [List.sum_cons]
    have hx : 0 < x := h x (by simp)
    have ht := ih (fun z hz => h z (by simp [hz]))
    linarith

lemma le_sum_of_pos (L : List ℝ) (x : ℝ) (h : ∀ z ∈ L, 0 < z) (hx : x ∈ L) :
    x ≤ L.sum := by
  induction L with
  | nil => simp at hx
  | cons y t ih =>
    have hpos : ∀ z ∈ t, 0 < z := fun z hz => h z (by simp [hz])
    rw [List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hx'
    · have := sum_nonneg_of_pos t hpos
      linarith
    · have := ih hpos hx'
      have hy : 0 < y := h y (by simp)
      linarith

lemma sum_le_length_mul (L : List ℝ) (z : ℝ) (h : ∀ x ∈ L, x ≤ z) :
    L.sum ≤ L.length * z := by
  induction L with
  | nil => simp
  | cons y t ih =>
    rw [List.sum_cons, List.length_cons]
    have h1 : y ≤ z := h y (by simp)
    have h2 := ih (fun x hx => h x (by simp [hx]))
    push_cast
    linarith

lemma perm_append_two_front (A : List ℝ) (a b : ℝ) (P : List ℝ) :
    (A ++ a :: b :: P).Perm (a :: b :: (A ++ P)) :=
  (List.perm_middle (l₁ := A) (l₂ := b :: P)).trans
    (List.Perm.cons a (List.perm_middle (l₁ := A) (l₂ := P)))

lemma perm_append_swap_two (A : List ℝ) (a b : ℝ) (P : List ℝ) :
    (A ++ a :: b :: P).Perm (b :: a :: (A ++ P)) :=
  (List.perm_middle (l₁ := A) (l₂ := b :: P)).trans
    ((List.Perm.cons a (List.perm_middle (l₁ := A) (l₂ := P))).trans
      (List.Perm.swap a b (A ++ P)).symm)

lemma altSort_singleton (x : ℝ) : altSort [x] = x := by
  unfold altSort
  have h : [x].mergeSort (· ≥ ·) = [x] :=
    List.Perm.eq_of_pairwise' (List.pairwise_mergeSort' _ [x]) (by simp)
      (List.mergeSort_perm [x] _)
  rw [h]
  simp [altAux]

/-- Sum of a nonempty list all of whose entries are `< z` is `< length * z`. -/
lemma sum_lt_length_mul (L : List ℝ) (z : ℝ) (hne : L ≠ []) (h : ∀ x ∈ L, x < z) :
    L.sum < L.length * z := by
  cases L with
  | nil => exact absurd rfl hne
  | cons y t =>
    rw [List.sum_cons, List.length_cons]
    have h1 : y < z := h y (by simp)
    have h2 : t.sum ≤ t.length * z :=
      sum_le_length_mul t z (fun x hx => le_of_lt (h x (by simp [hx])))
    push_cast
    linarith

lemma nat_le_two_pow : ∀ n : ℕ, n ≤ 2 ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := nat_le_two_pow n
    have hp : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    calc n + 1 ≤ 2 ^ n + 1 := by omega
      _ ≤ 2 ^ n + 2 ^ n := by omega
      _ = 2 ^ (n + 1) := by ring

/-- Main induction: the extremal bound for the singleton bins. -/
theorem core : ∀ (m : ℕ), 1 ≤ m → ∀ (c : ℝ), 0 < c → ∀ (P : List ℝ),
    (∀ x ∈ P, 0 < x) → P.length ≤ m → P.sum = c * (2:ℝ)^(m-1) →
    c ≤ altSort (sing m c ++ P) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm c hc P hpos hlen hsum
    rcases Nat.lt_or_ge m 2 with hm1 | hm2
    · -- m = 1
      have hm1' : m = 1 := by omega
      subst hm1'
      have hP : P = [c] := by
        match P with
        | [] =>
          have h0 : (0:ℝ) = c := by simpa using hsum
          linarith
        | [x] => simp at hsum; simp [hsum]
        | _ :: _ :: _ =>
          simp only [List.length_cons] at hlen
          omega
      rw [hP, show sing 1 c = [] by simp [sing], List.nil_append, altSort_singleton]
    · -- m ≥ 2
      -- reduce to the sorted list
      set q : List ℝ := P.mergeSort (· ≥ ·) with hqdef
      have hqperm : q.Perm P := by rw [hqdef]; exact List.mergeSort_perm P _
      have hqsorted : q.Pairwise (· ≥ ·) := by rw [hqdef]; exact List.pairwise_mergeSort' _ P
      have hqlen : q.length ≤ m := by rw [hqperm.length_eq]; exact hlen
      have hqsum : q.sum = c * (2:ℝ)^(m-1) := by rw [hqperm.sum_eq]; exact hsum
      have hqpos : ∀ x ∈ q, 0 < x := fun x hx => hpos x (hqperm.mem_iff.mp hx)
      have hqne : q ≠ [] := by
        intro h
        have h0 : q.sum = 0 := by simp [h]
        rw [hqsum] at h0
        have hp : (0:ℝ) < c * (2:ℝ)^(m-1) := by positivity
        linarith
      obtain ⟨y1, P', hq⟩ : ∃ y1 P', q = y1 :: P' := by
        cases h : q with
        | nil => exact absurd h hqne
        | cons y t => exact ⟨y, t, rfl⟩
      rw [hq] at hqsorted hqlen hqsum hqpos
      have hgoal : altSort (sing m c ++ P) = altSort (sing m c ++ y1 :: P') := by
        rw [← altSort_perm (List.Perm.append_left (sing m c) hqperm), hq]
      rw [hgoal]
      have hy1pos : 0 < y1 := hqpos y1 (by simp)
      have hP'pos : ∀ x ∈ P', 0 < x := fun x hx => hqpos x (by simp [hx])
      have hP'len : P'.length ≤ m - 1 := by
        have h := hqlen; simp at h; omega
      have hP'sum : P'.sum = c * (2:ℝ)^(m-1) - y1 := by
        have h := hqsum; rw [List.sum_cons] at h; linarith
      have hy1max : ∀ z ∈ P', z ≤ y1 := by
        intro z hz
        exact (List.pairwise_cons.mp hqsorted).1 z hz
      have hpow : c * (2:ℝ)^(m-1) = 2 * (c * (2:ℝ)^(m-2)) := by
        rw [show m - 1 = (m - 2) + 1 by omega, pow_succ]; ring
      -- positivity of the singleton part
      have hsing_nonneg : ∀ z ∈ sing m c, 0 ≤ z := fun z hz => le_of_lt (sing_pos hc hz)
      by_cases hcase : y1 ≥ c * (2:ℝ)^(m-2)
      · -- ============ CASE 1 : the largest part is at least the top singleton ============
        have hsing : sing m c = sing (m-1) c ++ [c * (2:ℝ)^(m-2)] := by
          have h1 : 1 ≤ m - 1 := by omega
          have hs := sing_succ c (m-1) h1
          rw [show m - 1 + 1 = m by omega] at hs
          rw [hs, show m - 1 - 1 = m - 2 by omega]
        have hrest_le : ∀ z ∈ sing (m-1) c ++ P', z ≤ c * (2:ℝ)^(m-2) := by
          intro z hz
          rcases List.mem_append.mp hz with hz1 | hz2
          · have h1 := sing_le_top (m := m-1) hc hz1
            rw [show m - 1 - 2 = m - 3 by omega] at h1
            have h3 : (2:ℝ)^(m-3) ≤ (2:ℝ)^(m-2) :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            have h4 := mul_le_mul_of_nonneg_left h3 (le_of_lt hc)
            linarith
          · have hzle : z ≤ P'.sum := le_sum_of_pos P' z hP'pos hz2
            have h5 : P'.sum ≤ c * (2:ℝ)^(m-2) := by rw [hP'sum, hpow]; linarith
            linarith
        have hsplit : altSort (sing m c ++ y1 :: P')
            = y1 - c * (2:ℝ)^(m-2) + altSort (sing (m-1) c ++ P') := by
          rw [hsing]
          have hperm : ((sing (m-1) c ++ [c * (2:ℝ)^(m-2)]) ++ y1 :: P').Perm
              (y1 :: c * (2:ℝ)^(m-2) :: (sing (m-1) c ++ P')) := by
            simpa [List.append_assoc] using
              perm_append_swap_two (sing (m-1) c) (c * (2:ℝ)^(m-2)) y1 P'
          rw [altSort_perm hperm,
            altSort_cons_cons_of_ge y1 (c * (2:ℝ)^(m-2)) _ hcase hrest_le]
        have hrest_nonneg : 0 ≤ altSort (sing (m-1) c ++ P') :=
          altSort_nonneg _ (fun z hz => by
            rcases List.mem_append.mp hz with hz1 | hz2
            · exact le_of_lt (sing_pos hc hz1)
            · exact le_of_lt (hP'pos z hz2))
        rw [hsplit]
        by_cases hd : c ≤ y1 - c * (2:ℝ)^(m-2)
        · linarith
        · -- pad up
          have hP'ne : P' ≠ [] := by
            intro h
            have hsumq : y1 + P'.sum = c * (2:ℝ)^(m-1) := by
              have hh := hqsum; rw [List.sum_cons] at hh; exact hh
            rw [h] at hsumq; simp at hsumq
            have : y1 - c * (2:ℝ)^(m-2) = c * (2:ℝ)^(m-2) := by
              rw [hsumq, hpow]; ring
            have hge : (1:ℝ) ≤ (2:ℝ)^(m-2) := by
              have h0 : (0:ℕ) ≤ m - 2 := by omega
              calc (1:ℝ) = (2:ℝ)^0 := by simp
                _ ≤ (2:ℝ)^(m-2) := pow_le_pow_right₀ (by norm_num) h0
            have : c ≤ c * (2:ℝ)^(m-2) := by
              calc c = c * 1 := by ring
                _ ≤ c * (2:ℝ)^(m-2) := mul_le_mul_of_nonneg_left hge (le_of_lt hc)
            linarith
          obtain ⟨z, rest, hP'⟩ : ∃ z rest, P' = z :: rest := by
            cases h : P' with
            | nil => exact absurd h hP'ne
            | cons z rest => exact ⟨z, rest, rfl⟩
          -- padded list
          have hP''pos : ∀ x ∈ (z + (y1 - c * (2:ℝ)^(m-2))) :: rest, 0 < x := by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · have hz : 0 < z := hP'pos z (by rw [hP']; simp)
              linarith [le_of_lt hc]
            · exact hP'pos x (by rw [hP']; simp [hx'])
          have hP''len : ((z + (y1 - c * (2:ℝ)^(m-2))) :: rest).length ≤ m - 1 := by
            rw [hP'] at hP'len; simpa using hP'len
          have hP''sum : ((z + (y1 - c * (2:ℝ)^(m-2))) :: rest).sum
              = c * (2:ℝ)^((m-1)-1) := by
            have h1 : P'.sum = z + rest.sum := by rw [hP']; simp
            have h2 : z + rest.sum = c * (2:ℝ)^(m-1) - y1 := by rw [← h1]; exact hP'sum
            rw [List.sum_cons, show (m-1)-1 = m-2 by omega]
            have h3 : (2:ℝ)^(m-1) = 2 * (2:ℝ)^(m-2) := by
              rw [show m - 1 = (m - 2) + 1 by omega, pow_succ]; ring
            linarith
          have hIH : c ≤ altSort (sing (m-1) c ++ ((z + (y1 - c * (2:ℝ)^(m-2))) :: rest)) :=
            ih (m-1) (by omega) (by omega) c hc _ hP''pos hP''len hP''sum
          -- Lipschitz
          have hlip : altSort (sing (m-1) c ++ P')
              ≥ altSort (sing (m-1) c ++ ((z + (y1 - c * (2:ℝ)^(m-2))) :: rest))
                - (y1 - c * (2:ℝ)^(m-2)) := by
            have hperm1 : (sing (m-1) c ++ P').Perm
                ((sing (m-1) c ++ rest) ++ [z]) := by
              rw [hP']
              exact (List.perm_middle (l₁ := sing (m-1) c) (a := z) (l₂ := rest)).trans
                (List.perm_append_singleton z (sing (m-1) c ++ rest)).symm
            have hperm2 : (sing (m-1) c ++ ((z + (y1 - c * (2:ℝ)^(m-2))) :: rest)).Perm
                ((sing (m-1) c ++ rest) ++ [(z + (y1 - c * (2:ℝ)^(m-2)))]) := by
              exact (List.perm_middle (l₁ := sing (m-1) c) (a := z + (y1 - c * (2:ℝ)^(m-2))) (l₂ := rest)).trans
                (List.perm_append_singleton (z + (y1 - c * (2:ℝ)^(m-2))) (sing (m-1) c ++ rest)).symm
            rw [altSort_perm hperm1, altSort_perm hperm2]
            have hL : ∀ w ∈ sing (m-1) c ++ rest, 0 ≤ w := by
              intro w hw
              rcases List.mem_append.mp hw with hw1 | hw2
              · exact le_of_lt (sing_pos hc hw1)
              · exact le_of_lt (hP'pos w (by rw [hP']; simp [hw2]))
            have hzpos : 0 ≤ z := le_of_lt (hP'pos z (by rw [hP']; simp))
            have hle := altSort_append_lipschitz (sing (m-1) c ++ rest) hL
              z (z + (y1 - c * (2:ℝ)^(m-2))) hzpos (by linarith [le_of_lt hc])
            rw [abs_le] at hle
            linarith [hle.1]
          linarith
      · -- ============ CASE 2 : all parts are below the top singleton ============
        have hy1a : y1 < c * (2:ℝ)^(m-2) := lt_of_not_ge hcase
        by_cases hm3 : 3 ≤ m
        · -- m ≥ 3
          by_cases hb : y1 < c * (2:ℝ)^(m-3)
          · -- ---- SUBCASE 2b ----
            have hsing2 : sing m c
                = sing (m-2) c ++ [c * (2:ℝ)^(m-3)] ++ [c * (2:ℝ)^(m-2)] := by
              have h1 : 1 ≤ m - 1 := by omega
              have h2 : 1 ≤ m - 2 := by omega
              have hs1 := sing_succ c (m-1) h1
              have hs2 := sing_succ c (m-2) h2
              rw [show m - 1 + 1 = m by omega] at hs1
              rw [show m - 2 + 1 = m - 1 by omega] at hs2
              rw [hs1, hs2, show m - 2 - 1 = m - 3 by omega]
              rw [show m - 1 - 1 = m - 2 by omega]
            have hrest_le_b : ∀ z ∈ sing (m-2) c ++ y1 :: P', z ≤ c * (2:ℝ)^(m-3) := by
              intro z hz
              rcases List.mem_append.mp hz with hz1 | hz2
              · have h1 := sing_le_top (m := m-2) hc hz1
                rw [show m - 2 - 2 = m - 4 by omega] at h1
                have h3 : (2:ℝ)^(m-4) ≤ (2:ℝ)^(m-3) :=
                  pow_le_pow_right₀ (by norm_num) (by omega)
                have h4 := mul_le_mul_of_nonneg_left h3 (le_of_lt hc)
                linarith
              · rcases List.mem_cons.mp hz2 with rfl | hz'
                · linarith
                · have := hy1max z hz'; linarith
            have hsplit2 : altSort (sing m c ++ y1 :: P')
                = c * (2:ℝ)^(m-2) - c * (2:ℝ)^(m-3) + altSort (sing (m-2) c ++ y1 :: P') := by
              rw [hsing2]
              have hperm : ((sing (m-2) c ++ [c * (2:ℝ)^(m-3)] ++ [c * (2:ℝ)^(m-2)]) ++ y1 :: P').Perm
                  (c * (2:ℝ)^(m-2) :: c * (2:ℝ)^(m-3) :: (sing (m-2) c ++ y1 :: P')) := by
                have h1 : (sing (m-2) c ++ c * (2:ℝ)^(m-3) :: c * (2:ℝ)^(m-2) :: (y1 :: P')).Perm
                    (sing (m-2) c ++ c * (2:ℝ)^(m-2) :: c * (2:ℝ)^(m-3) :: (y1 :: P')) :=
                  List.Perm.append_left _ (List.Perm.swap (c * (2:ℝ)^(m-3)) (c * (2:ℝ)^(m-2)) (y1 :: P')).symm
                have h2 := perm_append_two_front (sing (m-2) c) (c * (2:ℝ)^(m-2)) (c * (2:ℝ)^(m-3)) (y1 :: P')
                simpa [List.append_assoc] using h1.trans h2
              rw [altSort_perm hperm,
                altSort_cons_cons_of_ge (c * (2:ℝ)^(m-2)) (c * (2:ℝ)^(m-3)) (sing (m-2) c ++ y1 :: P')
                  (by
                    have h3 : (2:ℝ)^(m-3) ≤ (2:ℝ)^(m-2) :=
                      pow_le_pow_right₀ (by norm_num) (by omega)
                    nlinarith [mul_le_mul_of_nonneg_left h3 (le_of_lt hc)])
                  hrest_le_b]
            have hrest_nonneg : 0 ≤ altSort (sing (m-2) c ++ y1 :: P') :=
              altSort_nonneg _ (fun z hz => by
                rcases List.mem_append.mp hz with hz1 | hz2
                · exact le_of_lt (sing_pos hc hz1)
                · exact le_of_lt (hqpos z hz2))
            have hc_le : c ≤ c * (2:ℝ)^(m-2) - c * (2:ℝ)^(m-3) := by
              have h3 : (1:ℝ) ≤ (2:ℝ)^(m-3) := by
                calc (1:ℝ) = (2:ℝ)^0 := by simp
                  _ ≤ (2:ℝ)^(m-3) := pow_le_pow_right₀ (by norm_num) (by omega)
              have h4 : c * (2:ℝ)^(m-2) - c * (2:ℝ)^(m-3) = c * (2:ℝ)^(m-3) := by
                have h5 : (2:ℝ)^(m-2) = 2 * (2:ℝ)^(m-3) := by
                  rw [show m - 2 = (m - 3) + 1 by omega, pow_succ]; ring
                rw [h5]; ring
              rw [h4]
              calc c = c * 1 := by ring
                _ ≤ c * (2:ℝ)^(m-3) := mul_le_mul_of_nonneg_left h3 (le_of_lt hc)
            rw [hsplit2]; linarith
          · -- ---- SUBCASE 2a : b ≤ y1 < a ----
            have hy1b : y1 ≥ c * (2:ℝ)^(m-3) := le_of_not_gt hb
            have hsing1 : sing m c = sing (m-1) c ++ [c * (2:ℝ)^(m-2)] := by
              have h1 : 1 ≤ m - 1 := by omega
              have hs := sing_succ c (m-1) h1
              rw [show m - 1 + 1 = m by omega] at hs
              rw [hs, show m - 1 - 1 = m - 2 by omega]
            have hrest_le_y1 : ∀ z ∈ sing (m-1) c ++ P', z ≤ y1 := by
              intro z hz
              rcases List.mem_append.mp hz with hz1 | hz2
              · have h1 := sing_le_top (m := m-1) hc hz1
                rw [show m - 1 - 2 = m - 3 by omega] at h1
                linarith
              · exact hy1max z hz2
            have hsplit1 : altSort (sing m c ++ y1 :: P')
                = c * (2:ℝ)^(m-2) - y1 + altSort (sing (m-1) c ++ P') := by
              rw [hsing1]
              have hperm : ((sing (m-1) c ++ [c * (2:ℝ)^(m-2)]) ++ y1 :: P').Perm
                  (c * (2:ℝ)^(m-2) :: y1 :: (sing (m-1) c ++ P')) := by
                simpa [List.append_assoc] using
                  perm_append_two_front (sing (m-1) c) (c * (2:ℝ)^(m-2)) y1 P'
              rw [altSort_perm hperm,
                altSort_cons_cons_of_ge (c * (2:ℝ)^(m-2)) y1 _ (le_of_lt hy1a) hrest_le_y1]
            have hrest_nonneg : 0 ≤ altSort (sing (m-1) c ++ P') :=
              altSort_nonneg _ (fun z hz => by
                rcases List.mem_append.mp hz with hz1 | hz2
                · exact le_of_lt (sing_pos hc hz1)
                · exact le_of_lt (hP'pos z hz2))
            rw [hsplit1]
            by_cases heps : c ≤ c * (2:ℝ)^(m-2) - y1
            · linarith
            · -- pad down
              have hP'ne : P' ≠ [] := by
                intro h
                have hsumq : y1 + P'.sum = c * (2:ℝ)^(m-1) := by
                  have hh := hqsum; rw [List.sum_cons] at hh; exact hh
                rw [h] at hsumq; simp at hsumq
                rw [hsumq, hpow] at heps
                linarith
              obtain ⟨z, rest, hP'⟩ : ∃ z rest, P' = z :: rest := by
                cases h : P' with
                | nil => exact absurd h hP'ne
                | cons z rest => exact ⟨z, rest, rfl⟩
              have hzrest : ∀ w ∈ rest, w ≤ z := by
                intro w hw
                rw [hP'] at hqsorted
                exact (List.pairwise_cons.mp (List.pairwise_cons.mp hqsorted).2).1 w hw
              have hz_gt : c * (2:ℝ)^(m-2) - y1 < z := by
                by_contra hcon
                push_neg at hcon
                -- z ≤ eps
                have hsumP' : P'.sum = c * (2:ℝ)^(m-2) + (c * (2:ℝ)^(m-2) - y1) := by
                  rw [hP'sum, hpow]; ring
                have hzsum : P'.sum = z + rest.sum := by rw [hP']; simp
                have hrestsum : rest.sum ≤ rest.length * z := sum_le_length_mul rest z hzrest
                have hrestlen : rest.length + 1 ≤ m - 1 := by
                  rw [hP'] at hP'len; simpa using hP'len
                have hzpos : 0 < z := hP'pos z (by rw [hP']; simp)
                have hepspos : 0 < c * (2:ℝ)^(m-2) - y1 := by linarith
                have hbound : P'.sum ≤ (c * (2:ℝ)^(m-2) - y1) * (m - 1) := by
                  have h1 : z + rest.sum ≤ z + rest.length * z := by linarith
                  have h2 : z + rest.length * z = ((rest.length : ℝ) + 1) * z := by ring
                  have h3 : ((rest.length : ℝ) + 1) * z ≤ ((rest.length : ℝ) + 1) * (c * (2:ℝ)^(m-2) - y1) :=
                    mul_le_mul_of_nonneg_left hcon (by positivity)
                  have h4 : ((rest.length : ℝ) + 1) ≤ ((m : ℝ) - 1) := by
                    have h4' : (rest.length + 1 : ℕ) ≤ m - 1 := hrestlen
                    have h4'' : ((rest.length + 1 : ℕ) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast h4'
                    have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
                      have h : 1 ≤ m := by omega
                      rw [Nat.cast_sub h]; norm_num
                    rw [hm1] at h4''
                    push_cast at h4''
                    linarith
                  have h5 : ((rest.length : ℝ) + 1) * (c * (2:ℝ)^(m-2) - y1) ≤ ((m : ℝ) - 1) * (c * (2:ℝ)^(m-2) - y1) :=
                    mul_le_mul_of_nonneg_right h4 (le_of_lt hepspos)
                  have h6 : ((m : ℝ) - 1) * (c * (2:ℝ)^(m-2) - y1)
                      = (c * (2:ℝ)^(m-2) - y1) * ((m : ℝ) - 1) := by ring
                  calc P'.sum = z + rest.sum := hzsum
                    _ ≤ ((rest.length : ℝ) + 1) * z := by linarith
                    _ ≤ ((rest.length : ℝ) + 1) * (c * (2:ℝ)^(m-2) - y1) := h3
                    _ ≤ ((m : ℝ) - 1) * (c * (2:ℝ)^(m-2) - y1) := h5
                    _ = (c * (2:ℝ)^(m-2) - y1) * ((m : ℝ) - 1) := h6
                -- a + eps ≤ eps*(m-1)  =>  a ≤ eps*(m-2) < c*(m-2) ≤ a
                have hae : c * (2:ℝ)^(m-2) + (c * (2:ℝ)^(m-2) - y1) ≤ (c * (2:ℝ)^(m-2) - y1) * ((m : ℝ) - 1) := by
                  rw [← hsumP']; exact hbound
                have ha_lt : c * (2:ℝ)^(m-2) ≤ (c * (2:ℝ)^(m-2) - y1) * ((m : ℝ) - 2) := by
                  have h6 : (c * (2:ℝ)^(m-2) - y1) * ((m : ℝ) - 1)
                      = (c * (2:ℝ)^(m-2) - y1) * ((m : ℝ) - 2) + (c * (2:ℝ)^(m-2) - y1) := by ring
                  rw [h6] at hae; linarith
                have h7 : (c * (2:ℝ)^(m-2) - y1) * ((m : ℝ) - 2) < c * ((m : ℝ) - 2) := by
                  have : (0:ℝ) < (m : ℝ) - 2 := by
                    have : (2:ℕ) < m := by omega
                    have : (2:ℝ) < (m : ℝ) := by exact_mod_cast this
                    linarith
                  nlinarith [heps]
                have h8 : c * ((m : ℝ) - 2) ≤ c * (2:ℝ)^(m-2) := by
                  have hm2 : ((m : ℝ) - 2) ≤ (2:ℝ)^(m-2) := by
                    have h9 : (m - 2 : ℕ) ≤ 2^(m-2) := nat_le_two_pow (m-2)
                    have h10 : ((m - 2 : ℕ) : ℝ) ≤ (2:ℝ)^(m-2) := by exact_mod_cast h9
                    have hm1 : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by
                      have h : 2 ≤ m := by omega
                      rw [Nat.cast_sub h]; norm_num
                    rwa [hm1] at h10
                  exact mul_le_mul_of_nonneg_left hm2 (le_of_lt hc)
                linarith
              -- the padded-down list
              have hP''pos : ∀ x ∈ (z - (c * (2:ℝ)^(m-2) - y1)) :: rest, 0 < x := by
                intro x hx
                rcases List.mem_cons.mp hx with rfl | hx'
                · linarith [hz_gt]
                · exact hP'pos x (by rw [hP']; simp [hx'])
              have hP''len : ((z - (c * (2:ℝ)^(m-2) - y1)) :: rest).length ≤ m - 1 := by
                rw [hP'] at hP'len; simpa using hP'len
              have hP''sum : ((z - (c * (2:ℝ)^(m-2) - y1)) :: rest).sum
                  = c * (2:ℝ)^((m-1)-1) := by
                have h1 : P'.sum = z + rest.sum := by rw [hP']; simp
                have h2 : z + rest.sum = c * (2:ℝ)^(m-2) + (c * (2:ℝ)^(m-2) - y1) := by
                  rw [hP'sum, hpow] at *; linarith
                rw [List.sum_cons, show (m-1)-1 = m-2 by omega]
                linarith
              have hIH : c ≤ altSort (sing (m-1) c ++ ((z - (c * (2:ℝ)^(m-2) - y1)) :: rest)) :=
                ih (m-1) (by omega) (by omega) c hc _ hP''pos hP''len hP''sum
              have hlip : altSort (sing (m-1) c ++ P')
                  ≥ altSort (sing (m-1) c ++ ((z - (c * (2:ℝ)^(m-2) - y1)) :: rest))
                    - (c * (2:ℝ)^(m-2) - y1) := by
                have hperm1 : (sing (m-1) c ++ P').Perm
                    ((sing (m-1) c ++ rest) ++ [z]) := by
                  rw [hP']
                  exact (List.perm_middle (l₁ := sing (m-1) c) (a := z) (l₂ := rest)).trans
                    (List.perm_append_singleton z (sing (m-1) c ++ rest)).symm
                have hperm2 : (sing (m-1) c ++ ((z - (c * (2:ℝ)^(m-2) - y1)) :: rest)).Perm
                    ((sing (m-1) c ++ rest) ++ [(z - (c * (2:ℝ)^(m-2) - y1))]) := by
                  exact (List.perm_middle (l₁ := sing (m-1) c) (a := z - (c * (2:ℝ)^(m-2) - y1)) (l₂ := rest)).trans
                    (List.perm_append_singleton (z - (c * (2:ℝ)^(m-2) - y1)) (sing (m-1) c ++ rest)).symm
                rw [altSort_perm hperm1, altSort_perm hperm2]
                have hL : ∀ w ∈ sing (m-1) c ++ rest, 0 ≤ w := by
                  intro w hw
                  rcases List.mem_append.mp hw with hw1 | hw2
                  · exact le_of_lt (sing_pos hc hw1)
                  · exact le_of_lt (hP'pos w (by rw [hP']; simp [hw2]))
                have hle := altSort_append_lipschitz (sing (m-1) c ++ rest) hL
                  (z - (c * (2:ℝ)^(m-2) - y1)) z (by linarith [hz_gt]) (by linarith)
                rw [abs_le] at hle
                linarith [hle.2]
              linarith
        · -- m = 2 : impossible
          have hm2' : m = 2 := by omega
          subst hm2'
          have hcle : y1 < c := by simpa using hy1a
          have hsumq : y1 + P'.sum = c * (2:ℝ)^(1:ℕ) := by
            have hh := hqsum; rw [List.sum_cons] at hh; simpa using hh
          have hlen2 : P'.length ≤ 1 := by simpa using hP'len
          match P' with
          | [] =>
            simp at hsumq
            have h2c : c * (2:ℝ)^(1:ℕ) = 2 * c := by ring
            linarith
          | [w] =>
            have hw : 0 < w := hP'pos w (by simp)
            have hwle : w ≤ y1 := hy1max w (by simp)
            simp at hsumq
            have h2c : c * (2:ℝ)^(1:ℕ) = 2 * c := by ring
            linarith
          | _ :: _ :: _ =>
            simp at hlen2

/-! ## Connecting `firstPlayerShare` with the alternating sum -/

/-- Sum of the entries at even (0-indexed) positions. -/
def evenSumAux : List ℝ → ℝ
  | [] => 0
  | [x] => x
  | x :: y :: t => x + evenSumAux t

/-- Sum of the entries at odd (0-indexed) positions. -/
def oddSumAux (L : List ℝ) : ℝ := evenSumAux L.tail

lemma evenSumAux_cons (x : ℝ) (t : List ℝ) : evenSumAux (x :: t) = x + oddSumAux t := by
  cases t with
  | nil => simp [evenSumAux, oddSumAux]
  | cons y t =>
    cases t with
    | nil => simp [evenSumAux, oddSumAux]
    | cons z t => rfl

lemma oddSumAux_cons (x : ℝ) (t : List ℝ) : oddSumAux (x :: t) = evenSumAux t := rfl

lemma evenSumAux_nil : evenSumAux [] = 0 := rfl

lemma oddSumAux_nil : oddSumAux [] = 0 := rfl

lemma evenSumAux_add_oddSumAux : ∀ L : List ℝ, evenSumAux L + oddSumAux L = L.sum
  | [] => by rw [evenSumAux_nil, oddSumAux_nil, List.sum_nil]; ring
  | x :: t => by
    rw [evenSumAux_cons, oddSumAux_cons, List.sum_cons]
    have ih := evenSumAux_add_oddSumAux t
    have he : x + oddSumAux t + evenSumAux t = x + (evenSumAux t + oddSumAux t) := by ring
    rw [he, ih]

lemma altAux_eq_sub : ∀ L : List ℝ, altAux L = evenSumAux L - oddSumAux L
  | [] => by simp [altAux, evenSumAux_nil, oddSumAux_nil]
  | x :: t => by
    rw [altAux_cons, evenSumAux_cons, oddSumAux_cons, altAux_eq_sub t]
    ring

/-- The sum of the entries at even positions of `S` starting the index at `n`. -/
lemma zipIdx_filter_sum (S : List ℝ) (n : ℕ) :
    (((S.zipIdx n).filter (fun p => p.2 % 2 = 0)).map (fun p => p.1)).sum
      = if n % 2 = 0 then evenSumAux S else oddSumAux S := by
  induction S generalizing n with
  | nil =>
    rw [List.zipIdx_nil, List.filter_nil, List.map_nil, List.sum_nil]
    split_ifs <;> simp [evenSumAux_nil, oddSumAux_nil]
  | cons x t ih =>
    rw [List.zipIdx_cons]
    by_cases hn : n % 2 = 0
    · have hn1 : (n + 1) % 2 ≠ 0 := by omega
      simp [List.filter_cons, hn, hn1, ih (n+1), evenSumAux_cons]
    · have hn1 : (n + 1) % 2 = 0 := by omega
      simp [List.filter_cons, hn, hn1, ih (n+1), oddSumAux_cons]

lemma firstPlayerShare_eq (L : List ℝ) :
    LiuBangXiangYu.firstPlayerShare L = (L.sum + altSort L) / 2 := by
  have h := zipIdx_filter_sum (L.mergeSort (· ≥ ·)) 0
  simp only [Nat.zero_mod, if_true] at h
  have h4 : LiuBangXiangYu.firstPlayerShare L = evenSumAux (L.mergeSort (· ≥ ·)) := by
    unfold LiuBangXiangYu.firstPlayerShare
    exact h
  have h1 := evenSumAux_add_oddSumAux (L.mergeSort (· ≥ ·))
  have h2 := altAux_eq_sub (L.mergeSort (· ≥ ·))
  have h3 : (L.mergeSort (· ≥ ·)).sum = L.sum := (List.mergeSort_perm L _).sum_eq
  rw [h4]
  unfold altSort
  linarith

/-! ## The sum of the singleton list -/

lemma sum_sing : ∀ (m : ℕ) (c : ℝ), 1 ≤ m → (sing m c).sum = c * ((2:ℝ)^(m-1) - 1)
  | 0, _, h => by omega
  | 1, c, _ => by simp [sing]
  | m + 2, c, _ => by
    have h1 : 1 ≤ m + 1 := by omega
    rw [show m + 2 = (m + 1) + 1 by ring]
    rw [sing_succ c (m+1) h1]
    rw [List.sum_append, List.sum_singleton, sum_sing (m+1) c h1]
    have h2 : (m + 1) - 1 = m := by omega
    have h3 : (m + 2) - 1 = m + 1 := by omega
    rw [h2, h3]
    have h4 : (2:ℝ)^(m+1) = 2 * (2:ℝ)^m := by rw [pow_succ]; ring
    rw [h4]; ring

/-! ## The flattening of the lists of `G` -/

lemma ofFn_flatten_sing : ∀ (m : ℕ), 1 ≤ m → ∀ (c : ℝ) (G : Fin m → List ℝ) (last : Fin m),
    (last : ℕ) = m - 1 →
    (∀ j : Fin m, (j:ℕ) < m - 1 → G j = [((2:ℝ)^(j:ℕ)) * c]) →
    (List.ofFn G).flatten = sing m c ++ G last := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm c G last hlast hsingle
    rcases Nat.lt_or_ge m 2 with hm1 | hm2
    · -- m = 1
      have hm1' : m = 1 := by omega
      subst hm1'
      have h0 : (List.ofFn G).flatten = G (Fin.last 0) := by
        rw [List.ofFn_succ']
        simp [List.concat_eq_append]
      rw [h0, show sing 1 c = [] by simp [sing], List.nil_append]
      congr 1
      apply Fin.ext
      simpa using hlast
    · -- m ≥ 2
      obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
      have hlast' : (last : ℕ) = n + 1 := by simpa using hlast
      have hlastfin : last = Fin.last (n+1) := by
        apply Fin.ext
        rw [hlast']
        simp
      let G' : Fin (n+1) → List ℝ := fun i => G (Fin.castSucc i)
      have hG' : ∀ i : Fin (n+1), (i:ℕ) < (n+1) - 1 → G' i = [((2:ℝ)^(i:ℕ)) * c] := by
        intro i hi
        have hi' : ((Fin.castSucc i : Fin (n+2)) : ℕ) < (n+2) - 1 := by
          simp [Fin.val_castSucc]; omega
        exact hsingle (Fin.castSucc i) hi'
      have hih := ih (n+1) (by omega) (by omega) c G' ⟨(n+1)-1, by omega⟩ rfl hG'
      have hsucc : List.ofFn G = (List.ofFn G').concat (G (Fin.last (n+1))) := by
        rw [List.ofFn_succ']
      rw [hsucc]
      simp only [List.concat_eq_append, List.flatten_append, List.flatten_singleton]
      rw [hih]
      have hGl : G' ⟨(n+1)-1, by omega⟩ = G ⟨n, by omega⟩ := rfl
      rw [hGl]
      have hsingle2 : G ⟨n, by omega⟩ = [c * (2:ℝ)^n] := by
        have h := hsingle ⟨n, by omega⟩ (by simp)
        simpa [mul_comm] using h
      rw [hsingle2]
      have hsing : sing (n+2) c = sing (n+1) c ++ [c * (2:ℝ)^n] := by
        have h1 : 1 ≤ n + 1 := by omega
        have hs := sing_succ c (n+1) h1
        rwa [show n + 1 + 1 = n + 2 by ring, show n + 1 - 1 = n by omega] at hs
      rw [hsing]
      simp only [List.append_assoc]
      congr 1
      rw [hlastfin]

end Submission.Obl.geom_core_top

open Submission.Obl.geom_core_top

/-- The frozen obligation. -/
theorem Submission.geom_core_top : ∀ (m : ℕ), 0 < m → ∀ (G : Fin m → List ℝ),
    (∀ (j : Fin m), (G j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ m - 1)) →
    (∀ (j : Fin m) (x : ℝ), x ∈ G j → 0 < x) →
    (List.ofFn G).flatten.length ≤ 2 * m - 1 →
    (∀ (j : Fin m), (j : ℕ) < m - 1 → (G j).length = 1) →
    (2 : ℝ) ^ (m - 1) / ((2 : ℝ) ^ m - 1) ≤
      LiuBangXiangYu.firstPlayerShare (List.ofFn G).flatten := by
  intro m hm G hsum hpos hlen hsingle
  have hDpos : (0:ℝ) < (2:ℝ)^m - 1 := by
    have h2 : (2:ℝ) ≤ (2:ℝ)^m := by
      calc (2:ℝ) = (2:ℝ)^1 := by simp
        _ ≤ (2:ℝ)^m := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  set c : ℝ := 1 / ((2:ℝ)^m - 1) with hcdef
  have hc : 0 < c := by rw [hcdef]; positivity
  have hlt : m - 1 < m := by omega
  -- the values of the singleton bins
  have hsingle' : ∀ (j : Fin m), (j:ℕ) < m - 1 → G j = [((2:ℝ)^(j:ℕ)) * c] := by
    intro j hj
    have hlen1 : (G j).length = 1 := hsingle j hj
    have hs : (G j).sum = ((2:ℝ)^(j:ℕ)) / ((2:ℝ)^m - 1) := hsum j
    have hs' : (G j).sum = ((2:ℝ)^(j:ℕ)) * c := by
      rw [hs, hcdef]; ring
    have hone : G j = [(G j).sum] := by
      obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hlen1
      rw [hx]
      show [x] = [(x :: []).sum]
      rw [List.sum_cons, List.sum_nil, add_zero]
    rw [hone, hs']
  -- flattening
  have hflat : (List.ofFn G).flatten = sing m c ++ G ⟨m-1, hlt⟩ :=
    ofFn_flatten_sing m hm c G ⟨m-1, hlt⟩ rfl hsingle'
  set P : List ℝ := G ⟨m-1, hlt⟩ with hPdef
  have hPpos : ∀ x ∈ P, 0 < x := fun x hx => hpos _ x hx
  have hPsum : P.sum = c * (2:ℝ)^(m-1) := by
    have hs := hsum ⟨m-1, hlt⟩
    rw [hPdef]
    show (G ⟨m-1, hlt⟩).sum = c * (2:ℝ)^(m-1)
    rw [hs, hcdef]
    ring
  have hPlen : P.length ≤ m := by
    have hlen' := hlen
    rw [hflat] at hlen'
    have hsinglen : (sing m c).length = m - 1 := by simp [sing]
    rw [List.length_append, hsinglen] at hlen'
    omega
  -- the core estimate
  have hcore : c ≤ altSort (sing m c ++ P) := core m hm c hc P hPpos hPlen hPsum
  have halt : altSort ((List.ofFn G).flatten) = altSort (sing m c ++ P) := by
    rw [hflat]
  -- the total length of the flattening is one
  have h2m : (2:ℝ)^m = 2 * (2:ℝ)^(m-1) := by
    conv_lhs => rw [show m = (m-1)+1 by omega]
    rw [pow_succ]
    ring
  have hsumflat : ((List.ofFn G).flatten).sum = 1 := by
    rw [hflat, List.sum_append, sum_sing m c hm, hPsum]
    rw [hcdef]
    have hD : (2:ℝ)^m - 1 ≠ 0 := ne_of_gt hDpos
    field_simp
    nlinarith [h2m]
  -- conclude
  rw [firstPlayerShare_eq, halt, hsumflat]
  have hDne : (2:ℝ)^m - 1 ≠ 0 := ne_of_gt hDpos
  have htarget : (2:ℝ)^(m-1) / ((2:ℝ)^m - 1) = (1 + c) / 2 := by
    rw [hcdef]
    field_simp
    nlinarith [h2m]
  rw [htarget]
  linarith
