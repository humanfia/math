import Mathlib

open Finset BigOperators

def modInv (p : ℕ) (k : ℕ) : ℕ := ZMod.val ((k : ZMod p)⁻¹)

def descentCount (p : ℕ) : ℕ :=
  #{k ∈ Finset.Icc 1 (p - 2) | modInv p (k + 1) < modInv p k}

lemma putnam_2025_b5_modInv_cast (p k : ℕ) [NeZero p] :
    (modInv p k : ZMod p) = (k : ZMod p)⁻¹ := by
  rw [modInv, ZMod.natCast_zmod_val]

lemma putnam_2025_b5_zmod_nat_ne_zero_of_pos_lt {p n : ℕ} (hn0 : 0 < n)
    (hnp : n < p) :
    (n : ZMod p) ≠ 0 := by
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  exact Nat.not_dvd_of_pos_of_lt hn0 hnp h

lemma putnam_2025_b5_nat_eq_of_zmod_eq_of_lt {p a b : ℕ} (ha : a < p) (hb : b < p)
    (h : (a : ZMod p) = (b : ZMod p)) :
    a = b := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using h

lemma putnam_2025_b5_zmod_pred_eq_neg_one (p : ℕ) [Fact p.Prime] :
    ((p - 1 : ℕ) : ZMod p) = -1 := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hsum : (((p - 1) + 1 : ℕ) : ZMod p) = 0 := by
    rw [Nat.sub_add_cancel hp0]
    simp
  have hsum' : ((p - 1 : ℕ) : ZMod p) + 1 = 0 := by
    simpa [Nat.cast_add] using hsum
  exact (neg_eq_of_add_eq_zero_left hsum').symm

lemma putnam_2025_b5_modInv_mul_eq_one {p n : ℕ} [Fact p.Prime] (hn0 : 0 < n)
    (hnp : n < p) :
    (n : ZMod p) * (modInv p n : ZMod p) = 1 := by
  rw [putnam_2025_b5_modInv_cast]
  exact mul_inv_cancel₀ (putnam_2025_b5_zmod_nat_ne_zero_of_pos_lt hn0 hnp)

lemma putnam_2025_b5_modInv_lt (p n : ℕ) [Fact p.Prime] :
    modInv p n < p :=
  ZMod.val_lt _

lemma putnam_2025_b5_modInv_pos {p n : ℕ} [Fact p.Prime] (hn0 : 0 < n)
    (hnp : n < p) :
    0 < modInv p n := by
  by_contra h
  have hzero : modInv p n = 0 := Nat.eq_zero_of_not_pos h
  have hmul := putnam_2025_b5_modInv_mul_eq_one (p := p) hn0 hnp
  have hbad : (1 : ZMod p) = 0 := by
    calc
      (1 : ZMod p) = (n : ZMod p) * (modInv p n : ZMod p) := hmul.symm
      _ = 0 := by simp [hzero]
  exact one_ne_zero hbad

lemma putnam_2025_b5_modInv_ne_pred {p n : ℕ} [Fact p.Prime] (hn0 : 0 < n)
    (hnp : n < p) (hnp1 : n + 1 < p) :
    modInv p n ≠ p - 1 := by
  intro h
  have hmul := putnam_2025_b5_modInv_mul_eq_one (p := p) hn0 hnp
  rw [h, putnam_2025_b5_zmod_pred_eq_neg_one p] at hmul
  have hneg : -((n : ZMod p)) = 1 := by
    simpa using hmul
  have hzero : ((n + 1 : ℕ) : ZMod p) = 0 := by
    have hz : (n : ZMod p) + 1 = 0 := by
      rw [← hneg]
      simp
    simpa [Nat.cast_add] using hz
  rw [ZMod.natCast_eq_zero_iff] at hzero
  exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos n) hnp1 hzero

lemma putnam_2025_b5_modInv_mem_Icc {p n : ℕ} [Fact p.Prime] (hn0 : 0 < n)
    (hnp : n < p) (hnp1 : n + 1 < p) :
    modInv p n ∈ Finset.Icc 1 (p - 2) := by
  rw [Finset.mem_Icc]
  constructor
  · exact putnam_2025_b5_modInv_pos (p := p) hn0 hnp
  · have hlt := putnam_2025_b5_modInv_lt p n
    have hne := putnam_2025_b5_modInv_ne_pred (p := p) hn0 hnp hnp1
    omega

lemma putnam_2025_b5_modInv_eq_of_mul_eq_one {p a b : ℕ} [Fact p.Prime]
    (hb : b < p) (h : (a : ZMod p) * (b : ZMod p) = 1) :
    modInv p a = b := by
  have hcast : (modInv p a : ZMod p) = (b : ZMod p) := by
    rw [putnam_2025_b5_modInv_cast]
    exact inv_eq_of_mul_eq_one_right h
  exact putnam_2025_b5_nat_eq_of_zmod_eq_of_lt
    (putnam_2025_b5_modInv_lt p a) hb hcast

lemma putnam_2025_b5_modInv_modInv {p n : ℕ} [Fact p.Prime] (hn0 : 0 < n)
    (hnp : n < p) :
    modInv p (modInv p n) = n := by
  have hm_lt := putnam_2025_b5_modInv_lt p n
  have hmul : (modInv p n : ZMod p) * (n : ZMod p) = 1 := by
    simpa [mul_comm] using putnam_2025_b5_modInv_mul_eq_one (p := p) hn0 hnp
  exact putnam_2025_b5_modInv_eq_of_mul_eq_one (p := p) (a := modInv p n) (b := n) hnp hmul

lemma putnam_2025_b5_modInv_step {p k : ℕ} [Fact p.Prime] (hk0 : 0 < k)
    (hk1 : k + 1 < p) :
    (modInv p (k + 1) : ZMod p) * ((modInv p k : ZMod p) + 1) =
      (modInv p k : ZMod p) := by
  have hklt : k < p := Nat.lt_trans (Nat.lt_succ_self k) hk1
  have hk_ne : (k : ZMod p) ≠ 0 :=
    putnam_2025_b5_zmod_nat_ne_zero_of_pos_lt hk0 hklt
  have hks_ne : ((k + 1 : ℕ) : ZMod p) ≠ 0 :=
    putnam_2025_b5_zmod_nat_ne_zero_of_pos_lt (Nat.succ_pos k) hk1
  rw [putnam_2025_b5_modInv_cast, putnam_2025_b5_modInv_cast]
  field_simp [hk_ne, hks_ne]
  simp [Nat.cast_add, Nat.cast_one, add_comm]

lemma putnam_2025_b5_quadratic_roots_card_le_two (p r : ℕ) [Fact p.Prime] :
    ((Finset.univ : Finset (ZMod p)).filter
      (fun x => x ^ 2 + (r : ZMod p) * x + (r : ZMod p) = 0)).card ≤ 2 := by
  let P : Polynomial (ZMod p) :=
    Polynomial.X ^ 2 + Polynomial.C (r : ZMod p) * Polynomial.X +
    Polynomial.C (r : ZMod p)
  have hPne : P ≠ 0 := by
    intro h
    have := congrArg (fun Q : Polynomial (ZMod p) => Q.coeff 2) h
    simp [P] at this
  have hsubset :
      ((Finset.univ : Finset (ZMod p)).filter
        (fun x => x ^ 2 + (r : ZMod p) * x + (r : ZMod p) = 0)) ⊆
        P.roots.toFinset := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
    simpa [P, pow_two, mul_assoc, add_assoc, add_comm, add_left_comm, mul_comm,
      mul_left_comm] using hx.2
  have hdeg : P.natDegree ≤ 2 := by
    dsimp [P]
    apply le_trans (Polynomial.natDegree_add_le _ _)
    rw [Nat.max_le]
    constructor
    · apply le_trans (Polynomial.natDegree_add_le _ _)
      rw [Nat.max_le]
      constructor
      · simp
      · apply le_trans Polynomial.natDegree_mul_le
        simp
    · simp
  exact (Finset.card_le_card hsubset).trans
    ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hdeg))

lemma putnam_2025_b5_small_step_card_le_two {p r : ℕ} [Fact p.Prime] :
    ((Finset.Icc 1 (p - 2)).filter
      (fun k => modInv p (k + 1) = modInv p k + r)).card ≤ 2 := by
  let roots := (Finset.univ : Finset (ZMod p)).filter
    (fun x => x ^ 2 + (r : ZMod p) * x + (r : ZMod p) = 0)
  have hrootcard : roots.card ≤ 2 := putnam_2025_b5_quadratic_roots_card_le_two p r
  refine (Finset.card_le_card_of_injOn (fun k => (modInv p k : ZMod p)) ?maps ?inj).trans
    hrootcard
  · intro k hk
    change k ∈ ((Finset.Icc 1 (p - 2)).filter
      (fun k => modInv p (k + 1) = modInv p k + r)) at hk
    change (modInv p k : ZMod p) ∈ roots
    rw [Finset.mem_filter] at hk
    have hkbase := hk.1
    rw [Finset.mem_Icc] at hkbase
    have hk0 : 0 < k := by omega
    have hk1 : k + 1 < p := by omega
    have hstep := putnam_2025_b5_modInv_step (p := p) hk0 hk1
    have hy : (modInv p (k + 1) : ZMod p) =
        (modInv p k : ZMod p) + (r : ZMod p) := by
      rw [hk.2]
      simp [Nat.cast_add]
    rw [Finset.mem_filter]
    constructor
    · simp
    · calc
        (modInv p k : ZMod p) ^ 2 + (r : ZMod p) * (modInv p k : ZMod p) +
            (r : ZMod p) =
          ((modInv p k : ZMod p) + (r : ZMod p)) *
              ((modInv p k : ZMod p) + 1) - (modInv p k : ZMod p) := by ring
        _ = 0 := by rw [← hy, hstep, sub_self]
  · intro a ha b hb h
    change a ∈ ((Finset.Icc 1 (p - 2)).filter
      (fun k => modInv p (k + 1) = modInv p k + r)) at ha
    change b ∈ ((Finset.Icc 1 (p - 2)).filter
      (fun k => modInv p (k + 1) = modInv p k + r)) at hb
    rw [Finset.mem_filter] at ha hb
    rw [Finset.mem_Icc] at ha hb
    have ha0 : 0 < a := by omega
    have hb0 : 0 < b := by omega
    have halt : a < p := by omega
    have hblt : b < p := by omega
    have hnat : modInv p a = modInv p b :=
      putnam_2025_b5_nat_eq_of_zmod_eq_of_lt
        (putnam_2025_b5_modInv_lt p a) (putnam_2025_b5_modInv_lt p b) h
    calc
      a = modInv p (modInv p a) := (putnam_2025_b5_modInv_modInv (p := p) ha0 halt).symm
      _ = modInv p (modInv p b) := by rw [hnat]
      _ = b := putnam_2025_b5_modInv_modInv (p := p) hb0 hblt

lemma putnam_2025_b5_big_ascent_maps_to_descent {p k : ℕ} [Fact p.Prime]
    (hk : k ∈ Finset.Icc 1 (p - 2))
    (hbig : modInv p k + 4 < modInv p (k + 1)) :
    let k' := modInv p (modInv p (k + 1) - 2)
    k' ∈ Finset.Icc 1 (p - 2) ∧ modInv p (k' + 1) < modInv p k' := by
  rw [Finset.mem_Icc] at hk
  have hk0 : 0 < k := by omega
  have hk1 : k + 1 < p := by omega
  have hstep := putnam_2025_b5_modInv_step (p := p) hk0 hk1
  let x := modInv p k
  let y := modInv p (k + 1)
  let x' := y - 2
  let z := x + 2
  have hxpos : 0 < x := putnam_2025_b5_modInv_pos (p := p) hk0 (by omega)
  have hylt : y < p := putnam_2025_b5_modInv_lt p (k + 1)
  have hy2 : 2 ≤ y := by omega
  have hx'pos : 0 < x' := by omega
  have hx'lt : x' < p := by omega
  have hx'1lt : x' + 1 < p := by omega
  have hzlt : z < p := by omega
  have hk'mem : modInv p x' ∈ Finset.Icc 1 (p - 2) :=
    putnam_2025_b5_modInv_mem_Icc (p := p) hx'pos hx'lt hx'1lt
  have hk'0 : 0 < modInv p x' := by
    rw [Finset.mem_Icc] at hk'mem
    omega
  have hk'1lt : modInv p x' + 1 < p := by
    rw [Finset.mem_Icc] at hk'mem
    omega
  have hswap : (z : ZMod p) * ((x' + 1 : ℕ) : ZMod p) = (x' : ZMod p) := by
    have hswap' :
        ((x : ZMod p) + 2) * ((y : ZMod p) - 1) = (y : ZMod p) - 2 := by
      linear_combination hstep
    have hy1 : 1 ≤ y := by omega
    have hx'1 : x' + 1 = y - 1 := by omega
    rw [hx'1]
    simpa [x', z, Nat.cast_add, Nat.cast_sub hy2, Nat.cast_sub hy1, Nat.cast_one,
      Nat.cast_ofNat] using hswap'
  have hx'ne : (x' : ZMod p) ≠ 0 :=
    putnam_2025_b5_zmod_nat_ne_zero_of_pos_lt hx'pos hx'lt
  have hprod : ((modInv p x' + 1 : ℕ) : ZMod p) * (z : ZMod p) = 1 := by
    have hswap_comm : ((x' : ZMod p) + 1) * (z : ZMod p) = (x' : ZMod p) := by
      simpa [Nat.cast_add, Nat.cast_one, add_comm, mul_comm] using hswap
    have hcore :
        (((x' : ZMod p)⁻¹ + 1) * (z : ZMod p)) = 1 := by
      field_simp [hx'ne]
      linear_combination hswap_comm
    simpa [Nat.cast_add, Nat.cast_one, putnam_2025_b5_modInv_cast] using hcore
  have hnext : modInv p (modInv p x' + 1) = z :=
    putnam_2025_b5_modInv_eq_of_mul_eq_one (p := p) (a := modInv p x' + 1) (b := z)
      hzlt hprod
  have hself : modInv p (modInv p x') = x' :=
    putnam_2025_b5_modInv_modInv (p := p) hx'pos hx'lt
  dsimp
  constructor
  · exact hk'mem
  · rw [hnext, hself]
    omega

/--
Let $p$ be a prime number greater than 3. For each $k \in \{1, \ldots, p-1\}$,
let $I(k) \in \{1, 2, \ldots, p-1\}$ be such that $k \cdot I(k) \equiv 1 \pmod{p}$.
Prove that the number of integers $k \in \{1, \ldots, p-2\}$ such that
$I(k+1) < I(k)$ is greater than $p/4 - 1$.
-/
theorem putnam_2025_b5
    (p : ℕ)
    (hp_prime : p.Prime)
    (hp_gt : 3 < p) :
    (p : ℚ) / 4 - 1 < descentCount p := by
  classical
  haveI : Fact p.Prime := ⟨hp_prime⟩
  by_cases hp17 : 17 ≤ p
  · let base := Finset.Icc 1 (p - 2)
    let D := base.filter fun k => modInv p (k + 1) < modInv p k
    let S := base.filter fun k =>
      modInv p k < modInv p (k + 1) ∧ modInv p (k + 1) < modInv p k + 5
    let B := base.filter fun k => modInv p k + 4 < modInv p (k + 1)
    have hB_le_D : B.card ≤ D.card := by
      refine Finset.card_le_card_of_injOn
        (fun k => modInv p (modInv p (k + 1) - 2)) ?maps ?inj
      · intro k hk
        change k ∈ B at hk
        change modInv p (modInv p (k + 1) - 2) ∈ D
        rw [Finset.mem_filter] at hk
        have hmap := putnam_2025_b5_big_ascent_maps_to_descent (p := p) hk.1 hk.2
        simpa [D, base] using hmap
      · intro a ha b hb h
        change a ∈ B at ha
        change b ∈ B at hb
        rw [Finset.mem_filter] at ha hb
        have hmapa := putnam_2025_b5_big_ascent_maps_to_descent (p := p) ha.1 ha.2
        have hmapb := putnam_2025_b5_big_ascent_maps_to_descent (p := p) hb.1 hb.2
        rw [Finset.mem_Icc] at ha hb
        have ha0 : 0 < a := by omega
        have hb0 : 0 < b := by omega
        have halt : a < p := by omega
        have hblt : b < p := by omega
        have hnext : modInv p (a + 1) = modInv p (b + 1) := by
          have hza : modInv p (modInv p (modInv p (a + 1) - 2)) =
              modInv p (a + 1) - 2 := by
            have hy2 : 2 ≤ modInv p (a + 1) := by
              have hxpos : 0 < modInv p a :=
                putnam_2025_b5_modInv_pos (p := p) ha0 halt
              omega
            exact putnam_2025_b5_modInv_modInv (p := p) (by omega)
              (by have := putnam_2025_b5_modInv_lt p (a + 1); omega)
          have hzb : modInv p (modInv p (modInv p (b + 1) - 2)) =
              modInv p (b + 1) - 2 := by
            have hy2 : 2 ≤ modInv p (b + 1) := by
              have hxpos : 0 < modInv p b :=
                putnam_2025_b5_modInv_pos (p := p) hb0 hblt
              omega
            exact putnam_2025_b5_modInv_modInv (p := p) (by omega)
              (by have := putnam_2025_b5_modInv_lt p (b + 1); omega)
          have hsub : modInv p (a + 1) - 2 = modInv p (b + 1) - 2 := by
            rw [← hza, ← hzb]
            exact congrArg (modInv p) h
          have hay : 2 ≤ modInv p (a + 1) := by
            have hxpos : 0 < modInv p a := putnam_2025_b5_modInv_pos (p := p) ha0 halt
            omega
          have hby : 2 ≤ modInv p (b + 1) := by
            have hxpos : 0 < modInv p b := putnam_2025_b5_modInv_pos (p := p) hb0 hblt
            omega
          omega
        have hsucc : a + 1 = b + 1 := by
          calc
            a + 1 = modInv p (modInv p (a + 1)) :=
              (putnam_2025_b5_modInv_modInv (p := p) (Nat.succ_pos a) (by omega)).symm
            _ = modInv p (modInv p (b + 1)) := by rw [hnext]
            _ = b + 1 := putnam_2025_b5_modInv_modInv (p := p) (Nat.succ_pos b) (by omega)
        omega
    have hsmall_each :
        ∀ r ∈ Finset.Icc 1 4,
          ((Finset.Icc 1 (p - 2)).filter
            (fun k => modInv p (k + 1) = modInv p k + r)).card ≤ 2 := by
      intro r hr
      exact putnam_2025_b5_small_step_card_le_two (p := p) (r := r)
    have hS_le : S.card ≤ 8 := by
      let U := (Finset.Icc 1 4).biUnion fun r =>
        base.filter fun k => modInv p (k + 1) = modInv p k + r
      have hS_subset : S ⊆ U := by
        intro k hk
        rw [Finset.mem_filter] at hk
        have hbase := hk.1
        have hlt := hk.2.1
        have hlt5 := hk.2.2
        let r := modInv p (k + 1) - modInv p k
        have hr1 : 1 ≤ r := by omega
        have hr4 : r ≤ 4 := by omega
        rw [Finset.mem_biUnion]
        refine ⟨r, ?_, ?_⟩
        · rw [Finset.mem_Icc]
          exact ⟨hr1, hr4⟩
        · rw [Finset.mem_filter]
          constructor
          · exact hbase
          · omega
      calc
        S.card ≤ U.card := Finset.card_le_card hS_subset
        _ ≤ ∑ r ∈ Finset.Icc 1 4,
            ((base.filter fun k => modInv p (k + 1) = modInv p k + r).card) :=
          Finset.card_biUnion_le
        _ ≤ ∑ _r ∈ Finset.Icc 1 4, 2 := by
          exact Finset.sum_le_sum (by
            intro r hr
            simpa [base] using hsmall_each r hr)
        _ = 8 := by
          rw [Finset.sum_const, Nat.card_Icc]
          norm_num
    have hcover : base ⊆ D ∪ S ∪ B := by
      intro k hk
      have hkI := hk
      rw [Finset.mem_Icc] at hkI
      have hk0 : 0 < k := by omega
      have hk1 : k + 1 < p := by omega
      have hne : modInv p (k + 1) ≠ modInv p k := by
        intro heq
        have hsucc : k + 1 = k := by
          calc
            k + 1 = modInv p (modInv p (k + 1)) :=
              (putnam_2025_b5_modInv_modInv (p := p) (Nat.succ_pos k) hk1).symm
            _ = modInv p (modInv p k) := by rw [heq]
            _ = k := putnam_2025_b5_modInv_modInv (p := p) hk0 (by omega)
        omega
      rw [Finset.mem_union, Finset.mem_union, Finset.mem_filter, Finset.mem_filter,
        Finset.mem_filter]
      by_cases hd : modInv p (k + 1) < modInv p k
      · exact Or.inl (Or.inl ⟨hk, hd⟩)
      · have hasc : modInv p k < modInv p (k + 1) := by omega
        by_cases hs : modInv p (k + 1) < modInv p k + 5
        · exact Or.inl (Or.inr ⟨hk, hasc, hs⟩)
        · exact Or.inr ⟨hk, by omega⟩
    have hbase_card :
        base.card ≤ D.card + S.card + B.card := by
      calc
        base.card ≤ (D ∪ S ∪ B).card := Finset.card_le_card hcover
        _ ≤ (D ∪ S).card + B.card := Finset.card_union_le _ _
        _ ≤ D.card + S.card + B.card := by
          have hDS := Finset.card_union_le D S
          omega
    have hD_lower : p - 10 ≤ 2 * D.card := by
      have hbase : base.card = p - 2 := by
        simp [base, Nat.card_Icc]
      omega
    have hmain_nat : p ≤ 4 * D.card + 3 := by omega
    have hmain_q : (p : ℚ) / 4 - 1 < D.card := by
      have hcast : (p : ℚ) ≤ 4 * (D.card : ℚ) + 3 := by exact_mod_cast hmain_nat
      nlinarith
    simpa [descentCount, D, base] using hmain_q
  · have hp_small : p ≤ 16 := by omega
    interval_cases p
    all_goals norm_num [Nat.Prime] at hp_prime
    · have h2 : modInv 5 2 = 3 :=
        putnam_2025_b5_modInv_eq_of_mul_eq_one (p := 5) (a := 2) (b := 3)
          (by norm_num) (show ((2 : ZMod 5) * (3 : ZMod 5) = 1) by decide +revert)
      have h3 : modInv 5 3 = 2 :=
        putnam_2025_b5_modInv_eq_of_mul_eq_one (p := 5) (a := 3) (b := 2)
          (by norm_num) (show ((3 : ZMod 5) * (2 : ZMod 5) = 1) by decide +revert)
      have hle : 1 ≤ descentCount 5 := by
        change 1 ≤ ((Finset.Icc 1 (5 - 2)).filter
          (fun k => modInv 5 (k + 1) < modInv 5 k)).card
        apply Nat.succ_le_of_lt
        rw [Finset.card_pos]
        refine ⟨2, ?_⟩
        rw [Finset.mem_filter]
        constructor
        · norm_num
        · rw [h2, h3]
          norm_num
      have hleq : (1 : ℚ) ≤ descentCount 5 := by exact_mod_cast hle
      norm_num
      linarith
    · have h3 : modInv 7 3 = 5 :=
        putnam_2025_b5_modInv_eq_of_mul_eq_one (p := 7) (a := 3) (b := 5)
          (by norm_num) (show ((3 : ZMod 7) * (5 : ZMod 7) = 1) by decide +revert)
      have h4 : modInv 7 4 = 2 :=
        putnam_2025_b5_modInv_eq_of_mul_eq_one (p := 7) (a := 4) (b := 2)
          (by norm_num) (show ((4 : ZMod 7) * (2 : ZMod 7) = 1) by decide +revert)
      have hle : 1 ≤ descentCount 7 := by
        change 1 ≤ ((Finset.Icc 1 (7 - 2)).filter
          (fun k => modInv 7 (k + 1) < modInv 7 k)).card
        apply Nat.succ_le_of_lt
        rw [Finset.card_pos]
        refine ⟨3, ?_⟩
        rw [Finset.mem_filter]
        constructor
        · norm_num
        · rw [h3, h4]
          norm_num
      have hleq : (1 : ℚ) ≤ descentCount 7 := by exact_mod_cast hle
      norm_num
      linarith
    · have h2 : modInv 11 2 = 6 :=
        putnam_2025_b5_modInv_eq_of_mul_eq_one (p := 11) (a := 2) (b := 6)
          (by norm_num) (show ((2 : ZMod 11) * (6 : ZMod 11) = 1) by decide +revert)
      have h3 : modInv 11 3 = 4 :=
        putnam_2025_b5_modInv_eq_of_mul_eq_one (p := 11) (a := 3) (b := 4)
          (by norm_num) (show ((3 : ZMod 11) * (4 : ZMod 11) = 1) by decide +revert)
      have h4 : modInv 11 4 = 3 :=
        putnam_2025_b5_modInv_eq_of_mul_eq_one (p := 11) (a := 4) (b := 3)
          (by norm_num) (show ((4 : ZMod 11) * (3 : ZMod 11) = 1) by decide +revert)
      have hle : 2 ≤ descentCount 11 := by
        change 2 ≤ ((Finset.Icc 1 (11 - 2)).filter
          (fun k => modInv 11 (k + 1) < modInv 11 k)).card
        let T : Finset ℕ := {2, 3}
        have hTcard : T.card = 2 := by norm_num [T]
        have hsubset : T ⊆ (Finset.Icc 1 (11 - 2)).filter
            (fun k => modInv 11 (k + 1) < modInv 11 k) := by
          intro k hk
          change k ∈ T at hk
          simp [T] at hk
          rcases hk with rfl | rfl
          · rw [Finset.mem_filter]
            constructor
            · norm_num
            · rw [h2, h3]
              norm_num
          · rw [Finset.mem_filter]
            constructor
            · norm_num
            · rw [h3, h4]
              norm_num
        have hcard := Finset.card_le_card hsubset
        omega
      have hleq : (2 : ℚ) ≤ descentCount 11 := by exact_mod_cast hle
      norm_num
      linarith
    · have h4 : modInv 13 4 = 10 :=
        putnam_2025_b5_modInv_eq_of_mul_eq_one (p := 13) (a := 4) (b := 10)
          (by norm_num) (show ((4 : ZMod 13) * (10 : ZMod 13) = 1) by decide +revert)
      have h5 : modInv 13 5 = 8 :=
        putnam_2025_b5_modInv_eq_of_mul_eq_one (p := 13) (a := 5) (b := 8)
          (by norm_num) (show ((5 : ZMod 13) * (8 : ZMod 13) = 1) by decide +revert)
      have h6 : modInv 13 6 = 11 :=
        putnam_2025_b5_modInv_eq_of_mul_eq_one (p := 13) (a := 6) (b := 11)
          (by norm_num) (show ((6 : ZMod 13) * (11 : ZMod 13) = 1) by decide +revert)
      have h7 : modInv 13 7 = 2 :=
        putnam_2025_b5_modInv_eq_of_mul_eq_one (p := 13) (a := 7) (b := 2)
          (by norm_num) (show ((7 : ZMod 13) * (2 : ZMod 13) = 1) by decide +revert)
      have h8 : modInv 13 8 = 5 :=
        putnam_2025_b5_modInv_eq_of_mul_eq_one (p := 13) (a := 8) (b := 5)
          (by norm_num) (show ((8 : ZMod 13) * (5 : ZMod 13) = 1) by decide +revert)
      have h9 : modInv 13 9 = 3 :=
        putnam_2025_b5_modInv_eq_of_mul_eq_one (p := 13) (a := 9) (b := 3)
          (by norm_num) (show ((9 : ZMod 13) * (3 : ZMod 13) = 1) by decide +revert)
      have hle : 3 ≤ descentCount 13 := by
        change 3 ≤ ((Finset.Icc 1 (13 - 2)).filter
          (fun k => modInv 13 (k + 1) < modInv 13 k)).card
        let T : Finset ℕ := {4, 6, 8}
        have hTcard : T.card = 3 := by norm_num [T]
        have hsubset : T ⊆ (Finset.Icc 1 (13 - 2)).filter
            (fun k => modInv 13 (k + 1) < modInv 13 k) := by
          intro k hk
          change k ∈ T at hk
          simp [T] at hk
          rcases hk with rfl | rfl | rfl
          · rw [Finset.mem_filter]
            constructor
            · norm_num
            · rw [h4, h5]
              norm_num
          · rw [Finset.mem_filter]
            constructor
            · norm_num
            · rw [h6, h7]
              norm_num
          · rw [Finset.mem_filter]
            constructor
            · norm_num
            · rw [h8, h9]
              norm_num
        have hcard := Finset.card_le_card hsubset
        omega
      have hleq : (3 : ℚ) ≤ descentCount 13 := by exact_mod_cast hle
      norm_num
      linarith
