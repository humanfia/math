import Mathlib

open Topology Filter Set Matrix

abbrev putnam_2019_b6_solution : Set ℕ := Set.Ici 1
-- Set.Ici 1

private def putnam_2019_b6_syndrome (n : ℕ) (p : Fin n → ℤ) : ZMod (2 * n + 1) :=
  ∑ i : Fin n, (((i.1 + 1 : ℕ) : ZMod (2 * n + 1)) * ((p i : ℤ) : ZMod (2 * n + 1)))

private def putnam_2019_b6_shift {n : ℕ} (p : Fin n → ℤ) (i : Fin n) (d : ℤ) :
    Fin n → ℤ :=
  fun j => if j = i then p j + d else p j

private lemma putnam_2019_b6_syndrome_shift {n : ℕ} (p : Fin n → ℤ) (i : Fin n)
    (d : ℤ) :
    putnam_2019_b6_syndrome n (putnam_2019_b6_shift p i d) =
      putnam_2019_b6_syndrome n p +
        (((i.1 + 1 : ℕ) : ZMod (2 * n + 1)) * (d : ZMod (2 * n + 1))) := by
  classical
  have hdiff :
      putnam_2019_b6_syndrome n (putnam_2019_b6_shift p i d) -
          putnam_2019_b6_syndrome n p =
        (((i.1 + 1 : ℕ) : ZMod (2 * n + 1)) * (d : ZMod (2 * n + 1))) := by
    unfold putnam_2019_b6_syndrome
    rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single i]
    · simp [putnam_2019_b6_shift]
      ring
    · intro j _ hji
      simp [putnam_2019_b6_shift, hji]
    · simp
  simpa [add_comm, add_left_comm, add_assoc] using eq_add_of_sub_eq hdiff

private lemma putnam_2019_b6_neighbor_as_shift {n : ℕ} {p q : Fin n → ℤ}
    (h : ∃ i : Fin n, abs (p i - q i) = 1 ∧ ∀ j ≠ i, p j = q j) :
    ∃ i : Fin n, ∃ d : ℤ,
      (d = 1 ∨ d = -1) ∧
      q = putnam_2019_b6_shift p i d ∧
      putnam_2019_b6_syndrome n q =
        putnam_2019_b6_syndrome n p +
          (((i.1 + 1 : ℕ) : ZMod (2 * n + 1)) * (d : ZMod (2 * n + 1))) := by
  classical
  rcases h with ⟨i, hidiff, hsame⟩
  have hpm : p i - q i = 1 ∨ p i - q i = -1 :=
    (abs_eq (show (0 : ℤ) ≤ 1 by norm_num)).mp hidiff
  let d : ℤ := q i - p i
  have hd : d = 1 ∨ d = -1 := by
    rcases hpm with hpm | hpm
    · right
      linarith
    · left
      linarith
  have hq : q = putnam_2019_b6_shift p i d := by
    funext j
    by_cases hji : j = i
    · subst j
      simp [putnam_2019_b6_shift]
      dsimp [d]
      ring
    · simp [putnam_2019_b6_shift, hji, (hsame j hji).symm]
  refine ⟨i, d, hd, hq, ?_⟩
  calc
    putnam_2019_b6_syndrome n q =
        putnam_2019_b6_syndrome n (putnam_2019_b6_shift p i d) := by rw [hq]
    _ = putnam_2019_b6_syndrome n p +
        (((i.1 + 1 : ℕ) : ZMod (2 * n + 1)) * (d : ZMod (2 * n + 1))) :=
          putnam_2019_b6_syndrome_shift p i d

private lemma putnam_2019_b6_valMinAbs_weight {n : ℕ} (i : Fin n) :
    (((i.1 + 1 : ℕ) : ZMod (2 * n + 1))).valMinAbs = (i.1 + 1 : ℤ) := by
  haveI : NeZero (2 * n + 1) := ⟨by omega⟩
  exact ZMod.valMinAbs_natCast_of_le_half (n := 2 * n + 1) (a := i.1 + 1) (by omega)

private lemma putnam_2019_b6_valMinAbs_neg_weight {n : ℕ} (i : Fin n) :
    (-(((i.1 + 1 : ℕ) : ZMod (2 * n + 1)))).valMinAbs = -((i.1 + 1 : ℤ)) := by
  haveI : NeZero (2 * n + 1) := ⟨by omega⟩
  refine (ZMod.valMinAbs_spec _ _).2 ⟨?_, ?_⟩
  · simp
  · constructor <;> omega

private lemma putnam_2019_b6_weight_ne_zero {n : ℕ} (i : Fin n) :
    (((i.1 + 1 : ℕ) : ZMod (2 * n + 1))) ≠ 0 := by
  intro hzero
  have hvm := congrArg (fun x : ZMod (2 * n + 1) => x.valMinAbs) hzero
  have : (i.1 + 1 : ℤ) = 0 := by
    calc
      (i.1 + 1 : ℤ) =
          (((i.1 + 1 : ℕ) : ZMod (2 * n + 1))).valMinAbs := by
        rw [putnam_2019_b6_valMinAbs_weight]
      _ = (0 : ZMod (2 * n + 1)).valMinAbs := hvm
      _ = 0 := by simp
  omega

private lemma putnam_2019_b6_natAbs_valMinAbs_eq_weight {n : ℕ} {a : ZMod (2 * n + 1)}
    {i : Fin n}
    (ha : a = (((i.1 + 1 : ℕ) : ZMod (2 * n + 1))) ∨
      a = -(((i.1 + 1 : ℕ) : ZMod (2 * n + 1)))) :
    a.valMinAbs.natAbs = i.1 + 1 := by
  rcases ha with rfl | rfl
  · rw [putnam_2019_b6_valMinAbs_weight]
    have hcast : (↑↑i + 1 : ℤ) = ((i.1 + 1 : ℕ) : ℤ) := by norm_num
    rw [hcast, Int.natAbs_natCast]
  · rw [putnam_2019_b6_valMinAbs_neg_weight]
    rw [Int.natAbs_neg]
    have hcast : (↑↑i + 1 : ℤ) = ((i.1 + 1 : ℕ) : ℤ) := by norm_num
    rw [hcast, Int.natAbs_natCast]

/--
Let \( \mathbb{Z}^n \) be the integer lattice in \( \mathbb{R}^n \). Two points in \( \mathbb{Z}^n \) are called neighbors if they differ by exactly 1 in one coordinate and are equal in all other coordinates. For which integers \( n \geq 1 \) does there exist a set of points \( S \subset \mathbb{Z}^n \) satisfying the following two conditions? \begin{enumerate} \item If \( p \) is in \( S \), then none of the neighbors of \( p \) is in \( S \). \item If \( p \in \mathbb{Z}^n \) is not in \( S \), then exactly one of the neighbors of \( p \) is in \( S \). \end{enumerate}
-/
theorem putnam_2019_b6
  (n : ℕ)
  (neighbors : (Fin n → ℤ) → (Fin n → ℤ) → Prop)
  (neighbors_def : ∀ p q, neighbors p q ↔ (∃ i : Fin n, abs (p i - q i) = 1 ∧ ∀ j ≠ i, p j = q j)) :
  (1 ≤ n ∧ ∃ S : Set (Fin n → ℤ),
    (∀ p ∈ S, ∀ q, neighbors p q → q ∉ S) ∧ (∀ p ∉ S, {q ∈ S | neighbors p q}.encard = 1))
  ↔ n ∈ putnam_2019_b6_solution :=
by
  classical
  constructor
  · intro h
    simpa [putnam_2019_b6_solution] using h.1
  · intro hn
    have hn1 : 1 ≤ n := by
      simpa [putnam_2019_b6_solution] using hn
    let S : Set (Fin n → ℤ) := {p | putnam_2019_b6_syndrome n p = 0}
    refine ⟨hn1, S, ?_, ?_⟩
    · intro p hp q hpq hq
      rcases putnam_2019_b6_neighbor_as_shift ((neighbors_def p q).mp hpq) with
        ⟨i, d, hd, _hqshift, hsy⟩
      let w : ZMod (2 * n + 1) := ((i.1 + 1 : ℕ) : ZMod (2 * n + 1))
      have hw_ne : w ≠ 0 := by
        simpa [w] using putnam_2019_b6_weight_ne_zero i
      have hwd : w * (d : ZMod (2 * n + 1)) = 0 := by
        have hp0 : putnam_2019_b6_syndrome n p = 0 := by simpa [S] using hp
        have hq0 : putnam_2019_b6_syndrome n q = 0 := by simpa [S] using hq
        have hsy0 : 0 = 0 + w * (d : ZMod (2 * n + 1)) := by
          simpa [w, hp0, hq0] using hsy
        simpa using hsy0.symm
      have hw0 : w = 0 := by
        rcases hd with rfl | rfl
        · simpa using hwd
        · have hneg : -w = 0 := by simpa [w] using hwd
          exact neg_eq_zero.mp hneg
      exact hw_ne hw0
    · intro p hpnot
      let a : ZMod (2 * n + 1) := -putnam_2019_b6_syndrome n p
      have ha_ne : a ≠ 0 := by
        intro ha0
        apply hpnot
        dsimp [S]
        exact neg_eq_zero.mp ha0
      let k : ℕ := a.valMinAbs.natAbs
      have hkpos : 0 < k := by
        dsimp [k]
        rw [Int.natAbs_pos]
        simpa [ZMod.valMinAbs_eq_zero] using ha_ne
      have hkle : k ≤ n := by
        haveI : NeZero (2 * n + 1) := ⟨by omega⟩
        have hk := ZMod.natAbs_valMinAbs_le a
        dsimp [k]
        omega
      let i0 : Fin n := ⟨k - 1, by omega⟩
      have hi0 : i0.1 + 1 = k := by
        dsimp [i0]
        omega
      let d0 : ℤ := if 0 ≤ a.valMinAbs then 1 else -1
      have hd0 : d0 = 1 ∨ d0 = -1 := by
        by_cases hnonneg : 0 ≤ a.valMinAbs
        · left
          simp [d0, hnonneg]
        · right
          simp [d0, hnonneg]
      let q0 : Fin n → ℤ := putnam_2019_b6_shift p i0 d0
      have hwd0 :
          (((i0.1 + 1 : ℕ) : ZMod (2 * n + 1)) * (d0 : ZMod (2 * n + 1))) = a := by
        by_cases hnonneg : 0 ≤ a.valMinAbs
        · have hv : ((k : ℕ) : ℤ) = a.valMinAbs := by
            dsimp [k]
            exact Int.natAbs_of_nonneg hnonneg
          have ha_cast : a = ((k : ℕ) : ZMod (2 * n + 1)) := by
            rw [← ZMod.coe_valMinAbs a]
            have hvcast := congrArg (fun z : ℤ => (z : ZMod (2 * n + 1))) hv
            simpa using hvcast.symm
          have hd0eq : d0 = 1 := by simp [d0, hnonneg]
          simp [hd0eq, hi0, ha_cast]
        · have hlt : a.valMinAbs < 0 := lt_of_not_ge hnonneg
          have hv : a.valMinAbs = -((k : ℕ) : ℤ) := by
            rcases Int.natAbs_eq a.valMinAbs with hpos | hneg
            · have : 0 ≤ a.valMinAbs := by
                rw [hpos]
                exact Int.natCast_nonneg _
              exact False.elim (not_le_of_gt hlt this)
            · simpa [k] using hneg
          have ha_cast : a = -((k : ℕ) : ZMod (2 * n + 1)) := by
            rw [← ZMod.coe_valMinAbs a]
            have hvcast := congrArg (fun z : ℤ => (z : ZMod (2 * n + 1))) hv
            simpa using hvcast
          have hd0eq : d0 = -1 := by simp [d0, hnonneg]
          simp [hd0eq, hi0, ha_cast]
      have hq0S : q0 ∈ S := by
        dsimp [S, q0]
        rw [putnam_2019_b6_syndrome_shift, hwd0]
        dsimp [a]
        simp
      have hq0neigh : neighbors p q0 := by
        rw [neighbors_def]
        refine ⟨i0, ?_, ?_⟩
        · rcases hd0 with hd0eq | hd0eq
          · simp [q0, putnam_2019_b6_shift, hd0eq]
          · simp [q0, putnam_2019_b6_shift, hd0eq]
        · intro j hj
          simp [q0, putnam_2019_b6_shift, hj]
      have hset : {q ∈ S | neighbors p q} = {q0} := by
        refine Set.eq_singleton_iff_unique_mem.mpr ⟨⟨hq0S, hq0neigh⟩, ?_⟩
        intro q hqmem
        rcases hqmem with ⟨hqS, hpq⟩
        rcases putnam_2019_b6_neighbor_as_shift ((neighbors_def p q).mp hpq) with
          ⟨i, d, hd, hqshift, hsy⟩
        let w : ZMod (2 * n + 1) := ((i.1 + 1 : ℕ) : ZMod (2 * n + 1))
        have hterm : w * (d : ZMod (2 * n + 1)) = a := by
          have hadd : putnam_2019_b6_syndrome n p + w * (d : ZMod (2 * n + 1)) = 0 := by
            have hq0 : putnam_2019_b6_syndrome n q = 0 := by simpa [S] using hqS
            simpa [w, hq0] using hsy.symm
          have hneg : -putnam_2019_b6_syndrome n p = w * (d : ZMod (2 * n + 1)) :=
            neg_eq_of_add_eq_zero_right hadd
          simpa [a] using hneg.symm
        rcases hd with rfl | rfl
        · have ha_w : a = w := by
            simpa [w] using hterm.symm
          have hik : i.1 + 1 = k := by
            have h := putnam_2019_b6_natAbs_valMinAbs_eq_weight (a := a) (i := i) (Or.inl ha_w)
            simpa [k] using h.symm
          have hii : i = i0 := by
            apply Fin.ext
            omega
          have hd0eq : d0 = 1 := by
            have hnonneg : 0 ≤ a.valMinAbs := by
              rw [ha_w]
              change 0 ≤ (((i.1 + 1 : ℕ) : ZMod (2 * n + 1))).valMinAbs
              rw [putnam_2019_b6_valMinAbs_weight]
              omega
            simp [d0, hnonneg]
          rw [hqshift, hii]
          dsimp [q0]
          rw [hd0eq]
        · have ha_w : a = -w := by
            simpa [w] using hterm.symm
          have hik : i.1 + 1 = k := by
            have h := putnam_2019_b6_natAbs_valMinAbs_eq_weight (a := a) (i := i) (Or.inr ha_w)
            simpa [k] using h.symm
          have hii : i = i0 := by
            apply Fin.ext
            omega
          have hd0eq : d0 = -1 := by
            have hneg : a.valMinAbs < 0 := by
              rw [ha_w]
              change (-(((i.1 + 1 : ℕ) : ZMod (2 * n + 1)))).valMinAbs < 0
              rw [putnam_2019_b6_valMinAbs_neg_weight]
              omega
            simp [d0, not_le_of_gt hneg]
          rw [hqshift, hii]
          dsimp [q0]
          rw [hd0eq]
      simp [hset]
