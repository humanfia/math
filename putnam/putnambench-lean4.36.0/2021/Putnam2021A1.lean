import Mathlib

open Filter Topology

-- 578
/--
A grasshopper starts at the origin in the coordinate plane and makes a sequence of hops.
Each hop has length $5$, and after each hop the grasshopper is at a point whose coordinates are both integers; thus, there are $12$ possible locations for the grasshopper after the first hop.
What is the smallest number of hops needed for the grasshopper to reach the point $(2021, 2021)$?
-/
theorem putnam_2021_a1
    (P : List (ℤ × ℤ) → Prop)
    (P_def : ∀ l, P l ↔ l.IsChain fun p q ↦ (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 = 25) :
    IsLeast
      {k | ∃ l, P ((0, 0) :: l) ∧ l.getLast! = (2021, 2021) ∧ l.length = k}
      ((578) : ℕ ) := by
  let R : (ℤ × ℤ) → (ℤ × ℤ) → Prop :=
    fun p q ↦ (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 = 25
  let step : (ℤ × ℤ) → (ℤ × ℤ) → (ℤ × ℤ) :=
    fun p v ↦ (p.1 + v.1, p.2 + v.2)
  have hstep_sq : ∀ p v : ℤ × ℤ, v.1 ^ 2 + v.2 ^ 2 = 25 → R p (step p v) := by
    intro p v hv
    dsimp [R, step]
    nlinarith [hv]
  have scanl_chain :
      ∀ (p : ℤ × ℤ) (steps : List (ℤ × ℤ)),
        (∀ v ∈ steps, v.1 ^ 2 + v.2 ^ 2 = 25) →
        List.IsChain R (List.scanl step p steps) := by
    intro p steps
    induction steps generalizing p with
    | nil =>
        intro _hall
        simp [List.scanl_nil]
    | cons v vs ih =>
        intro hall
        rw [List.scanl_cons]
        apply List.IsChain.cons
        · apply ih
          intro w hw
          exact hall w (by simp [hw])
        · intro y hy
          have hy_eq : y = step p v := by
            symm
            cases vs <;> simpa [List.scanl_nil, List.scanl_cons] using hy
          subst y
          exact hstep_sq p v (hall v (by simp))
  have fold_replicate_step :
      ∀ (n : ℕ) (p v : ℤ × ℤ),
        List.foldl step p (List.replicate n v) =
          (p.1 + (n : ℤ) * v.1, p.2 + (n : ℤ) * v.2) := by
    intro n
    induction n with
    | zero =>
        intro p v
        simp [step]
    | succ n ih =>
        intro p v
        rw [List.replicate_succ, List.foldl_cons, ih]
        dsimp [step]
        ring_nf
  have hop_sum_le : ∀ p q : ℤ × ℤ, R p q → q.1 + q.2 ≤ p.1 + p.2 + 7 := by
    intro p q h
    let u : ℤ := q.1 - p.1
    let v : ℤ := q.2 - p.2
    have hsquares : u ^ 2 + v ^ 2 = 25 := by
      dsimp [u, v, R] at *
      nlinarith [h]
    have hub : u + v ≤ 7 := by
      have hsq : (u + v) ^ 2 ≤ 50 := by
        nlinarith [sq_nonneg (u - v)]
      by_contra hle
      have hge : 8 ≤ u + v := by omega
      have h64 : (64 : ℤ) ≤ (u + v) ^ 2 := by
        nlinarith [sq_nonneg (u + v - 8)]
      nlinarith
    dsimp [u, v] at hub
    linarith
  have chain_sum_bound :
      ∀ (p : ℤ × ℤ) (l : List (ℤ × ℤ)),
        List.IsChain R (p :: l) →
        ((p :: l).getLast!).1 + ((p :: l).getLast!).2 ≤
          p.1 + p.2 + 7 * (l.length : ℤ) := by
    intro p l
    induction l generalizing p with
    | nil =>
        intro _hchain
        simp
    | cons q qs ih =>
        intro hchain
        have hparts := List.isChain_cons_cons.mp hchain
        have hhop := hop_sum_le p q hparts.1
        have ihq := ih q hparts.2
        calc
          ((p :: q :: qs).getLast!).1 + ((p :: q :: qs).getLast!).2
              = ((q :: qs).getLast!).1 + ((q :: qs).getLast!).2 := by
                  cases qs <;> simp [List.getLast!]
          _ ≤ q.1 + q.2 + 7 * (qs.length : ℤ) := ihq
          _ ≤ p.1 + p.2 + 7 * ((q :: qs).length : ℤ) := by
              simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
              linarith
  have getLast!_of_getLast? :
      ∀ (xs : List (ℤ × ℤ)) (target : ℤ × ℤ),
        xs ≠ [] → xs.getLast? = some target → xs.getLast! = target := by
    intro xs target hne hlast
    rw [List.getLast?_eq_getLast_of_ne_nil hne] at hlast
    cases xs with
    | nil =>
        exact False.elim (hne rfl)
    | cons x xs =>
        change (x :: xs).getLast _ = target
        exact Option.some.inj hlast
  let a : ℤ × ℤ := (3, 4)
  let b : ℤ × ℤ := (4, 3)
  let c : ℤ × ℤ := (5, 0)
  let d : ℤ × ℤ := (0, 5)
  let hops : List (ℤ × ℤ) := (List.replicate 288 a ++ List.replicate 288 b) ++ [c, d]
  let l := (List.scanl step ((0, 0) : ℤ × ℤ) hops).tail
  have hops_sq : ∀ v ∈ hops, v.1 ^ 2 + v.2 ^ 2 = 25 := by
    intro v hv
    change v ∈ ((List.replicate 288 a ++ List.replicate 288 b) ++ [c, d]) at hv
    rw [List.mem_append, List.mem_append] at hv
    rcases hv with (hv | hv) | hv
    · rcases List.mem_replicate.mp hv with ⟨_, rfl⟩
      norm_num [a]
    · rcases List.mem_replicate.mp hv with ⟨_, rfl⟩
      norm_num [b]
    · simp [c, d] at hv
      rcases hv with rfl | rfl <;> norm_num
  have hops_length : hops.length = 578 := by
    change (((List.replicate 288 a ++ List.replicate 288 b) ++ [c, d]).length = 578)
    rw [List.length_append, List.length_append, List.length_replicate, List.length_replicate]
    rfl
  have hfold : List.foldl step ((0, 0) : ℤ × ℤ) hops = ((2021, 2021) : ℤ × ℤ) := by
    change List.foldl step ((0, 0) : ℤ × ℤ)
      ((List.replicate 288 a ++ List.replicate 288 b) ++ [c, d]) = ((2021, 2021) : ℤ × ℤ)
    rw [List.foldl_append, List.foldl_append, fold_replicate_step, fold_replicate_step]
    norm_num [step, a, b, c, d]
  have l_length : l.length = 578 := by
    change (List.scanl step ((0, 0) : ℤ × ℤ) hops).tail.length = 578
    rw [List.length_tail, List.length_scanl, hops_length]
  have hpath_cons :
      ((0, 0) : ℤ × ℤ) :: l = List.scanl step ((0, 0) : ℤ × ℤ) hops := by
    change ((0, 0) : ℤ × ℤ) :: (List.scanl step ((0, 0) : ℤ × ℤ) hops).tail =
      List.scanl step ((0, 0) : ℤ × ℤ) hops
    cases hops <;> simp [List.scanl_nil, List.scanl_cons]
  have hchain_path : List.IsChain R (List.scanl step ((0, 0) : ℤ × ℤ) hops) :=
    scanl_chain ((0, 0) : ℤ × ℤ) hops hops_sq
  have hchain_l :
      List.IsChain (fun p q : ℤ × ℤ ↦
        (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 = 25) (((0, 0) : ℤ × ℤ) :: l) := by
    rw [hpath_cons]
    simpa [R] using hchain_path
  have hlast_path : (List.scanl step ((0, 0) : ℤ × ℤ) hops).getLast? =
      some ((2021, 2021) : ℤ × ℤ) := by
    rw [List.getLast?_scanl, hfold]
  have hlast_l : l.getLast! = ((2021, 2021) : ℤ × ℤ) := by
    have hlast_cons : (((0, 0) : ℤ × ℤ) :: l).getLast? =
        some ((2021, 2021) : ℤ × ℤ) := by
      rw [hpath_cons]
      exact hlast_path
    have l_ne_nil : l ≠ [] := by
      intro hl
      have hlen0 : l.length = 0 := by simp [hl]
      rw [l_length] at hlen0
      norm_num at hlen0
    have hlast_tail : l.getLast? = some ((2021, 2021) : ℤ × ℤ) := by
      have happend : (((0, 0) : ℤ × ℤ) :: l).getLast? = l.getLast? := by
        simpa using
          (List.getLast?_append_of_ne_nil [((0, 0) : ℤ × ℤ)] (l₂ := l) l_ne_nil)
      rw [happend] at hlast_cons
      exact hlast_cons
    exact getLast!_of_getLast? l ((2021, 2021) : ℤ × ℤ) l_ne_nil hlast_tail
  refine ⟨?_, ?_⟩
  · refine ⟨l, ?_, hlast_l, l_length⟩
    exact (P_def (((0, 0) : ℤ × ℤ) :: l)).mpr hchain_l
  · intro k hk
    rcases hk with ⟨m, hmP, hlast, hlen⟩
    have hchain_m : List.IsChain R (((0, 0) : ℤ × ℤ) :: m) := by
      have := (P_def (((0, 0) : ℤ × ℤ) :: m)).mp hmP
      simpa [R] using this
    cases m with
    | nil =>
        norm_num [List.getLast!] at hlast
        change ((0, 0) : ℤ × ℤ) = ((2021, 2021) : ℤ × ℤ) at hlast
        norm_num at hlast
    | cons q qs =>
        have hbound := chain_sum_bound ((0, 0) : ℤ × ℤ) (q :: qs) hchain_m
        have hlast_whole :
            ((((0, 0) : ℤ × ℤ) :: q :: qs).getLast!) = ((2021, 2021) : ℤ × ℤ) := by
          cases qs <;> simpa [List.getLast!] using hlast
        have h4042 : (4042 : ℤ) ≤ 7 * ((q :: qs).length : ℤ) := by
          rw [hlast_whole] at hbound
          norm_num at hbound
          exact hbound
        have h4042k : (4042 : ℤ) ≤ 7 * (k : ℤ) := by
          simpa [hlen] using h4042
        omega
