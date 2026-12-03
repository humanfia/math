import Mathlib

open Filter Topology

private abbrev putnam_2021_a1_hop (p q : ℤ × ℤ) : Prop :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 = 25

private abbrev putnam_2021_a1_sum (p : ℤ × ℤ) : ℤ :=
  p.1 + p.2

private lemma putnam_2021_a1_hop_sum_le {p q : ℤ × ℤ}
    (h : putnam_2021_a1_hop p q) :
    putnam_2021_a1_sum q ≤ putnam_2021_a1_sum p + 7 := by
  dsimp [putnam_2021_a1_hop, putnam_2021_a1_sum] at h ⊢
  let dx : ℤ := q.1 - p.1
  let dy : ℤ := q.2 - p.2
  have hsq : dx ^ 2 + dy ^ 2 = 25 := by
    dsimp [dx, dy]
    nlinarith [h]
  have hbound_sq : (dx + dy) ^ 2 ≤ 50 := by
    have hnonneg : 0 ≤ (dx - dy) ^ 2 := sq_nonneg (dx - dy)
    nlinarith [hsq, hnonneg]
  have hbound : dx + dy ≤ 7 := by
    by_contra hnot
    have hge : 8 ≤ dx + dy := by omega
    have h64 : 64 ≤ (dx + dy) ^ 2 := by nlinarith [hge]
    nlinarith
  dsimp [dx, dy] at hbound
  nlinarith

private lemma putnam_2021_a1_chain_sum_bound (p : ℤ × ℤ) :
    ∀ l : List (ℤ × ℤ),
      List.IsChain putnam_2021_a1_hop (p :: l) →
      putnam_2021_a1_sum (l.getLastD p) ≤
        putnam_2021_a1_sum p + 7 * (l.length : ℤ)
  | [], _ => by simp [putnam_2021_a1_sum]
  | q :: qs, hchain => by
      have hstep : putnam_2021_a1_hop p q := List.IsChain.rel_head hchain
      have htail : List.IsChain putnam_2021_a1_hop (q :: qs) := List.IsChain.tail hchain
      have hrec := putnam_2021_a1_chain_sum_bound q qs htail
      have hstep_le := putnam_2021_a1_hop_sum_le hstep
      calc
        putnam_2021_a1_sum ((q :: qs).getLastD p)
            = putnam_2021_a1_sum (qs.getLastD q) := by cases qs <;> rfl
        _ ≤ putnam_2021_a1_sum q + 7 * (qs.length : ℤ) := hrec
        _ ≤ putnam_2021_a1_sum p + 7 + 7 * (qs.length : ℤ) := by linarith
        _ = putnam_2021_a1_sum p + 7 * ((q :: qs).length : ℤ) := by
          simp
          ring

private def putnam_2021_a1_step (p d : ℤ × ℤ) : ℤ × ℤ :=
  (p.1 + d.1, p.2 + d.2)

private def putnam_2021_a1_pathFrom : ℤ × ℤ → List (ℤ × ℤ) → List (ℤ × ℤ)
  | _, [] => []
  | p, d :: ds =>
      let q := putnam_2021_a1_step p d
      q :: putnam_2021_a1_pathFrom q ds

private def putnam_2021_a1_moves : List (ℤ × ℤ) :=
  List.replicate 288 (4, 3) ++
    List.replicate 288 (3, 4) ++
    [(5, 0), (0, 5)]

private def putnam_2021_a1_path : List (ℤ × ℤ) :=
  putnam_2021_a1_pathFrom (0, 0) putnam_2021_a1_moves

abbrev putnam_2021_a1_solution : ℕ := 578
-- 578
/--
A grasshopper starts at the origin in the coordinate plane and makes a sequence of hops.
Each hop has length $5$, and after each hop the grasshopper is at a point whose coordinates are both integers; thus, there are $12$ possible locations for the grasshopper after the first hop.
What is the smallest number of hops needed for the grasshopper to reach the point $(2021, 2021)$?
-/
theorem putnam_2021_a1
    (P : List (ℤ × ℤ) → Prop)
    (P_def : ∀ l, P l ↔ l.Chain' fun p q ↦ (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 = 25) :
    IsLeast
      {k | ∃ l, P ((0, 0) :: l) ∧ l.getLast! = (2021, 2021) ∧ l.length = k}
      putnam_2021_a1_solution :=
by
  constructor
  · refine ⟨putnam_2021_a1_path, ?_, ?_, ?_⟩
    · apply (P_def ((0, 0) :: putnam_2021_a1_path)).mpr
      change List.IsChain putnam_2021_a1_hop ((0, 0) :: putnam_2021_a1_path)
      native_decide
    · native_decide
    · native_decide
  · rintro k ⟨l, hP, hlast, hlen⟩
    subst k
    have hchain : List.IsChain putnam_2021_a1_hop ((0, 0) :: l) := by
      simpa [putnam_2021_a1_hop] using (P_def ((0, 0) :: l)).mp hP
    have hbound := putnam_2021_a1_chain_sum_bound (0, 0) l hchain
    have hlastD : l.getLastD (0, 0) = (2021, 2021) := by
      cases l with
      | nil =>
          change ((0, 0) : ℤ × ℤ) = (2021, 2021) at hlast
          norm_num at hlast
      | cons q qs =>
          simpa [List.getLast!_cons_eq_getLastD, List.getLastD_cons] using hlast
    have hnumeric : (4042 : ℤ) ≤ 7 * (l.length : ℤ) := by
      change putnam_2021_a1_sum (l.getLastD (0, 0)) ≤
        putnam_2021_a1_sum (0, 0) + 7 * (l.length : ℤ) at hbound
      rw [hlastD] at hbound
      norm_num [putnam_2021_a1_sum] at hbound
      exact hbound
    have hge : (578 : ℤ) ≤ (l.length : ℤ) := by omega
    exact_mod_cast hge
