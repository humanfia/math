import Mathlib

open Set Metric

/--
Let $\mathcal F$ be a finite collection of open discs in $\mathbb R^2$ whose union contains a set $E\subseteq \mathbb R^2$.  Show that there is a pairwise disjoint subcollection $D_1,\ldots, D_n$ in $\mathcal F$ such that \[E\subseteq \cup_{j=1}^n 3D_j.\] Here, if $D$ is the disc of radius $r$ and center $P$, then $3D$ is the disc of radius $3r$ and center $P$.
-/
theorem putnam_1998_a5
  (k : ℕ)
  (c : Fin k → (EuclideanSpace ℝ (Fin 2)))
  (r : Fin k → ℝ)
  (hr : ∀ i, r i > 0)
  (E : Set (EuclideanSpace ℝ (Fin 2)))
  (hE : E ⊆ ⋃ i, ball (c i) (r i)) :
  ∃ (n : ℕ) (t : Fin n → Fin k),
    (∀ i j, i ≠ j → (ball (c (t i)) (r (t i)) ∩ ball (c (t j)) (r (t j)) = ∅)) ∧
    E ⊆ ⋃ i : Fin n, ball (c (t i)) (3 * (r (t i))) :=
by
  classical
  let rank : Fin k → ℕ := fun i =>
    ((Finset.univ : Finset (Fin k)).filter fun j => r j ≤ r i).card
  let δ : Fin k → ℝ := fun i => (2 : ℝ) ^ rank i
  have radius_le_of_delta :
      ∀ a b : Fin k, δ a ≤ (3 / 2 : ℝ) * δ b → r a ≤ r b := by
    intro a b hδab
    by_contra hnot
    have hba : r b < r a := lt_of_not_ge hnot
    have hproper :
        ((Finset.univ : Finset (Fin k)).filter fun j => r j ≤ r b) ⊂
          ((Finset.univ : Finset (Fin k)).filter fun j => r j ≤ r a) := by
      refine (Finset.ssubset_iff_of_subset ?_).2 ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hj.trans hba.le
      · refine ⟨a, ?_, ?_⟩
        · simp
        · simp [not_le_of_gt hba]
    have hcard : rank b < rank a := by
      simpa [rank] using Finset.card_lt_card hproper
    have hsucc : rank b + 1 ≤ rank a := Nat.succ_le_of_lt hcard
    have hpowle : (2 : ℝ) ^ (rank b + 1) ≤ (2 : ℝ) ^ rank a :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hsucc
    have hpos : 0 < (2 : ℝ) ^ rank b := pow_pos (by norm_num : (0 : ℝ) < 2) _
    have hsmall : (3 / 2 : ℝ) * ((2 : ℝ) ^ rank b) < (2 : ℝ) ^ (rank b + 1) := by
      rw [pow_succ]
      nlinarith
    have hlt : (3 / 2 : ℝ) * δ b < δ a :=
      lt_of_lt_of_le (by simpa [δ] using hsmall) (by simpa [δ] using hpowle)
    linarith
  have hδnonneg : ∀ a ∈ (univ : Set (Fin k)), 0 ≤ δ a := by
    intro a _
    exact le_of_lt (pow_pos (by norm_num : (0 : ℝ) < 2) _)
  have hδle : ∀ a ∈ (univ : Set (Fin k)), δ a ≤ (2 : ℝ) ^ k := by
    intro a _
    have hcard : rank a ≤ k := by
      have hle :
          ((Finset.univ : Finset (Fin k)).filter fun j => r j ≤ r a).card ≤
            (Finset.univ : Finset (Fin k)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      simpa [rank] using hle
    exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hcard
  rcases Vitali.exists_disjoint_subfamily_covering_enlargement
      (fun i : Fin k => ball (c i) (r i)) (univ : Set (Fin k)) δ
      (3 / 2 : ℝ) (by norm_num : (1 : ℝ) < 3 / 2) hδnonneg
      ((2 : ℝ) ^ k) hδle (fun a _ => ⟨c a, mem_ball_self (hr a)⟩) with
    ⟨u, _hu_subset, hu_disj, hu_cover⟩
  have hu_finite : u.Finite := Set.toFinite u
  rcases hu_finite.fin_param with ⟨n, t, ht_inj, ht_range⟩
  refine ⟨n, t, ?_, ?_⟩
  · intro i j hij
    have hti : t i ∈ u := by
      rw [← ht_range]
      exact mem_range_self i
    have htj : t j ∈ u := by
      rw [← ht_range]
      exact mem_range_self j
    have hneq : t i ≠ t j := fun h => hij (ht_inj h)
    have hdisj : Disjoint (ball (c (t i)) (r (t i))) (ball (c (t j)) (r (t j))) :=
      hu_disj hti htj hneq
    simpa [Set.disjoint_iff_inter_eq_empty] using hdisj
  · intro x hx
    rcases mem_iUnion.mp (hE hx) with ⟨a, hxa⟩
    rcases hu_cover a (by simp) with ⟨b, hb_u, hb_inter, hδab⟩
    have hrab : r a ≤ r b := radius_le_of_delta a b hδab
    have hdist : dist (c a) (c b) < r a + r b :=
      dist_lt_add_of_nonempty_ball_inter_ball hb_inter
    have hsubset : ball (c a) (r a) ⊆ ball (c b) (3 * r b) := by
      apply ball_subset_ball'
      have hlt : r a + dist (c a) (c b) < 3 * r b := by
        nlinarith
      exact le_of_lt hlt
    have hxb : x ∈ ball (c b) (3 * r b) := hsubset hxa
    have hb_range : b ∈ range t := by
      simpa [ht_range] using hb_u
    rcases hb_range with ⟨i, rfl⟩
    exact mem_iUnion.mpr ⟨i, hxb⟩
