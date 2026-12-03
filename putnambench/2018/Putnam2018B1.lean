import Mathlib

private def putnam_2018_b1_vec (a b : ℤ) : Fin 2 → ℤ := ![a, b]

private def putnam_2018_b1_grid : Finset (Fin 2 → ℤ) :=
  ((Finset.Icc (0 : ℤ) 2).product (Finset.Icc (0 : ℤ) 100)).image
    (fun p : ℤ × ℤ => putnam_2018_b1_vec p.1 p.2)

private def putnam_2018_b1_oddRows : Finset (Fin 2 → ℤ) :=
  ((Finset.Icc (0 : ℤ) 2).product ((Finset.Icc (0 : ℤ) 100).filter (fun b : ℤ => Odd b))).image
    (fun p : ℤ × ℤ => putnam_2018_b1_vec p.1 p.2)

private def putnam_2018_b1_Q (b : ℤ) : Finset (Fin 2 → ℤ) :=
  let d : ℤ := 75 - b / 2
  if b = 50 then
    (putnam_2018_b1_oddRows.erase (putnam_2018_b1_vec 0 49)).erase (putnam_2018_b1_vec 2 51) ∪
      ({putnam_2018_b1_vec 0 48, putnam_2018_b1_vec 1 52, putnam_2018_b1_vec 2 50} :
        Finset (Fin 2 → ℤ))
  else if Odd d then
    (putnam_2018_b1_oddRows.erase (putnam_2018_b1_vec 1 d)) ∪
      ({putnam_2018_b1_vec 0 (d - 1), putnam_2018_b1_vec 2 (d + 1)} :
        Finset (Fin 2 → ℤ))
  else
    putnam_2018_b1_oddRows ∪ ({putnam_2018_b1_vec 1 d} : Finset (Fin 2 → ℤ))

private def putnam_2018_b1_partition_ok (b : ℤ) : Prop :=
  let S := putnam_2018_b1_grid \ ({putnam_2018_b1_vec 1 b} : Finset (Fin 2 → ℤ))
  let Q := putnam_2018_b1_Q b
  let R := S \ Q
  (Q ∪ R = S) ∧ (Q ∩ R = ∅) ∧ (Q.card = R.card) ∧
    (∑ q ∈ Q, q 0 = ∑ r ∈ R, r 0) ∧
    (∑ q ∈ Q, q 1 = ∑ r ∈ R, r 1)

private lemma putnam_2018_b1_mem_grid (x : Fin 2 → ℤ) :
    x ∈ putnam_2018_b1_grid ↔ 0 ≤ x 0 ∧ x 0 ≤ 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ 100 := by
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
    simp [putnam_2018_b1_vec, Finset.mem_product, Finset.mem_Icc] at hp ⊢
    omega
  · intro hx
    refine Finset.mem_image.mpr ⟨(x 0, x 1), ?_, ?_⟩
    · simp [Finset.mem_product, Finset.mem_Icc, hx]
    · ext i
      fin_cases i <;> simp [putnam_2018_b1_vec]

private lemma putnam_2018_b1_grid_eq_of_hP {P : Finset (Fin 2 → ℤ)}
    (hP : (P : Set (Fin 2 → ℤ)) =
      {v' : Fin 2 → ℤ | 0 ≤ v' 0 ∧ v' 0 ≤ 2 ∧ 0 ≤ v' 1 ∧ v' 1 ≤ 100}) :
    P = putnam_2018_b1_grid := by
  ext x
  have hx : x ∈ P ↔ 0 ≤ x 0 ∧ x 0 ≤ 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ 100 := by
    change x ∈ (P : Set (Fin 2 → ℤ)) ↔ _
    rw [hP]
    rfl
  simpa [putnam_2018_b1_mem_grid] using hx

private lemma putnam_2018_b1_grid_sum_zero :
    (∑ x ∈ putnam_2018_b1_grid, x 0) = 303 := by
  native_decide

private lemma putnam_2018_b1_grid_sum_one :
    (∑ x ∈ putnam_2018_b1_grid, x 1) = 15150 := by
  native_decide

private lemma putnam_2018_b1_grid_sum_sdiff_single (v : Fin 2 → ℤ)
    (hv : v ∈ putnam_2018_b1_grid) (i : Fin 2) :
    (∑ x ∈ putnam_2018_b1_grid \ ({v} : Finset (Fin 2 → ℤ)), x i) =
      (∑ x ∈ putnam_2018_b1_grid, x i) - v i := by
  have hsub : ({v} : Finset (Fin 2 → ℤ)) ⊆ putnam_2018_b1_grid := by
    intro x hx
    simp at hx
    simpa [hx] using hv
  have hs := Finset.sum_sdiff (s₁ := ({v} : Finset (Fin 2 → ℤ)))
    (s₂ := putnam_2018_b1_grid) (f := fun x : Fin 2 → ℤ => x i) hsub
  have hsingle : (∑ x ∈ ({v} : Finset (Fin 2 → ℤ)), x i) = v i := by simp
  rw [hsingle] at hs
  linarith

private lemma putnam_2018_b1_partition (b : ℤ) (hb0 : 0 ≤ b) (hb100 : b ≤ 100)
    (hbEven : Even b) :
    ∃ Q R : Finset (Fin 2 → ℤ),
      (Q ∪ R = putnam_2018_b1_grid \ ({putnam_2018_b1_vec 1 b} : Finset (Fin 2 → ℤ))) ∧
      (Q ∩ R = ∅) ∧ (Q.card = R.card) ∧
      (∑ q ∈ Q, q 0 = ∑ r ∈ R, r 0) ∧
      (∑ q ∈ Q, q 1 = ∑ r ∈ R, r 1) := by
  refine ⟨putnam_2018_b1_Q b,
    (putnam_2018_b1_grid \ ({putnam_2018_b1_vec 1 b} : Finset (Fin 2 → ℤ))) \
      putnam_2018_b1_Q b, ?_⟩
  change putnam_2018_b1_partition_ok b
  interval_cases b
  all_goals norm_num at hbEven
  all_goals
    unfold putnam_2018_b1_partition_ok
    native_decide

abbrev putnam_2018_b1_solution : Set (Fin 2 → ℤ) :=
  {v : Fin 2 → ℤ | ∃ b : ℤ, 0 ≤ b ∧ b ≤ 100 ∧ Even b ∧ v = ![1, b]}
-- {v : Fin 2 → ℤ | ∃ b : ℤ, 0 ≤ b ∧ b ≤ 100 ∧ Even b ∧ v = ![1, b]}

/--
Let $\mathcal{P}$ be the set of vectors defined by $\mathcal{P}=\left\{\left.\begin{pmatrix} a \\ b \end{pmatrix}\right| 0 \leq a \leq 2, 0 \leq b \leq 100,\text{ and }a,b \in \mathbb{Z}\right\}$. Find all $\mathbf{v} \in \mathcal{P}$ such that the set $\mathcal{P} \setminus \{\mathbf{v}\}$ obtained by omitting vector $\mathbf{v}$ from $\mathcal{P}$ can be partitioned into two sets of equal size and equal sum.
-/
theorem putnam_2018_b1
(P Pvdiff : Finset (Fin 2 → ℤ))
(v : Fin 2 → ℤ)
(hP : P = {v' : Fin 2 → ℤ | 0 ≤ v' 0 ∧ v' 0 ≤ 2 ∧ 0 ≤ v' 1 ∧ v' 1 ≤ 100})
(hPvdiff : Pvdiff = P \ ({v} : Finset (Fin 2 → ℤ)))
: (v ∈ P ∧ (∃ Q R : Finset (Fin 2 → ℤ),
    (Q ∪ R = Pvdiff) ∧ (Q ∩ R = ∅) ∧ (Q.card = R.card) ∧
    (∑ q ∈ Q, q 0 = ∑ r ∈ R, r 0) ∧ (∑ q ∈ Q, q 1 = ∑ r ∈ R, r 1)))
  ↔ v ∈ putnam_2018_b1_solution :=
by
  classical
  have hPgrid : P = putnam_2018_b1_grid := putnam_2018_b1_grid_eq_of_hP hP
  constructor
  · rintro ⟨hvP, ⟨Q, R, hQRunion, hQRinter, _hQRcard, hQRsum0, hQRsum1⟩⟩
    have hvBounds : 0 ≤ v 0 ∧ v 0 ≤ 2 ∧ 0 ≤ v 1 ∧ v 1 ≤ 100 := by
      have hvSet : v ∈ (P : Set (Fin 2 → ℤ)) := by simpa using hvP
      rw [hP] at hvSet
      exact hvSet
    have hvGrid : v ∈ putnam_2018_b1_grid := by
      simpa [hPgrid] using hvP
    have hPvdiffGrid : Pvdiff = putnam_2018_b1_grid \ ({v} : Finset (Fin 2 → ℤ)) := by
      rw [hPvdiff, hPgrid]
    have hdisj : Disjoint Q R := by
      rw [Finset.disjoint_iff_inter_eq_empty]
      exact hQRinter
    have htotal0_part : (∑ x ∈ Pvdiff, x 0) = 2 * (∑ x ∈ Q, x 0) := by
      calc
        (∑ x ∈ Pvdiff, x 0) = ∑ x ∈ Q ∪ R, x 0 := by rw [hQRunion]
        _ = (∑ x ∈ Q, x 0) + ∑ x ∈ R, x 0 := by rw [Finset.sum_union hdisj]
        _ = 2 * (∑ x ∈ Q, x 0) := by rw [← hQRsum0]; ring
    have htotal1_part : (∑ x ∈ Pvdiff, x 1) = 2 * (∑ x ∈ Q, x 1) := by
      calc
        (∑ x ∈ Pvdiff, x 1) = ∑ x ∈ Q ∪ R, x 1 := by rw [hQRunion]
        _ = (∑ x ∈ Q, x 1) + ∑ x ∈ R, x 1 := by rw [Finset.sum_union hdisj]
        _ = 2 * (∑ x ∈ Q, x 1) := by rw [← hQRsum1]; ring
    have htotal0_grid : (∑ x ∈ Pvdiff, x 0) = 303 - v 0 := by
      rw [hPvdiffGrid]
      rw [putnam_2018_b1_grid_sum_sdiff_single v hvGrid, putnam_2018_b1_grid_sum_zero]
    have htotal1_grid : (∑ x ∈ Pvdiff, x 1) = 15150 - v 1 := by
      rw [hPvdiffGrid]
      rw [putnam_2018_b1_grid_sum_sdiff_single v hvGrid, putnam_2018_b1_grid_sum_one]
    have hEven0 : Even (303 - v 0) := by
      rw [← htotal0_grid, htotal0_part]
      exact ⟨∑ x ∈ Q, x 0, by ring⟩
    have hv0 : v 0 = 1 := by
      rcases hEven0 with ⟨k, hk⟩
      omega
    have hEven1diff : Even (15150 - v 1) := by
      rw [← htotal1_grid, htotal1_part]
      exact ⟨∑ x ∈ Q, x 1, by ring⟩
    have hv1Even : Even (v 1) := by
      rcases hEven1diff with ⟨k, hk⟩
      refine ⟨7575 - k, ?_⟩
      omega
    change ∃ b : ℤ, 0 ≤ b ∧ b ≤ 100 ∧ Even b ∧ v = ![1, b]
    refine ⟨v 1, hvBounds.2.2.1, hvBounds.2.2.2, hv1Even, ?_⟩
    ext i
    fin_cases i <;> simp [hv0]
  · rintro ⟨b, hb0, hb100, hbEven, rfl⟩
    constructor
    · have hgridMem : putnam_2018_b1_vec 1 b ∈ putnam_2018_b1_grid := by
        rw [putnam_2018_b1_mem_grid]
        simp [putnam_2018_b1_vec]
        omega
      simpa [hPgrid, putnam_2018_b1_vec] using hgridMem
    · have hPvdiffGrid : Pvdiff =
          putnam_2018_b1_grid \ ({putnam_2018_b1_vec 1 b} : Finset (Fin 2 → ℤ)) := by
        rw [hPvdiff, hPgrid]
        congr 1
      rcases putnam_2018_b1_partition b hb0 hb100 hbEven with
        ⟨Q, R, hQRunion, hQRinter, hQRcard, hQRsum0, hQRsum1⟩
      refine ⟨Q, R, hQRunion.trans hPvdiffGrid.symm, hQRinter, hQRcard, hQRsum0, hQRsum1⟩
