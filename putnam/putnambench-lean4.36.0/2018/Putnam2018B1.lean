import Mathlib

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
  ↔ v ∈ (({v : Fin 2 → ℤ | ∃ b : ℤ, 0 ≤ b ∧ b ≤ 100 ∧ Even b ∧ v = ![1, b]}) : Set (Fin 2 → ℤ) ) := by
  classical
  let allCols : Finset ℤ := (Finset.range 101).image (fun n : ℕ => (n : ℤ))
  let evenCols : Finset ℤ := (Finset.range 51).image (fun n : ℕ => (2 * n : ℤ))
  let oddCols : Finset ℤ := (Finset.range 50).image (fun n : ℕ => (2 * n + 1 : ℤ))
  let row : ℤ → Finset ℤ → Finset (Fin 2 → ℤ) := fun a B =>
    B.image (fun b => (![a, b] : Fin 2 → ℤ))
  let Grid : Finset (Fin 2 → ℤ) :=
    (row 0 allCols ∪ row 1 allCols) ∪ row 2 allCols
  let E : Finset (Fin 2 → ℤ) :=
    (row 0 evenCols ∪ row 1 oddCols) ∪ row 2 evenCols
  have hall_mem : ∀ b : ℤ, b ∈ allCols ↔ 0 ≤ b ∧ b ≤ 100 := by
    intro b
    constructor
    · intro hb
      rcases Finset.mem_image.mp hb with ⟨n, hn, rfl⟩
      rw [Finset.mem_range] at hn
      constructor <;> omega
    · intro hb
      refine Finset.mem_image.mpr ⟨b.toNat, ?_, ?_⟩
      · rw [Finset.mem_range]
        have hb0 : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb.1
        omega
      · exact Int.toNat_of_nonneg hb.1
  have heven_mem : ∀ b : ℤ, b ∈ evenCols ↔ 0 ≤ b ∧ b ≤ 100 ∧ Even b := by
    intro b
    constructor
    · intro hb
      rcases Finset.mem_image.mp hb with ⟨n, hn, rfl⟩
      rw [Finset.mem_range] at hn
      constructor
      · omega
      constructor
      · omega
      · rw [even_iff_exists_two_mul]
        exact ⟨(n : ℤ), by ring⟩
    · intro hb
      rcases hb with ⟨hb0, hb100, hbeven⟩
      rw [even_iff_exists_two_mul] at hbeven
      rcases hbeven with ⟨k, hk⟩
      have hk0 : 0 ≤ k := by omega
      refine Finset.mem_image.mpr ⟨k.toNat, ?_, ?_⟩
      · rw [Finset.mem_range]
        have hkNat : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk0
        omega
      · have hkNat : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk0
        omega
  have hodd_mem : ∀ b : ℤ, b ∈ oddCols ↔ 0 ≤ b ∧ b ≤ 100 ∧ Odd b := by
    intro b
    constructor
    · intro hb
      rcases Finset.mem_image.mp hb with ⟨n, hn, rfl⟩
      rw [Finset.mem_range] at hn
      constructor
      · omega
      constructor
      · omega
      · rw [odd_iff_exists_bit1]
        exact ⟨(n : ℤ), by ring⟩
    · intro hb
      rcases hb with ⟨hb0, hb100, hbodd⟩
      rw [odd_iff_exists_bit1] at hbodd
      rcases hbodd with ⟨k, hk⟩
      have hk0 : 0 ≤ k := by omega
      refine Finset.mem_image.mpr ⟨k.toNat, ?_, ?_⟩
      · rw [Finset.mem_range]
        have hkNat : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk0
        omega
      · have hkNat : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk0
        omega
  have hall_card : allCols.card = 101 := by
    dsimp [allCols]
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b h
      exact Int.ofNat_inj.mp h
  have hall_sum : (∑ b ∈ allCols, b) = 5050 := by
    dsimp [allCols]
    rw [Finset.sum_image]
    · norm_num [Finset.sum_range_id]
    · intro a ha b hb h
      exact Int.ofNat_inj.mp h
  have heven_card : evenCols.card = 51 := by
    dsimp [evenCols]
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b h
      norm_num at h ⊢
      omega
  have heven_sum : (∑ b ∈ evenCols, b) = 2550 := by
    dsimp [evenCols]
    rw [Finset.sum_image]
    · norm_num [Finset.sum_range_id, Finset.mul_sum]
    · intro a ha b hb h
      norm_num at h ⊢
      omega
  have hodd_card : oddCols.card = 50 := by
    dsimp [oddCols]
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b h
      norm_num at h ⊢
      omega
  have hodd_sum : (∑ b ∈ oddCols, b) = 2500 := by
    dsimp [oddCols]
    rw [Finset.sum_image]
    · simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      norm_num [Finset.sum_range_id, Finset.mul_sum]
    · intro a ha b hb h
      norm_num at h ⊢
      omega
  have hrow_mem : ∀ {a : ℤ} {B : Finset ℤ} {x : Fin 2 → ℤ},
      x ∈ row a B ↔ x 0 = a ∧ x 1 ∈ B := by
    intro a B x
    dsimp [row]
    constructor
    · intro hx
      rcases Finset.mem_image.mp hx with ⟨b, hb, hxb⟩
      constructor
      · rw [← hxb]
        simp
      · rw [← hxb]
        simpa using hb
    · intro hx
      rcases hx with ⟨hx0, hx1⟩
      refine Finset.mem_image.mpr ⟨x 1, hx1, ?_⟩
      ext i
      fin_cases i <;> simp [hx0]
  have hrow_card : ∀ (a : ℤ) (B : Finset ℤ), (row a B).card = B.card := by
    intro a B
    dsimp [row]
    rw [Finset.card_image_of_injective]
    intro b c h
    have h1 := congr_fun h 1
    simpa using h1
  have hrow_sum0 : ∀ (a : ℤ) (B : Finset ℤ), (∑ x ∈ row a B, x 0) = B.card * a := by
    intro a B
    dsimp [row]
    rw [Finset.sum_image]
    · simp [Finset.sum_const, mul_comm]
    · intro b hb c hc h
      have h1 := congr_fun h 1
      simpa using h1
  have hrow_sum1 : ∀ (a : ℤ) (B : Finset ℤ), (∑ x ∈ row a B, x 1) = ∑ b ∈ B, b := by
    intro a B
    dsimp [row]
    rw [Finset.sum_image]
    · simp
    · intro b hb c hc h
      have h1 := congr_fun h 1
      simpa using h1
  have hrow_disjoint : ∀ {a c : ℤ} {B C : Finset ℤ}, a ≠ c → Disjoint (row a B) (row c C) := by
    intro a c B C hac
    rw [Finset.disjoint_left]
    intro x hx hxc
    exact hac ((hrow_mem.mp hx).1.symm.trans (hrow_mem.mp hxc).1)
  have hGrid_disj01 : Disjoint (row 0 allCols) (row 1 allCols) :=
    hrow_disjoint (by norm_num : (0 : ℤ) ≠ 1)
  have hGrid_disj012 : Disjoint (row 0 allCols ∪ row 1 allCols) (row 2 allCols) := by
    rw [Finset.disjoint_left]
    intro x hx hx2
    rcases Finset.mem_union.mp hx with hx0 | hx1
    · exact (by norm_num : (0 : ℤ) ≠ 2) ((hrow_mem.mp hx0).1.symm.trans (hrow_mem.mp hx2).1)
    · exact (by norm_num : (1 : ℤ) ≠ 2) ((hrow_mem.mp hx1).1.symm.trans (hrow_mem.mp hx2).1)
  have hGrid_eq_P : Grid = P := by
    ext x
    constructor
    · intro hx
      change x ∈ (P : Set (Fin 2 → ℤ))
      rw [hP]
      dsimp [Grid] at hx
      rcases Finset.mem_union.mp hx with hx01 | hx2
      · rcases Finset.mem_union.mp hx01 with hx0 | hx1
        · have hxm := hrow_mem.mp hx0
          have hb := (hall_mem (x 1)).mp hxm.2
          exact ⟨by omega, by omega, hb.1, hb.2⟩
        · have hxm := hrow_mem.mp hx1
          have hb := (hall_mem (x 1)).mp hxm.2
          exact ⟨by omega, by omega, hb.1, hb.2⟩
      · have hxm := hrow_mem.mp hx2
        have hb := (hall_mem (x 1)).mp hxm.2
        exact ⟨by omega, by omega, hb.1, hb.2⟩
    · intro hxP
      have hxPset : x ∈ (P : Set (Fin 2 → ℤ)) := hxP
      rw [hP] at hxPset
      rcases hxPset with ⟨hx00, hx02, hx10, hx1100⟩
      have hx0cases : x 0 = 0 ∨ x 0 = 1 ∨ x 0 = 2 := by omega
      dsimp [Grid]
      rcases hx0cases with hx0 | hx0 | hx0
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
          (Or.inl (hrow_mem.mpr ⟨hx0, (hall_mem (x 1)).mpr ⟨hx10, hx1100⟩⟩))))
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
          (Or.inr (hrow_mem.mpr ⟨hx0, (hall_mem (x 1)).mpr ⟨hx10, hx1100⟩⟩))))
      · exact Finset.mem_union.mpr
          (Or.inr (hrow_mem.mpr ⟨hx0, (hall_mem (x 1)).mpr ⟨hx10, hx1100⟩⟩))
  have hPcard : P.card = 303 := by
    rw [← hGrid_eq_P]
    dsimp [Grid]
    rw [Finset.card_union_of_disjoint hGrid_disj012,
      Finset.card_union_of_disjoint hGrid_disj01, hrow_card, hrow_card, hrow_card,
      hall_card]
  have hPsum0 : (∑ x ∈ P, x 0) = 303 := by
    rw [← hGrid_eq_P]
    dsimp [Grid]
    rw [Finset.sum_union hGrid_disj012, Finset.sum_union hGrid_disj01,
      hrow_sum0, hrow_sum0, hrow_sum0, hall_card]
    norm_num
  have hPsum1 : (∑ x ∈ P, x 1) = 15150 := by
    rw [← hGrid_eq_P]
    dsimp [Grid]
    rw [Finset.sum_union hGrid_disj012, Finset.sum_union hGrid_disj01,
      hrow_sum1, hrow_sum1, hrow_sum1, hall_sum]
    norm_num
  have hE_disj01 : Disjoint (row 0 evenCols) (row 1 oddCols) :=
    hrow_disjoint (by norm_num : (0 : ℤ) ≠ 1)
  have hE_disj012 : Disjoint (row 0 evenCols ∪ row 1 oddCols) (row 2 evenCols) := by
    rw [Finset.disjoint_left]
    intro x hx hx2
    rcases Finset.mem_union.mp hx with hx0 | hx1
    · exact (by norm_num : (0 : ℤ) ≠ 2) ((hrow_mem.mp hx0).1.symm.trans (hrow_mem.mp hx2).1)
    · exact (by norm_num : (1 : ℤ) ≠ 2) ((hrow_mem.mp hx1).1.symm.trans (hrow_mem.mp hx2).1)
  have hEcard : E.card = 152 := by
    dsimp [E]
    rw [Finset.card_union_of_disjoint hE_disj012,
      Finset.card_union_of_disjoint hE_disj01, hrow_card, hrow_card, hrow_card,
      heven_card, hodd_card]
  have hEsum0 : (∑ x ∈ E, x 0) = 152 := by
    dsimp [E]
    rw [Finset.sum_union hE_disj012, Finset.sum_union hE_disj01,
      hrow_sum0, hrow_sum0, hrow_sum0, heven_card, hodd_card]
    norm_num
  have hEsum1 : (∑ x ∈ E, x 1) = 7600 := by
    dsimp [E]
    rw [Finset.sum_union hE_disj012, Finset.sum_union hE_disj01,
      hrow_sum1, hrow_sum1, hrow_sum1, heven_sum, hodd_sum]
    norm_num
  have hE_subset_P : E ⊆ P := by
    intro x hx
    rw [← hGrid_eq_P]
    dsimp [E, Grid] at hx ⊢
    rcases Finset.mem_union.mp hx with hx01 | hx2
    · rcases Finset.mem_union.mp hx01 with hx0 | hx1
      · have hxm := hrow_mem.mp hx0
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
          (Or.inl (hrow_mem.mpr ⟨hxm.1, (hall_mem (x 1)).mpr
            ⟨((heven_mem (x 1)).mp hxm.2).1, ((heven_mem (x 1)).mp hxm.2).2.1⟩⟩))))
      · have hxm := hrow_mem.mp hx1
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
          (Or.inr (hrow_mem.mpr ⟨hxm.1, (hall_mem (x 1)).mpr
            ⟨((hodd_mem (x 1)).mp hxm.2).1, ((hodd_mem (x 1)).mp hxm.2).2.1⟩⟩))))
    · have hxm := hrow_mem.mp hx2
      exact Finset.mem_union.mpr (Or.inr (hrow_mem.mpr ⟨hxm.1, (hall_mem (x 1)).mpr
        ⟨((heven_mem (x 1)).mp hxm.2).1, ((heven_mem (x 1)).mp hxm.2).2.1⟩⟩))
  have finish_partition : ∀ (c : ℤ) (Q : Finset (Fin 2 → ℤ)),
      Q ⊆ Pvdiff → Pvdiff.card = 302 →
      (∑ x ∈ Pvdiff, x 0) = 302 →
      (∑ x ∈ Pvdiff, x 1) = 15150 - 2 * c →
      Q.card = 151 → (∑ x ∈ Q, x 0) = 151 →
      (∑ x ∈ Q, x 1) = 7575 - c →
      ∃ Q' R : Finset (Fin 2 → ℤ),
        (Q' ∪ R = Pvdiff) ∧ (Q' ∩ R = ∅) ∧ (Q'.card = R.card) ∧
        (∑ q ∈ Q', q 0 = ∑ r ∈ R, r 0) ∧
        (∑ q ∈ Q', q 1 = ∑ r ∈ R, r 1) := by
    intro c Q hQsub hTcard hTsum0 hTsum1 hQcard hQsum0 hQsum1
    refine ⟨Q, Pvdiff \ Q, ?_, ?_, ?_, ?_, ?_⟩
    · exact Finset.union_sdiff_of_subset hQsub
    · exact Finset.inter_sdiff_self Q Pvdiff
    · rw [Finset.card_sdiff_of_subset hQsub, hTcard, hQcard]
    · have hs := Finset.sum_sdiff (s₁ := Q) (s₂ := Pvdiff) (f := fun x => x 0) hQsub
      have hs' : (∑ x ∈ Pvdiff \ Q, x 0) + 151 = 302 := by
        simpa [hTsum0, hQsum0] using hs
      have hq : (∑ q ∈ Q, q 0) = 151 := hQsum0
      omega
    · have hs := Finset.sum_sdiff (s₁ := Q) (s₂ := Pvdiff) (f := fun x => x 1) hQsub
      have hs' : (∑ x ∈ Pvdiff \ Q, x 1) + (7575 - c) = 15150 - 2 * c := by
        simpa [hTsum1, hQsum1] using hs
      have hq : (∑ q ∈ Q, q 1) = 7575 - c := hQsum1
      omega
  constructor
  · intro hleft
    rcases hleft with ⟨hvP, Q, R, hUnion, hInter, hCard, hSum0, hSum1⟩
    have hvBounds : 0 ≤ v 0 ∧ v 0 ≤ 2 ∧ 0 ≤ v 1 ∧ v 1 ≤ 100 := by
      have hvSet : v ∈ (P : Set (Fin 2 → ℤ)) := hvP
      rw [hP] at hvSet
      exact hvSet
    have hdisj : Disjoint Q R := by
      rw [Finset.disjoint_iff_inter_eq_empty]
      exact hInter
    have hPvdiff_sum0_twice : (∑ x ∈ Pvdiff, x 0) = 2 * (∑ q ∈ Q, q 0) := by
      calc
        (∑ x ∈ Pvdiff, x 0) = ∑ x ∈ Q ∪ R, x 0 := by rw [← hUnion]
        _ = (∑ q ∈ Q, q 0) + (∑ r ∈ R, r 0) := Finset.sum_union hdisj
        _ = 2 * (∑ q ∈ Q, q 0) := by rw [← hSum0]; ring
    have hPvdiff_sum1_twice : (∑ x ∈ Pvdiff, x 1) = 2 * (∑ q ∈ Q, q 1) := by
      calc
        (∑ x ∈ Pvdiff, x 1) = ∑ x ∈ Q ∪ R, x 1 := by rw [← hUnion]
        _ = (∑ q ∈ Q, q 1) + (∑ r ∈ R, r 1) := Finset.sum_union hdisj
        _ = 2 * (∑ q ∈ Q, q 1) := by rw [← hSum1]; ring
    have hsingleton_subset : ({v} : Finset (Fin 2 → ℤ)) ⊆ P := by
      intro x hx
      have hxv : x = v := by simpa using hx
      simpa [hxv] using hvP
    have hdiff0 : (∑ x ∈ Pvdiff, x 0) + v 0 = 303 := by
      rw [hPvdiff]
      have hs := Finset.sum_sdiff (s₁ := ({v} : Finset (Fin 2 → ℤ))) (s₂ := P)
        (f := fun x => x 0) hsingleton_subset
      simpa [Finset.sum_singleton, hPsum0] using hs
    have hdiff1 : (∑ x ∈ Pvdiff, x 1) + v 1 = 15150 := by
      rw [hPvdiff]
      have hs := Finset.sum_sdiff (s₁ := ({v} : Finset (Fin 2 → ℤ))) (s₂ := P)
        (f := fun x => x 1) hsingleton_subset
      simpa [Finset.sum_singleton, hPsum1] using hs
    let k0 : ℤ := ∑ q ∈ Q, q 0
    have hk0 : (∑ x ∈ Pvdiff, x 0) = 2 * k0 := hPvdiff_sum0_twice
    have hv0 : v 0 = 1 := by omega
    let k1 : ℤ := ∑ q ∈ Q, q 1
    have hk1 : (∑ x ∈ Pvdiff, x 1) = 2 * k1 := hPvdiff_sum1_twice
    have hv1even : Even (v 1) := by
      rw [even_iff_exists_two_mul]
      use 7575 - k1
      omega
    refine ⟨v 1, hvBounds.2.2.1, hvBounds.2.2.2, hv1even, ?_⟩
    ext i
    fin_cases i <;> simp [hv0]
  · intro hright
    rcases hright with ⟨b, hb0, hb100, hbeven, hvEq⟩
    subst v
    rw [even_iff_exists_two_mul] at hbeven
    rcases hbeven with ⟨c, hbEq⟩
    subst b
    have hc0 : 0 ≤ c := by omega
    have hc50 : c ≤ 50 := by omega
    have hvP : (![1, 2 * c] : Fin 2 → ℤ) ∈ P := by
      rw [← hGrid_eq_P]
      dsimp [Grid]
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inr (hrow_mem.mpr ⟨by simp, (hall_mem (2 * c)).mpr ⟨by omega, by omega⟩⟩))))
    constructor
    · exact hvP
    · have hsubv : ({(![1, 2 * c] : Fin 2 → ℤ)} : Finset (Fin 2 → ℤ)) ⊆ P := by
        intro x hx
        have hxv : x = (![1, 2 * c] : Fin 2 → ℤ) := by simpa using hx
        simpa [hxv] using hvP
      have hTcard : Pvdiff.card = 302 := by
        rw [hPvdiff, Finset.card_sdiff_of_subset hsubv, hPcard]
        simp
      have hTsum0 : (∑ x ∈ Pvdiff, x 0) = 302 := by
        rw [hPvdiff]
        have hs := Finset.sum_sdiff
          (s₁ := ({(![1, 2 * c] : Fin 2 → ℤ)} : Finset (Fin 2 → ℤ))) (s₂ := P)
          (f := fun x => x 0) hsubv
        have hs' : (∑ x ∈ P \ ({(![1, 2 * c] : Fin 2 → ℤ)} : Finset (Fin 2 → ℤ)), x 0) + 1 = 303 := by
          simpa [hPsum0] using hs
        omega
      have hTsum1 : (∑ x ∈ Pvdiff, x 1) = 15150 - 2 * c := by
        rw [hPvdiff]
        have hs := Finset.sum_sdiff
          (s₁ := ({(![1, 2 * c] : Fin 2 → ℤ)} : Finset (Fin 2 → ℤ))) (s₂ := P)
          (f := fun x => x 1) hsubv
        have hs' : (∑ x ∈ P \ ({(![1, 2 * c] : Fin 2 → ℤ)} : Finset (Fin 2 → ℤ)), x 1) + 2 * c = 15150 := by
          simpa [hPsum1] using hs
        omega
      have hvNotE : (![1, 2 * c] : Fin 2 → ℤ) ∉ E := by
        intro hvE
        dsimp [E] at hvE
        rcases Finset.mem_union.mp hvE with hv01 | hv2
        · rcases Finset.mem_union.mp hv01 with hv0 | hv1
          · have h0 := (hrow_mem.mp hv0).1
            norm_num at h0
          · have hOdd := ((hodd_mem (2 * c)).mp (hrow_mem.mp hv1).2).2.2
            have hEven : Even (2 * c) := by
              rw [even_iff_exists_two_mul]
              exact ⟨c, by ring⟩
            exact (Int.not_even_iff_odd.mpr hOdd) hEven
        · have h2 := (hrow_mem.mp hv2).1
          norm_num at h2
      by_cases hce : Even c
      · let w : Fin 2 → ℤ := ![1, 25 + c]
        let Q : Finset (Fin 2 → ℤ) := E \ ({w} : Finset (Fin 2 → ℤ))
        have hwE : w ∈ E := by
          have htOdd : Odd (25 + c) := by
            rw [even_iff_exists_two_mul] at hce
            rcases hce with ⟨d, hd⟩
            rw [odd_iff_exists_bit1]
            use 12 + d
            omega
          have htMem : 25 + c ∈ oddCols :=
            (hodd_mem (25 + c)).mpr ⟨by omega, by omega, htOdd⟩
          dsimp [E, w]
          exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
            (Or.inr (hrow_mem.mpr ⟨by simp, htMem⟩))))
        have hQsub : Q ⊆ Pvdiff := by
          rw [hPvdiff]
          intro x hx
          have hxE : x ∈ E := (Finset.mem_sdiff.mp hx).1
          refine Finset.mem_sdiff.mpr ⟨hE_subset_P hxE, ?_⟩
          · intro hxSingle
            have hxv : x = (![1, 2 * c] : Fin 2 → ℤ) := by simpa using hxSingle
            exact hvNotE (by simpa [hxv] using hxE)
        have hwSub : ({w} : Finset (Fin 2 → ℤ)) ⊆ E := by
          intro x hx
          have hxw : x = w := by simpa using hx
          simpa [hxw] using hwE
        have hQcard : Q.card = 151 := by
          dsimp [Q]
          rw [Finset.card_sdiff_of_subset hwSub, hEcard]
          simp
        have hQsum0 : (∑ x ∈ Q, x 0) = 151 := by
          have hs := Finset.sum_sdiff (s₁ := ({w} : Finset (Fin 2 → ℤ))) (s₂ := E)
            (f := fun x => x 0) hwSub
          have hs' : (∑ x ∈ Q, x 0) + 1 = 152 := by
            simpa [Q, w, hEsum0] using hs
          omega
        have hQsum1 : (∑ x ∈ Q, x 1) = 7575 - c := by
          have hs := Finset.sum_sdiff (s₁ := ({w} : Finset (Fin 2 → ℤ))) (s₂ := E)
            (f := fun x => x 1) hwSub
          have hs' : (∑ x ∈ Q, x 1) + (25 + c) = 7600 := by
            simpa [Q, w, hEsum1] using hs
          omega
        exact finish_partition c Q hQsub hTcard hTsum0 hTsum1 hQcard hQsum0 hQsum1
      · let p : Fin 2 → ℤ := ![0, 0]
        let r : Fin 2 → ℤ := ![2, 25 + c]
        let u : Fin 2 → ℤ := ![1, 0]
        let Q : Finset (Fin 2 → ℤ) :=
          ((E \ ({p} : Finset (Fin 2 → ℤ))) \ ({r} : Finset (Fin 2 → ℤ))) ∪
            ({u} : Finset (Fin 2 → ℤ))
        have hcOdd : Odd c := Int.not_even_iff_odd.mp hce
        have hpE : p ∈ E := by
          have h0mem : (0 : ℤ) ∈ evenCols :=
            (heven_mem 0).mpr ⟨by norm_num, by norm_num, by norm_num⟩
          dsimp [E, p]
          exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
            (Or.inl (hrow_mem.mpr ⟨by simp, h0mem⟩))))
        have hrE : r ∈ E := by
          have htEven : Even (25 + c) := by
            rw [odd_iff_exists_bit1] at hcOdd
            rcases hcOdd with ⟨d, hd⟩
            rw [even_iff_exists_two_mul]
            use 13 + d
            omega
          have htMem : 25 + c ∈ evenCols :=
            (heven_mem (25 + c)).mpr ⟨by omega, by omega, htEven⟩
          dsimp [E, r]
          exact Finset.mem_union.mpr (Or.inr (hrow_mem.mpr ⟨by simp, htMem⟩))
        have huNotE : u ∉ E := by
          intro huE
          dsimp [E, u] at huE
          rcases Finset.mem_union.mp huE with hu01 | hu2
          · rcases Finset.mem_union.mp hu01 with hu0 | hu1
            · have h0 := (hrow_mem.mp hu0).1
              norm_num at h0
            · have hOdd := ((hodd_mem 0).mp (hrow_mem.mp hu1).2).2.2
              exact (Int.not_even_iff_odd.mpr hOdd) (by norm_num : Even (0 : ℤ))
          · have h2 := (hrow_mem.mp hu2).1
            norm_num at h2
        have hcNonzero : c ≠ 0 := by
          intro hc
          apply hce
          rw [hc]
          norm_num
        have huP : u ∈ P := by
          rw [← hGrid_eq_P]
          dsimp [Grid, u]
          exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
            (Or.inr (hrow_mem.mpr ⟨by simp, (hall_mem 0).mpr ⟨by norm_num, by norm_num⟩⟩))))
        have huNeV : u ≠ (![1, 2 * c] : Fin 2 → ℤ) := by
          intro h
          have h1 := congr_fun h 1
          simp [u] at h1
          omega
        have hQsub : Q ⊆ Pvdiff := by
          rw [hPvdiff]
          intro x hx
          dsimp [Q] at hx
          rcases Finset.mem_union.mp hx with hxE2 | hxU
          · have hxE : x ∈ E := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxE2).1).1
            refine Finset.mem_sdiff.mpr ⟨hE_subset_P hxE, ?_⟩
            · intro hxSingle
              have hxv : x = (![1, 2 * c] : Fin 2 → ℤ) := by simpa using hxSingle
              exact hvNotE (by simpa [hxv] using hxE)
          · have hxu : x = u := by simpa using hxU
            rw [hxu]
            exact Finset.mem_sdiff.mpr ⟨huP, by simpa [u] using huNeV⟩
        have hpSub : ({p} : Finset (Fin 2 → ℤ)) ⊆ E := by
          intro x hx
          have hxp : x = p := by simpa using hx
          simpa [hxp] using hpE
        have hpr : r ≠ p := by
          intro h
          have h0 := congr_fun h 0
          simp [p, r] at h0
        have hrE1 : r ∈ E \ ({p} : Finset (Fin 2 → ℤ)) :=
          Finset.mem_sdiff.mpr ⟨hrE, by simpa [p] using hpr⟩
        have hrSub : ({r} : Finset (Fin 2 → ℤ)) ⊆ E \ ({p} : Finset (Fin 2 → ℤ)) := by
          intro x hx
          have hxr : x = r := by simpa using hx
          simpa [hxr] using hrE1
        have huNotE2 : u ∉ (E \ ({p} : Finset (Fin 2 → ℤ))) \ ({r} : Finset (Fin 2 → ℤ)) := by
          intro hu
          exact huNotE (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hu).1).1
        have hdisjQ : Disjoint ((E \ ({p} : Finset (Fin 2 → ℤ))) \ ({r} : Finset (Fin 2 → ℤ)))
            ({u} : Finset (Fin 2 → ℤ)) := by
          rw [Finset.disjoint_left]
          intro x hx hxU
          have hxu : x = u := by simpa using hxU
          exact huNotE2 (by simpa [hxu] using hx)
        have hQcard : Q.card = 151 := by
          dsimp [Q]
          rw [Finset.card_union_of_disjoint hdisjQ, Finset.card_sdiff_of_subset hrSub,
            Finset.card_sdiff_of_subset hpSub, hEcard]
          simp
        have hQsum0 : (∑ x ∈ Q, x 0) = 151 := by
          have hs1 := Finset.sum_sdiff (s₁ := ({p} : Finset (Fin 2 → ℤ))) (s₂ := E)
            (f := fun x => x 0) hpSub
          have hp0sum : (∑ x ∈ ({p} : Finset (Fin 2 → ℤ)), x 0) = 0 := by
            rw [Finset.sum_singleton]
            rfl
          have hEp0 : (∑ x ∈ E \ ({p} : Finset (Fin 2 → ℤ)), x 0) = 152 := by
            have hraw : (∑ x ∈ E \ ({p} : Finset (Fin 2 → ℤ)), x 0) +
                (∑ x ∈ ({p} : Finset (Fin 2 → ℤ)), x 0) = 152 :=
              hs1.trans hEsum0
            have hraw' : (∑ x ∈ E \ ({p} : Finset (Fin 2 → ℤ)), x 0) + 0 = 152 := by
              simpa [hp0sum] using hraw
            simpa using hraw'
          have hs2 := Finset.sum_sdiff (s₁ := ({r} : Finset (Fin 2 → ℤ)))
            (s₂ := E \ ({p} : Finset (Fin 2 → ℤ))) (f := fun x => x 0) hrSub
          have hr0sum : (∑ x ∈ ({r} : Finset (Fin 2 → ℤ)), x 0) = 2 := by
            rw [Finset.sum_singleton]
            rfl
          have hEpr0 : (∑ x ∈ (E \ ({p} : Finset (Fin 2 → ℤ))) \
              ({r} : Finset (Fin 2 → ℤ)), x 0) = 150 := by
            have hraw : (∑ x ∈ (E \ ({p} : Finset (Fin 2 → ℤ))) \
                ({r} : Finset (Fin 2 → ℤ)), x 0) +
                (∑ x ∈ ({r} : Finset (Fin 2 → ℤ)), x 0) = 152 :=
              hs2.trans hEp0
            have hraw' : (∑ x ∈ (E \ ({p} : Finset (Fin 2 → ℤ))) \
                ({r} : Finset (Fin 2 → ℤ)), x 0) + 2 = 152 := by
              simpa [hr0sum] using hraw
            calc
              (∑ x ∈ (E \ ({p} : Finset (Fin 2 → ℤ))) \
                  ({r} : Finset (Fin 2 → ℤ)), x 0) = 152 - 2 :=
                eq_sub_of_add_eq hraw'
              _ = 150 := by norm_num
          have hu0sum : (∑ x ∈ ({u} : Finset (Fin 2 → ℤ)), x 0) = 1 := by
            rw [Finset.sum_singleton]
            rfl
          have hsumQ : (∑ x ∈ Q, x 0) =
              (∑ x ∈ (E \ ({p} : Finset (Fin 2 → ℤ))) \
                ({r} : Finset (Fin 2 → ℤ)), x 0) +
                (∑ x ∈ ({u} : Finset (Fin 2 → ℤ)), x 0) := by
            dsimp [Q]
            exact Finset.sum_union hdisjQ
          calc
            (∑ x ∈ Q, x 0)
                = (∑ x ∈ (E \ ({p} : Finset (Fin 2 → ℤ))) \
                    ({r} : Finset (Fin 2 → ℤ)), x 0) +
                    (∑ x ∈ ({u} : Finset (Fin 2 → ℤ)), x 0) := hsumQ
            _ = 150 + 1 := by rw [hEpr0, hu0sum]
            _ = 151 := by norm_num
        have hQsum1 : (∑ x ∈ Q, x 1) = 7575 - c := by
          have hs1 := Finset.sum_sdiff (s₁ := ({p} : Finset (Fin 2 → ℤ))) (s₂ := E)
            (f := fun x => x 1) hpSub
          have hp1sum : (∑ x ∈ ({p} : Finset (Fin 2 → ℤ)), x 1) = 0 := by
            rw [Finset.sum_singleton]
            rfl
          have hEp1 : (∑ x ∈ E \ ({p} : Finset (Fin 2 → ℤ)), x 1) = 7600 := by
            have hraw : (∑ x ∈ E \ ({p} : Finset (Fin 2 → ℤ)), x 1) +
                (∑ x ∈ ({p} : Finset (Fin 2 → ℤ)), x 1) = 7600 :=
              hs1.trans hEsum1
            have hraw' : (∑ x ∈ E \ ({p} : Finset (Fin 2 → ℤ)), x 1) + 0 = 7600 := by
              simpa [hp1sum] using hraw
            simpa using hraw'
          have hs2 := Finset.sum_sdiff (s₁ := ({r} : Finset (Fin 2 → ℤ)))
            (s₂ := E \ ({p} : Finset (Fin 2 → ℤ))) (f := fun x => x 1) hrSub
          have hr1sum : (∑ x ∈ ({r} : Finset (Fin 2 → ℤ)), x 1) = 25 + c := by
            rw [Finset.sum_singleton]
            rfl
          have hEpr1 : (∑ x ∈ (E \ ({p} : Finset (Fin 2 → ℤ))) \
              ({r} : Finset (Fin 2 → ℤ)), x 1) = 7575 - c := by
            have hraw : (∑ x ∈ (E \ ({p} : Finset (Fin 2 → ℤ))) \
                ({r} : Finset (Fin 2 → ℤ)), x 1) +
                (∑ x ∈ ({r} : Finset (Fin 2 → ℤ)), x 1) = 7600 :=
              hs2.trans hEp1
            have hraw' : (∑ x ∈ (E \ ({p} : Finset (Fin 2 → ℤ))) \
                ({r} : Finset (Fin 2 → ℤ)), x 1) + (25 + c) = 7600 := by
              simpa [hr1sum] using hraw
            calc
              (∑ x ∈ (E \ ({p} : Finset (Fin 2 → ℤ))) \
                  ({r} : Finset (Fin 2 → ℤ)), x 1) = 7600 - (25 + c) :=
                eq_sub_of_add_eq hraw'
              _ = 7575 - c := by ring
          have hu1sum : (∑ x ∈ ({u} : Finset (Fin 2 → ℤ)), x 1) = 0 := by
            rw [Finset.sum_singleton]
            rfl
          have hsumQ : (∑ x ∈ Q, x 1) =
              (∑ x ∈ (E \ ({p} : Finset (Fin 2 → ℤ))) \
                ({r} : Finset (Fin 2 → ℤ)), x 1) +
                (∑ x ∈ ({u} : Finset (Fin 2 → ℤ)), x 1) := by
            dsimp [Q]
            exact Finset.sum_union hdisjQ
          calc
            (∑ x ∈ Q, x 1)
                = (∑ x ∈ (E \ ({p} : Finset (Fin 2 → ℤ))) \
                    ({r} : Finset (Fin 2 → ℤ)), x 1) +
                    (∑ x ∈ ({u} : Finset (Fin 2 → ℤ)), x 1) := hsumQ
            _ = (7575 - c) + 0 := by rw [hEpr1, hu1sum]
            _ = 7575 - c := by rw [add_zero]
        exact finish_partition c Q hQsub hTcard hTsum0 hTsum1 hQcard hQsum0 hQsum1
