import Mathlib

open Nat Topology Filter

private lemma putnam_2023_b6_tsum_to_finite (m d e : ℕ) (hd : 0 < d) (he : 0 < e) :
    (∑' a : ℕ, ∑' b : ℕ,
      if (a : ℤ) * (d : ℤ) + (b : ℤ) * (e : ℤ) = (m + 1 : ℤ) then (1 : ℤ) else 0)
    = ∑ a ∈ Finset.range (m + 2), ∑ b ∈ Finset.range (m + 2),
      if a * d + b * e = m + 1 then (1 : ℤ) else 0 := by
  classical
  have hzeroA : ∀ a ∉ Finset.range (m + 2),
      (∑' b : ℕ,
        if (a : ℤ) * (d : ℤ) + (b : ℤ) * (e : ℤ) = (m + 1 : ℤ) then (1 : ℤ) else 0) = 0 := by
    intro a ha
    rw [tsum_eq_sum (s := (∅ : Finset ℕ))]
    · simp
    · intro b _hb
      have hge : m + 2 ≤ a := by
        rw [Finset.mem_range, not_lt] at ha
        exact ha
      have hgt : m + 1 < a * d + b * e := by
        have hle : a ≤ a * d := Nat.le_mul_of_pos_right a hd
        omega
      have hne : ¬ (a : ℤ) * (d : ℤ) + (b : ℤ) * (e : ℤ) = (m + 1 : ℤ) := by
        intro h
        have hn : a * d + b * e = m + 1 := by exact_mod_cast h
        omega
      simp [hne]
  calc
    (∑' a : ℕ, ∑' b : ℕ,
      if (a : ℤ) * (d : ℤ) + (b : ℤ) * (e : ℤ) = (m + 1 : ℤ) then (1 : ℤ) else 0)
        = ∑ a ∈ Finset.range (m + 2), (∑' b : ℕ,
      if (a : ℤ) * (d : ℤ) + (b : ℤ) * (e : ℤ) = (m + 1 : ℤ) then (1 : ℤ) else 0) := by
            exact tsum_eq_sum hzeroA
    _ = ∑ a ∈ Finset.range (m + 2), ∑ b ∈ Finset.range (m + 2),
      if (a : ℤ) * (d : ℤ) + (b : ℤ) * (e : ℤ) = (m + 1 : ℤ) then (1 : ℤ) else 0 := by
        apply Finset.sum_congr rfl
        intro a _ha
        rw [tsum_eq_sum (s := Finset.range (m + 2))]
        intro b hb
        have hge : m + 2 ≤ b := by
          rw [Finset.mem_range, not_lt] at hb
          exact hb
        have hgt : m + 1 < a * d + b * e := by
          have hle : b ≤ b * e := Nat.le_mul_of_pos_right b he
          omega
        have hne : ¬ (a : ℤ) * (d : ℤ) + (b : ℤ) * (e : ℤ) = (m + 1 : ℤ) := by
          intro h
          have hn : a * d + b * e = m + 1 := by exact_mod_cast h
          omega
        simp [hne]
    _ = ∑ a ∈ Finset.range (m + 2), ∑ b ∈ Finset.range (m + 2),
      if a * d + b * e = m + 1 then (1 : ℤ) else 0 := by
        apply Finset.sum_congr rfl
        intro a _ha
        apply Finset.sum_congr rfl
        intro b _hb
        by_cases h : a * d + b * e = m + 1
        · have hz : (a : ℤ) * (d : ℤ) + (b : ℤ) * (e : ℤ) = (m + 1 : ℤ) := by exact_mod_cast h
          simp [h, hz]
        · have hne : ¬ (a : ℤ) * (d : ℤ) + (b : ℤ) * (e : ℤ) = (m + 1 : ℤ) := by
            intro hz
            exact h (by exact_mod_cast hz)
          simp [h, hne]

private lemma putnam_2023_b6_finite_count_bij (m d e : ℕ) (hd : 0 < d) (he : 0 < e) :
    (∑ a ∈ Finset.range (m + 2), ∑ b ∈ Finset.range (m + 2),
      if a * d + b * e = m + 1 then (1 : ℤ) else 0)
    = ∑ p ∈ Finset.range (m + 2),
      if d ∣ p ∧ e ∣ (m + 1 - p) then (1 : ℤ) else 0 := by
  classical
  rw [← Finset.sum_product (s := Finset.range (m + 2)) (t := Finset.range (m + 2))
    (f := fun ab : ℕ × ℕ => if ab.1 * d + ab.2 * e = m + 1 then (1 : ℤ) else 0)]
  rw [Finset.sum_boole, Finset.sum_boole]
  norm_cast
  let A := Finset.range (m + 2)
  let sols := (A ×ˢ A).filter (fun ab : ℕ × ℕ => ab.1 * d + ab.2 * e = m + 1)
  let ps := A.filter (fun p : ℕ => d ∣ p ∧ e ∣ (m + 1 - p))
  change sols.card = ps.card
  refine Finset.card_bij (fun ab _hab => ab.1 * d) ?hi ?hinj ?hsurj
  · intro ab hab
    dsimp [sols, ps, A] at hab ⊢
    rcases Finset.mem_filter.mp hab with ⟨habA, hsol⟩
    rcases Finset.mem_product.mp habA with ⟨_haA, _hbA⟩
    apply Finset.mem_filter.mpr
    constructor
    · rw [Finset.mem_range]
      have hle : ab.1 * d ≤ m + 1 := by omega
      omega
    · constructor
      · exact ⟨ab.1, by rw [mul_comm]⟩
      · use ab.2
        have hle : ab.1 * d ≤ m + 1 := by omega
        apply (Nat.sub_eq_iff_eq_add hle).2
        simpa [mul_comm, add_comm, add_left_comm] using hsol.symm
  · intro ab1 hab1 ab2 hab2 hmap
    dsimp [sols, A] at hab1 hab2
    rcases Finset.mem_filter.mp hab1 with ⟨_habA1, hsol1⟩
    rcases Finset.mem_filter.mp hab2 with ⟨_habA2, hsol2⟩
    change ab1.1 * d = ab2.1 * d at hmap
    have ha : ab1.1 = ab2.1 := Nat.mul_right_cancel hd hmap
    have hbmul : ab1.2 * e = ab2.2 * e := by omega
    have hb : ab1.2 = ab2.2 := Nat.mul_right_cancel he hbmul
    exact Prod.ext ha hb
  · intro p hp
    dsimp [ps, sols, A] at hp ⊢
    rcases Finset.mem_filter.mp hp with ⟨hpA, hpdiv, hediv⟩
    rcases hpdiv with ⟨a, ha⟩
    rcases hediv with ⟨b, hb⟩
    have hp_le : p ≤ m + 1 := by
      rw [Finset.mem_range] at hpA
      omega
    refine ⟨(a, b), ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      constructor
      · apply Finset.mem_product.mpr
        constructor
        · rw [Finset.mem_range]
          have ha_le : a ≤ m + 1 := by
            calc
              a ≤ d * a := Nat.le_mul_of_pos_left a hd
              _ = p := ha.symm
              _ ≤ m + 1 := hp_le
          omega
        · rw [Finset.mem_range]
          have hb_le : b ≤ m + 1 := by
            calc
              b ≤ e * b := Nat.le_mul_of_pos_left b he
              _ = m + 1 - p := hb.symm
              _ ≤ m + 1 := Nat.sub_le _ _
          omega
      · rw [mul_comm a d, mul_comm b e, ← ha, ← hb, Nat.add_sub_of_le hp_le]
    · rw [mul_comm a d, ← ha]

private lemma putnam_2023_b6_range_split (m d e : ℕ) :
    (∑ p ∈ Finset.range (m + 2),
      if d ∣ p ∧ e ∣ (m + 1 - p) then (1 : ℤ) else 0)
    = (if e ∣ (m + 1) then (1 : ℤ) else 0)
      + (∑ p : Fin m,
          if d ∣ (p.1 + 1) ∧ e ∣ (m + 1 - (p.1 + 1)) then (1 : ℤ) else 0)
      + (if d ∣ (m + 1) then (1 : ℤ) else 0) := by
  classical
  let f : ℕ → ℤ := fun p => if d ∣ p ∧ e ∣ (m + 1 - p) then (1 : ℤ) else 0
  have h0 : f 0 = (if e ∣ (m + 1) then (1 : ℤ) else 0) := by
    simp [f]
  have hN : f (m + 1) = (if d ∣ (m + 1) then (1 : ℤ) else 0) := by
    simp [f]
  calc
    (∑ p ∈ Finset.range (m + 2),
      if d ∣ p ∧ e ∣ (m + 1 - p) then (1 : ℤ) else 0)
        = ∑ p ∈ Finset.range (m + 2), f p := rfl
    _ = (∑ k ∈ Finset.range (m + 1), f (k + 1)) + f 0 := by
      rw [Finset.sum_range_succ']
    _ = ((∑ k ∈ Finset.range m, f (k + 1)) + f (m + 1)) + f 0 := by
      rw [Finset.sum_range_succ]
    _ = f 0 + (∑ p : Fin m, f (p.1 + 1)) + f (m + 1) := by
      rw [Finset.sum_range]
      abel
    _ = (if e ∣ (m + 1) then (1 : ℤ) else 0)
      + (∑ p : Fin m,
          if d ∣ (p.1 + 1) ∧ e ∣ (m + 1 - (p.1 + 1)) then (1 : ℤ) else 0)
      + (if d ∣ (m + 1) then (1 : ℤ) else 0) := by
        rw [h0, hN]

private lemma putnam_2023_b6_count_split (m d e : ℕ) (hd : 0 < d) (he : 0 < e) :
    (∑' a : ℕ, ∑' b : ℕ,
      if (a : ℤ) * (d : ℤ) + (b : ℤ) * (e : ℤ) = (m + 1 : ℤ) then (1 : ℤ) else 0)
    = (if e ∣ (m + 1) then (1 : ℤ) else 0)
      + (∑ p : Fin m,
          if d ∣ (p.1 + 1) ∧ e ∣ (m + 1 - (p.1 + 1)) then (1 : ℤ) else 0)
      + (if d ∣ (m + 1) then (1 : ℤ) else 0) := by
  rw [putnam_2023_b6_tsum_to_finite m d e hd he,
    putnam_2023_b6_finite_count_bij m d e hd he,
    putnam_2023_b6_range_split m d e]

private lemma putnam_2023_b6_divisorMatrix_det (N : ℕ) :
    (Matrix.of fun i j : Fin N => if i.1 + 1 ∣ j.1 + 1 then (1 : ℤ) else 0).det = 1 := by
  classical
  rw [Matrix.det_of_upperTriangular]
  · simp [Matrix.of_apply]
  · intro i j hji
    simp only [Matrix.of_apply]
    split_ifs with hdiv
    · exfalso
      have hle : i.1 + 1 ≤ j.1 + 1 := Nat.le_of_dvd (by omega) hdiv
      have hlt : j.1 + 1 < i.1 + 1 := by exact Nat.succ_lt_succ hji
      omega
    · rfl

private lemma putnam_2023_b6_divisorMatrix_mul_adjugate_ones (N : ℕ) :
    let V : Matrix (Fin N) (Fin N) ℤ := Matrix.of fun i j => if i.1 + 1 ∣ j.1 + 1 then (1 : ℤ) else 0
    let w : Fin N → ℤ := V.adjugate.mulVec (fun _ => 1)
    V.mulVec w = (fun _ => 1) := by
  classical
  intro V w
  subst V
  subst w
  rw [Matrix.mulVec_mulVec]
  rw [Matrix.mul_adjugate]
  rw [putnam_2023_b6_divisorMatrix_det]
  simp

private lemma putnam_2023_b6_neg_one_rev_rec (m : ℕ) :
    (-1 : ℤ) ^ m * (-1 : ℤ) ^ (m / 2) = (-1 : ℤ) ^ ((m + 1) / 2) := by
  rcases Nat.even_or_odd m with hm | hm
  · rcases hm with ⟨k, hk⟩
    subst m
    rw [Even.neg_one_pow (show Even (k + k) from ⟨k, rfl⟩)]
    simp
    congr 1
    omega
  · rcases hm with ⟨k, hk⟩
    subst m
    have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
    rw [Odd.neg_one_pow hodd]
    simp
    have hdiv1 : (2 * k + 1) / 2 = k := by omega
    have hdiv2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    rw [hdiv1, hdiv2, pow_succ]
    ring

private lemma putnam_2023_b6_revMatrix_mul_self (m : ℕ) :
    let B : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i j => if i = Fin.rev j then (1 : ℤ) else 0
    B * B = 1 := by
  classical
  intro B
  ext i j
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (Fin.rev j)]
  · simp [B, Matrix.of_apply, Fin.rev_rev, Matrix.one_apply]
  · intro k _hk hne
    have hkzero : B k j = 0 := by
      simp [B, Matrix.of_apply]
      intro hkj
      exact hne hkj
    simp [hkzero]
  · intro hnot
    exact (hnot (Finset.mem_univ _)).elim

private lemma putnam_2023_b6_revMatrix_det : ∀ m : ℕ,
    (Matrix.of fun i j : Fin m => if i = Fin.rev j then (1 : ℤ) else 0).det =
      (-1 : ℤ) ^ (m / 2)
  | 0 => by simp [Matrix.det_fin_zero]
  | Nat.succ m => by
      classical
      let B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
        Matrix.of fun i j => if i = Fin.rev j then (1 : ℤ) else 0
      let Bsmall : Matrix (Fin m) (Fin m) ℤ :=
        Matrix.of fun i j => if i = Fin.rev j then (1 : ℤ) else 0
      have hminor : B.submatrix (Fin.succAbove 0) (Fin.succAbove (Fin.last m)) = Bsmall := by
        ext i j
        simp [B, Bsmall, Matrix.of_apply, Fin.succAbove_zero, Fin.succAbove_last, Fin.rev_castSucc]
      have hrow : B.det = (-1 : ℤ) ^ m * Bsmall.det := by
        rw [Matrix.det_succ_row B 0]
        rw [Finset.sum_eq_single (Fin.last m)]
        · change (-1 : ℤ) ^ (0 + (Fin.last m).1) * B 0 (Fin.last m) *
              (B.submatrix (Fin.succAbove 0) (Fin.succAbove (Fin.last m))).det =
            (-1 : ℤ) ^ m * Bsmall.det
          rw [hminor]
          simp [B, Matrix.of_apply]
        · intro j _hj hne
          have hzero : B 0 j = 0 := by
            simp [B, Matrix.of_apply]
            intro h
            have hlast : j = Fin.last m := by
              calc
                j = Fin.rev (Fin.rev j) := (Fin.rev_rev j).symm
                _ = Fin.rev 0 := by rw [← h]
                _ = Fin.last m := Fin.rev_zero m
            exact hne hlast
          simp [hzero]
        · intro hnot
          exact (hnot (Finset.mem_univ _)).elim
      calc
        (Matrix.of fun i j : Fin (m + 1) => if i = Fin.rev j then (1 : ℤ) else 0).det = B.det := rfl
        _ = (-1 : ℤ) ^ m * Bsmall.det := hrow
        _ = (-1 : ℤ) ^ m * ((-1 : ℤ) ^ (m / 2)) := by rw [putnam_2023_b6_revMatrix_det m]
        _ = (-1 : ℤ) ^ ((m + 1) / 2) := putnam_2023_b6_neg_one_rev_rec m

private lemma putnam_2023_b6_bordered_det (m : ℕ) (x : Fin m → ℤ) :
    let B : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i j => if i = Fin.rev j then (1 : ℤ) else 0
    let X : Matrix (Fin m) (Fin 1) ℤ := Matrix.of fun i _ => x i
    let XT : Matrix (Fin 1) (Fin m) ℤ := Matrix.of fun _ j => x j
    let D : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of fun _ _ => 2
    (Matrix.fromBlocks B X XT D).det =
      (-1 : ℤ) ^ (m / 2) * (2 - ∑ p : Fin m, x p * x (Fin.rev p)) := by
  classical
  intro B X XT D
  let T : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) ℤ := Matrix.fromBlocks B X XT D
  let L : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) ℤ := Matrix.fromBlocks 1 0 (-(XT * B)) 1
  let E : Matrix (Fin 1) (Fin 1) ℤ := D - (XT * B * X)
  have hBB : B * B = 1 := by
    subst B
    simpa using putnam_2023_b6_revMatrix_mul_self m
  have hLT : L * T = Matrix.fromBlocks B X 0 E := by
    subst L T E
    rw [Matrix.fromBlocks_multiply]
    ext i j <;> rcases i with i | i <;> rcases j with j | j
    · simp
    · simp
    · simp [hBB, Matrix.mul_assoc]
    · simp [sub_eq_add_neg, add_comm, add_left_comm, add_assoc, Matrix.mul_assoc]
  have hdetL : L.det = 1 := by
    subst L
    rw [Matrix.det_fromBlocks_zero₁₂]
    simp
  have hdetT : T.det = (Matrix.fromBlocks B X 0 E).det := by
    have h := congr_arg Matrix.det hLT
    rw [Matrix.det_mul, hdetL, one_mul] at h
    exact h
  have hdetE : E.det = 2 - ∑ p : Fin m, x p * x (Fin.rev p) := by
    subst E D X XT B
    rw [Matrix.det_fin_one]
    simp [Matrix.mul_apply, Matrix.of_apply]
    let g : Fin m → ℤ := fun p => x p * x (Fin.rev p)
    have h := Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin m)) g
    simpa [g, Fin.revPerm_apply, Fin.rev_rev, mul_comm, mul_left_comm, mul_assoc] using h
  calc
    (Matrix.fromBlocks B X XT D).det = T.det := rfl
    _ = (Matrix.fromBlocks B X 0 E).det := hdetT
    _ = B.det * E.det := by rw [Matrix.det_fromBlocks_zero₂₁]
    _ = (-1 : ℤ) ^ (m / 2) * (2 - ∑ p : Fin m, x p * x (Fin.rev p)) := by
      subst B
      rw [putnam_2023_b6_revMatrix_det, hdetE]

private lemma putnam_2023_b6_dvd_eq_of_pos_lt_two_mul {d t : ℕ}
    (hd : 0 < d) (ht : 0 < t) (hlt : t < 2 * d) (hdiv : d ∣ t) : t = d := by
  rcases hdiv with ⟨k, hk⟩
  by_cases hk0 : k = 0
  · subst k
    omega
  have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
  by_cases hk1 : k = 1
  · subst k
    omega
  have h2 : 2 ≤ k := by omega
  have hle : 2 * d ≤ d * k := by
    simpa [mul_comm] using Nat.mul_le_mul_right d h2
  omega

private lemma putnam_2023_b6_w_last (m : ℕ) (w : Fin m ⊕ Fin 1 → ℤ) :
    let idx : Fin m ⊕ Fin 1 → ℕ := fun x => match x with | Sum.inl p => p.1 + 1 | Sum.inr _ => m + 1
    let V : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) ℤ := fun r c => if idx r ∣ idx c then 1 else 0
    V.mulVec w = (fun _ => 1) → w (Sum.inr 0) = 1 := by
  classical
  intro idx V hVw
  have h := congr_fun hVw (Sum.inr (0 : Fin 1))
  have hsumzero : (∑ x : Fin m, if m + 1 ∣ x.1 + 1 then w (Sum.inl x) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro x _hx
    by_cases hdiv : m + 1 ∣ x.1 + 1
    · have hle : m + 1 ≤ x.1 + 1 := Nat.le_of_dvd (by omega) hdiv
      have hlt : x.1 + 1 < m + 1 := by omega
      omega
    · simp [hdiv]
  simp [V, idx, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] at h
  rw [hsumzero, zero_add] at h
  exact h

private lemma putnam_2023_b6_w_first_sum (m : ℕ) (w : Fin m ⊕ Fin 1 → ℤ)
    (hwlast : w (Sum.inr (0 : Fin 1)) = 1) :
    let idx : Fin m ⊕ Fin 1 → ℕ := fun x => match x with | Sum.inl p => p.1 + 1 | Sum.inr _ => m + 1
    let V : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) ℤ := fun r c => if idx r ∣ idx c then 1 else 0
    V.mulVec w = (fun _ => 1) → (∑ p : Fin m, w (Sum.inl p)) = 0 := by
  classical
  intro idx V hVw
  cases m with
  | zero => simp
  | succ m =>
      let r0 : Fin (m + 1) := 0
      have h := congr_fun hVw (Sum.inl r0)
      simp [V, idx, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, r0] at h
      rw [hwlast] at h
      omega

private lemma putnam_2023_b6_w_high (m : ℕ) (w : Fin m ⊕ Fin 1 → ℤ) :
    let idx : Fin m ⊕ Fin 1 → ℕ := fun x => match x with | Sum.inl p => p.1 + 1 | Sum.inr _ => m + 1
    let V : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) ℤ := fun r c => if idx r ∣ idx c then 1 else 0
    V.mulVec w = (fun _ => 1) → ∀ p : Fin m, m + 1 < 2 * (p.1 + 1) → w (Sum.inl p) = 1 := by
  classical
  intro idx V hVw p hp
  have h := congr_fun hVw (Sum.inl p)
  have hfirst : (∑ q : Fin m, if p.1 + 1 ∣ q.1 + 1 then w (Sum.inl q) else 0) = w (Sum.inl p) := by
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _hq hne
      by_cases hdiv : p.1 + 1 ∣ q.1 + 1
      · have hqeq : q.1 + 1 = p.1 + 1 := by
          apply putnam_2023_b6_dvd_eq_of_pos_lt_two_mul (by omega) (by omega) ?_ hdiv
          have hqle : q.1 + 1 ≤ m := by omega
          omega
        have : q = p := by
          apply Fin.ext
          omega
        exact (hne this).elim
      · simp [hdiv]
    · intro hpnot
      exact (hpnot (Finset.mem_univ _)).elim
  have hlastzero : (if p.1 + 1 ∣ m + 1 then w (Sum.inr (0 : Fin 1)) else 0) = 0 := by
    by_cases hdiv : p.1 + 1 ∣ m + 1
    · have heq : m + 1 = p.1 + 1 := by
        apply putnam_2023_b6_dvd_eq_of_pos_lt_two_mul (by omega) (by omega) ?_ hdiv
        omega
      have : p.1 < m := p.2
      omega
    · simp [hdiv]
  simp [V, idx, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] at h
  rw [hfirst, hlastzero, add_zero] at h
  exact h

private lemma putnam_2023_b6_w_middle (m : ℕ) (w : Fin m ⊕ Fin 1 → ℤ)
    (hwlast : w (Sum.inr (0 : Fin 1)) = 1) :
    let idx : Fin m ⊕ Fin 1 → ℕ := fun x => match x with | Sum.inl p => p.1 + 1 | Sum.inr _ => m + 1
    let V : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) ℤ := fun r c => if idx r ∣ idx c then 1 else 0
    V.mulVec w = (fun _ => 1) → ∀ p : Fin m, 2 * (p.1 + 1) = m + 1 → w (Sum.inl p) = 0 := by
  classical
  intro idx V hVw p hp
  have h := congr_fun hVw (Sum.inl p)
  have hfirst : (∑ q : Fin m, if p.1 + 1 ∣ q.1 + 1 then w (Sum.inl q) else 0) = w (Sum.inl p) := by
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _hq hne
      by_cases hdiv : p.1 + 1 ∣ q.1 + 1
      · have hqeq : q.1 + 1 = p.1 + 1 := by
          apply putnam_2023_b6_dvd_eq_of_pos_lt_two_mul (by omega) (by omega) ?_ hdiv
          have hqle : q.1 + 1 ≤ m := by omega
          omega
        have : q = p := by
          apply Fin.ext
          omega
        exact (hne this).elim
      · simp [hdiv]
    · intro hpnot
      exact (hpnot (Finset.mem_univ _)).elim
  have hlastone : (if p.1 + 1 ∣ m + 1 then w (Sum.inr (0 : Fin 1)) else 0) = 1 := by
    have hdiv : p.1 + 1 ∣ m + 1 := ⟨2, by omega⟩
    simp [hdiv, hwlast]
  simp [V, idx, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] at h
  rw [hfirst, hlastone] at h
  omega

private lemma putnam_2023_b6_conv_range (m : ℕ) (W : ℕ → ℤ)
    (hsum : (∑ k ∈ Finset.range m, W k) = 0)
    (hhigh : ∀ k, (m + 1) / 2 ≤ k → k < m → W k = 1)
    (hmid : ∀ k, k < m → 2 * (k + 1) = m + 1 → W k = 0) :
    (∑ k ∈ Finset.range m, W k * W (m - 1 - k)) =
      2 - 2 * (((m + 2) / 2 : ℕ) : ℤ) := by
  classical
  let a := (m + 1) / 2
  have ha_le : a ≤ m := by
    dsimp [a]
    omega
  have hlowterm : ∀ k ∈ Finset.range a, W k * W (m - 1 - k) = W k := by
    intro k hk
    rw [Finset.mem_range] at hk
    by_cases hmiddle : 2 * (k + 1) = m + 1
    · have hk_m : k < m := by omega
      rw [hmid k hk_m hmiddle]
      simp
    · have hrev_high : a ≤ m - 1 - k := by
        dsimp [a]
        omega
      have hrev_lt : m - 1 - k < m := by omega
      rw [hhigh (m - 1 - k) hrev_high hrev_lt]
      ring
  have hhighterm : ∀ k ∈ Finset.Ico a m, W k * W (m - 1 - k) = W (m - 1 - k) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    rw [hhigh k hk.1 hk.2]
    ring
  have hsplitConv :
      (∑ k ∈ Finset.range m, W k * W (m - 1 - k)) =
        (∑ k ∈ Finset.range a, W k) + (∑ k ∈ Finset.Ico a m, W (m - 1 - k)) := by
    rw [← Finset.sum_range_add_sum_Ico (fun k => W k * W (m - 1 - k)) ha_le]
    congr 1
    · apply Finset.sum_congr rfl hlowterm
    · apply Finset.sum_congr rfl hhighterm
  have hhighReindex :
      (∑ k ∈ Finset.Ico a m, W (m - 1 - k)) =
        ∑ k ∈ Finset.range (m - a), W k := by
    rw [Finset.sum_Ico_eq_sum_range]
    rw [Finset.sum_range (fun k => W (m - 1 - (a + k)))]
    rw [Finset.sum_range (fun k => W k)]
    let n := m - a
    have hsumrev : (∑ k : Fin n, W (n - (k.1 + 1))) = ∑ k : Fin n, W k.1 := by
      let g : Fin n → ℤ := fun k => W k.1
      have h := Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin n)) g
      simpa [g, Fin.revPerm_apply, Fin.rev] using h
    change (∑ i : Fin (m - a), W (m - 1 - (a + i.1))) = ∑ k : Fin (m - a), W k.1
    rw [← hsumrev]
    apply Finset.sum_congr rfl
    intro k _hk
    congr 1
    dsimp [n, a]
    omega
  have hhighOnes : (∑ k ∈ Finset.Ico a m, W k) = ((m - a : ℕ) : ℤ) := by
    calc
      (∑ k ∈ Finset.Ico a m, W k) = ∑ k ∈ Finset.Ico a m, (1 : ℤ) := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_Ico] at hk
        exact hhigh k hk.1 hk.2
      _ = ((Finset.Ico a m).card : ℤ) := by simp
      _ = ((m - a : ℕ) : ℤ) := by rw [Nat.card_Ico]
  have hsumSplit : (∑ k ∈ Finset.range a, W k) + ((m - a : ℕ) : ℤ) = 0 := by
    have h := hsum
    rw [← Finset.sum_range_add_sum_Ico (fun k => W k) ha_le] at h
    rw [hhighOnes] at h
    exact h
  have hlow : (∑ k ∈ Finset.range a, W k) = -((m - a : ℕ) : ℤ) := by
    omega
  have hranges :
      (∑ k ∈ Finset.range (m - a), W k) = ∑ k ∈ Finset.range a, W k := by
    by_cases hma : m - a = a
    · rw [hma]
    · have hma' : a = m - a + 1 := by
        dsimp [a] at hma ⊢
        omega
      have hright : (∑ k ∈ Finset.range a, W k) =
          ∑ k ∈ Finset.range (m - a), W k := by
        have hrangeA : Finset.range a = Finset.range (m - a + 1) :=
          congrArg Finset.range hma'
        calc
          (∑ k ∈ Finset.range a, W k)
              = ∑ k ∈ Finset.range (m - a + 1), W k := by rw [hrangeA]
          _ = (∑ k ∈ Finset.range (m - a), W k) + W (m - a) := by
            rw [Finset.sum_range_succ]
          _ = ∑ k ∈ Finset.range (m - a), W k := by
            have hmididx : 2 * ((m - a) + 1) = m + 1 := by
              dsimp [a] at hma hma' ⊢
              omega
            have hlt : m - a < m := by
              dsimp [a] at hma hma' ⊢
              omega
            rw [hmid (m - a) hlt hmididx]
            simp
      exact hright.symm
  calc
    (∑ k ∈ Finset.range m, W k * W (m - 1 - k))
        = (∑ k ∈ Finset.range a, W k) + (∑ k ∈ Finset.Ico a m, W (m - 1 - k)) := hsplitConv
    _ = (∑ k ∈ Finset.range a, W k) + (∑ k ∈ Finset.range (m - a), W k) := by rw [hhighReindex]
    _ = 2 * (∑ k ∈ Finset.range a, W k) := by rw [hranges]; ring
    _ = 2 - 2 * (((m + 2) / 2 : ℕ) : ℤ) := by
      rw [hlow]
      have hceil_nat : (m + 2) / 2 = m - a + 1 := by
        dsimp [a]
        omega
      rw [hceil_nat]
      omega

private lemma putnam_2023_b6_ceil_half (m : ℕ) :
    ⌈(((m + 1 : ℕ) : ℚ) / 2)⌉₊ = (m + 2) / 2 := by
  rcases Nat.even_or_odd m with hm | hm
  · rcases hm with ⟨k, hk⟩
    subst m
    have hdiv : (k + k + 2) / 2 = k + 1 := by omega
    rw [hdiv]
    apply (Nat.ceil_eq_iff (by omega : k + 1 ≠ 0)).2
    constructor
    · norm_num
      ring_nf
      linarith
    · norm_num
      ring_nf
      linarith
  · rcases hm with ⟨k, hk⟩
    subst m
    have hdiv : (2 * k + 1 + 2) / 2 = k + 1 := by omega
    rw [hdiv]
    apply (Nat.ceil_eq_iff (by omega : k + 1 ≠ 0)).2
    constructor
    · norm_num
      ring_nf
      linarith
    · norm_num
      ring_nf
      linarith

private lemma putnam_2023_b6_neg_one_shift (m : ℕ) :
    (-1 : ℤ) ^ (m / 2) = (-1 : ℤ) ^ ((m + 2) / 2 + 1) := by
  rcases Nat.even_or_odd m with hm | hm
  · rcases hm with ⟨k, hk⟩
    subst m
    have h1 : (k + k) / 2 = k := by omega
    have h2 : (k + k + 2) / 2 + 1 = k + 2 := by omega
    rw [h1, h2, pow_add]
    norm_num
  · rcases hm with ⟨k, hk⟩
    subst m
    have h1 : (2 * k + 1) / 2 = k := by omega
    have h2 : (2 * k + 1 + 2) / 2 + 1 = k + 2 := by omega
    rw [h1, h2, pow_add]
    norm_num

private lemma putnam_2023_b6_succ (m : ℕ)
    (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ)
    (hS : ∀ i j : Fin (m + 1), S i j = ∑' a : ℕ, ∑' b : ℕ,
      if a * (i.1 + 1) + b * (j.1 + 1) = (m + 1 : ℤ) then 1 else 0) :
    S.det = (-1 : ℤ) ^ ((m + 2) / 2 + 1) * 2 * (((m + 2) / 2 : ℕ) : ℤ) := by
  classical
  let I := Fin m ⊕ Fin 1
  let eSum : I ≃ Fin (m + 1) := finSumFinEquiv
  let e : Fin (m + 1) ≃ I := eSum.symm
  let idx : I → ℕ := fun x => match x with | Sum.inl p => p.1 + 1 | Sum.inr _ => m + 1
  let V : Matrix I I ℤ := fun r c => if idx r ∣ idx c then 1 else 0
  let w : I → ℤ := V.adjugate.mulVec (fun _ => 1)
  let last : I := Sum.inr 0
  let eLast : I → ℤ := fun x => if x = last then 1 else 0
  let C : Matrix I I ℤ := Matrix.of fun p q => match p, q with
    | Sum.inl p, Sum.inl q => if p = Fin.rev q then 1 else 0
    | _, _ => 0
  let T : Matrix I I ℤ := C + Matrix.vecMulVec w eLast + Matrix.vecMulVec eLast w
  have heval : ∀ x : I, (e.symm x).1 + 1 = idx x := by
    intro x
    rcases x with x | x
    · simp [e, eSum, idx, finSumFinEquiv]
    · simp [e, eSum, idx, finSumFinEquiv]
  have hVdet : V.det = 1 := by
    let V0 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
      Matrix.of fun i j => if i.1 + 1 ∣ j.1 + 1 then (1 : ℤ) else 0
    have hVeq : V = Matrix.reindex e e V0 := by
      ext r c
      rcases r with r | r <;> rcases c with c | c
      · simp [V, idx, V0, e, eSum, finSumFinEquiv]
      · simp [V, idx, V0, e, eSum, finSumFinEquiv]
      · simp [V, idx, V0, e, eSum, finSumFinEquiv]
      · simp [V, idx, V0, e, eSum, finSumFinEquiv]
    rw [hVeq, Matrix.det_reindex_self e V0]
    exact putnam_2023_b6_divisorMatrix_det (m + 1)
  have hVw : V.mulVec w = (fun _ : I => (1 : ℤ)) := by
    dsimp [w]
    rw [Matrix.mulVec_mulVec]
    rw [Matrix.mul_adjugate]
    rw [hVdet]
    simp
  have hwlast : w (Sum.inr (0 : Fin 1)) = 1 := by
    exact putnam_2023_b6_w_last m w hVw
  have hfirst : (∑ p : Fin m, w (Sum.inl p)) = 0 := by
    exact putnam_2023_b6_w_first_sum m w hwlast hVw
  have hwhigh : ∀ p : Fin m, m + 1 < 2 * (p.1 + 1) → w (Sum.inl p) = 1 := by
    exact putnam_2023_b6_w_high m w hVw
  have hwmid : ∀ p : Fin m, 2 * (p.1 + 1) = m + 1 → w (Sum.inl p) = 0 := by
    exact putnam_2023_b6_w_middle m w hwlast hVw
  let W : ℕ → ℤ := fun k => if hk : k < m then w (Sum.inl ⟨k, hk⟩) else 0
  have hsumW : (∑ k ∈ Finset.range m, W k) = 0 := by
    rw [Finset.sum_range]
    simpa [W] using hfirst
  have hhighW : ∀ k, (m + 1) / 2 ≤ k → k < m → W k = 1 := by
    intro k hk hkm
    simp [W, hkm]
    have hgt : m + 1 < 2 * (k + 1) := by
      have hbound : m + 1 < 2 * (((m + 1) / 2) + 1) := by omega
      have hle : 2 * (((m + 1) / 2) + 1) ≤ 2 * (k + 1) := by omega
      omega
    exact hwhigh ⟨k, hkm⟩ hgt
  have hmidW : ∀ k, k < m → 2 * (k + 1) = m + 1 → W k = 0 := by
    intro k hkm hm
    simp [W, hkm]
    exact hwmid ⟨k, hkm⟩ hm
  have hconvRange := putnam_2023_b6_conv_range m W hsumW hhighW hmidW
  have hconvFin :
      (∑ p : Fin m, w (Sum.inl p) * w (Sum.inl (Fin.rev p))) =
        2 - 2 * (((m + 2) / 2 : ℕ) : ℤ) := by
    rw [← hconvRange]
    rw [Finset.sum_range]
    apply Finset.sum_congr rfl
    intro p _hp
    have hrevlt : m - 1 - p.1 < m := by omega
    have hrevval : (Fin.rev p).1 = m - 1 - p.1 := by
      simp [Fin.rev]
      omega
    have hfin : (⟨m - 1 - p.1, hrevlt⟩ : Fin m) = Fin.rev p := by
      apply Fin.ext
      exact hrevval.symm
    simp [W, hrevlt, hfin]
  have hTdet : T.det = (-1 : ℤ) ^ (m / 2) * (2 * (((m + 2) / 2 : ℕ) : ℤ)) := by
    let B : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i j => if i = Fin.rev j then 1 else 0
    let X : Matrix (Fin m) (Fin 1) ℤ := Matrix.of fun i _ => w (Sum.inl i)
    let XT : Matrix (Fin 1) (Fin m) ℤ := Matrix.of fun _ j => w (Sum.inl j)
    let D : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of fun _ _ => 2
    have hTblock : T = Matrix.fromBlocks B X XT D := by
      ext i j
      rcases i with i | i <;> rcases j with j | j
      · simp [T, C, eLast, last, B, X, XT, D, Matrix.vecMulVec_apply]
      · fin_cases j
        simp [T, C, eLast, last, B, X, XT, D, Matrix.vecMulVec_apply]
      · fin_cases i
        simp [T, C, eLast, last, B, X, XT, D, Matrix.vecMulVec_apply]
      · fin_cases i
        fin_cases j
        simp [T, C, eLast, last, B, X, XT, D, Matrix.vecMulVec_apply, hwlast]
    calc
      T.det = (Matrix.fromBlocks B X XT D).det := by rw [hTblock]
      _ = (-1 : ℤ) ^ (m / 2) *
          (2 - ∑ p : Fin m, w (Sum.inl p) * w (Sum.inl (Fin.rev p))) := by
            simpa [B, X, XT, D] using
              putnam_2023_b6_bordered_det m (fun p : Fin m => w (Sum.inl p))
      _ = (-1 : ℤ) ^ (m / 2) * (2 * (((m + 2) / 2 : ℕ) : ℤ)) := by
        rw [hconvFin]
        ring
  have hEntry : ∀ r s : I, (Matrix.reindex e e S) r s =
      (if idx s ∣ m + 1 then (1 : ℤ) else 0)
      + (∑ p : Fin m,
          if idx r ∣ (p.1 + 1) ∧ idx s ∣ (m + 1 - (p.1 + 1)) then (1 : ℤ) else 0)
      + (if idx r ∣ m + 1 then (1 : ℤ) else 0) := by
    intro r s
    have hd : 0 < idx r := by
      rcases r with r | r <;> simp [idx] <;> omega
    have hs : 0 < idx s := by
      rcases s with s | s <;> simp [idx] <;> omega
    have hrval := heval r
    have hsval := heval s
    change S (e.symm r) (e.symm s) =
      (if idx s ∣ m + 1 then (1 : ℤ) else 0)
      + (∑ p : Fin m,
          if idx r ∣ (p.1 + 1) ∧ idx s ∣ (m + 1 - (p.1 + 1)) then (1 : ℤ) else 0)
      + (if idx r ∣ m + 1 then (1 : ℤ) else 0)
    rw [hS (e.symm r) (e.symm s)]
    have hrvalZ : ((e.symm r).1 : ℤ) + 1 = (idx r : ℤ) := by exact_mod_cast hrval
    have hsvalZ : ((e.symm s).1 : ℤ) + 1 = (idx s : ℤ) := by exact_mod_cast hsval
    rw [hrvalZ, hsvalZ]
    exact putnam_2023_b6_count_split m (idx r) (idx s) hd hs
  have hFactor : Matrix.reindex e e S = V * T * V.transpose := by
    ext r s
    have hInterior :
        (V * C * V.transpose) r s =
          ∑ p : Fin m, V r (Sum.inl p) * V s (Sum.inl (Fin.rev p)) := by
      calc
        (V * C * V.transpose) r s =
            ∑ x : I, (∑ y : I, V r y * C y x) * V s x := by
              simp [Matrix.mul_apply, Matrix.transpose_apply]
        _ = (∑ x : Fin m, (∑ y : I, V r y * C y (Sum.inl x)) * V s (Sum.inl x))
            + (∑ x : Fin 1, (∑ y : I, V r y * C y (Sum.inr x)) * V s (Sum.inr x)) := by
              rw [Fintype.sum_sum_type]
        _ = (∑ x : Fin m, V r (Sum.inl (Fin.rev x)) * V s (Sum.inl x)) + 0 := by
          congr 1
          · apply Finset.sum_congr rfl
            intro x _hx
            have hinner : (∑ y : I, V r y * C y (Sum.inl x)) =
                V r (Sum.inl (Fin.rev x)) := by
              rw [Finset.sum_eq_single (Sum.inl (Fin.rev x))]
              · simp [C]
              · intro y _hy hy
                rcases y with y | y
                · by_cases h : y = Fin.rev x
                  · exfalso
                    exact hy (by simp [h])
                  · simp [C, h]
                · simp [C]
              · intro hnot
                exact (hnot (Finset.mem_univ _)).elim
            rw [hinner]
          · apply Finset.sum_eq_zero
            intro x _hx
            simp [C]
        _ = ∑ x : Fin m, V r (Sum.inl (Fin.rev x)) * V s (Sum.inl x) := by simp
        _ = ∑ p : Fin m, V r (Sum.inl p) * V s (Sum.inl (Fin.rev p)) := by
          let g : Fin m → ℤ := fun p => V r (Sum.inl p) * V s (Sum.inl (Fin.rev p))
          have h := Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin m)) g
          simpa [g, Fin.revPerm_apply, Fin.rev_rev] using h
    have hInteriorEntry :
        (V * C * V.transpose) r s =
          ∑ p : Fin m,
            if idx r ∣ (p.1 + 1) ∧ idx s ∣ (m + 1 - (p.1 + 1)) then (1 : ℤ) else 0 := by
      rw [hInterior]
      apply Finset.sum_congr rfl
      intro p _hp
      have hsub : m - (p.1 + 1) + 1 = m + 1 - (p.1 + 1) := by omega
      by_cases hr : idx r ∣ p.1 + 1
      · simp [V, idx, Fin.rev, hsub, hr]
      · simp [V, idx, Fin.rev, hsub, hr]
    have hEndRight :
        (V * Matrix.vecMulVec w eLast * V.transpose) r s = V s last := by
      have heLastDot : Matrix.vecMul eLast V.transpose s = V s last := by
        rw [Matrix.vecMul, dotProduct]
        rw [Finset.sum_eq_single last]
        · simp [eLast, Matrix.transpose_apply]
        · intro x _hx hx
          simp [eLast, hx]
        · intro hnot
          exact (hnot (Finset.mem_univ _)).elim
      rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
      simp [hVw, heLastDot, Matrix.vecMulVec_apply]
    have hEndLeft :
        (V * Matrix.vecMulVec eLast w * V.transpose) r s = V r last := by
      have hV_eLast : V.mulVec eLast r = V r last := by
        rw [Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single last]
        · simp [eLast]
        · intro x _hx hx
          simp [eLast, hx]
        · intro hnot
          exact (hnot (Finset.mem_univ _)).elim
      have h_wV : Matrix.vecMul w V.transpose s = 1 := by
        have hs := congr_fun hVw s
        simpa [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm] using hs
      rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
      simp [hV_eLast, h_wV, Matrix.vecMulVec_apply]
    have hSplit :
        (V * T * V.transpose) r s =
          (V * C * V.transpose) r s
          + (V * Matrix.vecMulVec w eLast * V.transpose) r s
          + (V * Matrix.vecMulVec eLast w * V.transpose) r s := by
      simp [T, Matrix.mul_add, Matrix.add_mul, add_assoc]
    have hVlast_s : V s last = (if idx s ∣ m + 1 then (1 : ℤ) else 0) := by
      have hidxlast : idx last = m + 1 := by simp [idx, last]
      simp [V, hidxlast]
    have hVlast_r : V r last = (if idx r ∣ m + 1 then (1 : ℤ) else 0) := by
      have hidxlast : idx last = m + 1 := by simp [idx, last]
      simp [V, hidxlast]
    rw [hEntry r s, hSplit, hInteriorEntry, hEndRight, hEndLeft, hVlast_s, hVlast_r]
    ring
  calc
    S.det = (Matrix.reindex e e S).det := (Matrix.det_reindex_self e S).symm
    _ = (V * T * V.transpose).det := by rw [hFactor]
    _ = V.det * T.det * V.transpose.det := by
      rw [Matrix.det_mul, Matrix.det_mul]
    _ = T.det := by
      rw [hVdet, Matrix.det_transpose, hVdet]
      ring
    _ = (-1 : ℤ) ^ ((m + 2) / 2 + 1) * 2 * (((m + 2) / 2 : ℕ) : ℤ) := by
      rw [hTdet, putnam_2023_b6_neg_one_shift]
      ring

-- (fun n : ℕ => (-1) ^ (⌈(n / 2 : ℚ)⌉₊ + 1) * 2 * ⌈(n / 2 : ℚ)⌉₊)
/--
Let $n$ be a positive integer. For $i$ and $j$ in $\{1,2,\dots,n\}$, let $s(i,j)$ be the number of pairs $(a,b)$ of nonnegative integers satisfying $ai+bj=n$. Let $S$ be the $n$-by-$n$ matrix whose $(i,j)$ entry is $s(i,j)$. For example, when $n=5$, we have $S = \begin{bmatrix}
6 & 3 & 2 & 2 & 2 \\
3 & 0 & 1 & 0 & 1 \\
2 & 1 & 0 & 0 & 1 \\
2 & 0 & 0 & 0 & 1 \\
2 & 1 & 1 & 1 & 2
\end{bmatrix}$. Compute the determinant of $S$.
-/
theorem putnam_2023_b6
(n : ℕ)
(S : Matrix (Fin n) (Fin n) ℤ)
(npos : n > 0)
(hS : ∀ i j : Fin n, S i j = ∑' a : ℕ, ∑' b : ℕ, if a * (i.1 + 1) + b * (j.1 + 1) = (n : ℤ) then 1 else 0)
: S.det = ((fun n : ℕ => (-1) ^ (⌈(n / 2 : ℚ)⌉₊ + 1) * 2 * ⌈(n / 2 : ℚ)⌉₊) : ℕ → ℤ ) n := by
  cases n with
  | zero => omega
  | succ m =>
      change S.det =
        (-1 : ℤ) ^ (⌈(((m + 1 : ℕ) : ℚ) / 2)⌉₊ + 1) * 2 *
          (⌈(((m + 1 : ℕ) : ℚ) / 2)⌉₊ : ℤ)
      rw [putnam_2023_b6_ceil_half m]
      exact putnam_2023_b6_succ m S hS
