import Mathlib

open Filter Topology Set Nat

def klimited (k n : ℕ) (s : Equiv.Perm (Fin n)) := ∀ i, |((s i) : ℤ) - i| ≤ k

noncomputable def putnam2008B6Band (n k : ℕ) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  fun i j => if |((i : ℤ) - j)| ≤ k then 1 else 0

noncomputable def putnam2008B6Sparse (N k : ℕ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) (ZMod 2) :=
  fun i j =>
    Fin.cases (if j.val ≤ k then 1 else 0)
      (fun i0 => if j.val + k = i0.val ∨ i0.val + 1 + k = j.val then 1 else 0) i

def putnam2008B6PairVec (N k p q : ℕ) : Fin (N + 1) → ZMod 2 :=
  fun j => if j.val % (2 * k + 1) = p ∨ j.val % (2 * k + 1) = q then 1 else 0

lemma putnam2008B6_int_abs_nat_sub_le_iff (a b k : ℕ) :
    |(a : ℤ) - b| ≤ (k : ℤ) ↔ a ≤ b + k ∧ b ≤ a + k := by
  rw [abs_sub_le_iff]
  constructor <;> intro h <;> constructor <;> omega

lemma putnam2008B6_zero_abs_nat_sub_le_iff (j k : ℕ) :
    |(0 : ℤ) - j| ≤ (k : ℤ) ↔ j ≤ k := by
  rw [abs_sub_le_iff]
  omega

lemma putnam2008B6_step_xor_iff (p j k : ℕ) :
    (|((p + 1 : ℕ) : ℤ) - j| ≤ (k : ℤ) ↔ ¬ |(p : ℤ) - j| ≤ (k : ℤ)) ↔
      j + k = p ∨ p + 1 + k = j := by
  rw [putnam2008B6_int_abs_nat_sub_le_iff (p + 1) j k,
    putnam2008B6_int_abs_nat_sub_le_iff p j k]
  omega

lemma putnam2008B6_step_xor_iff_fin {N k : ℕ} (i : Fin N) (j : Fin (N + 1)) :
    (|(((i.succ : Fin (N + 1)) : ℤ) - j)| ≤ (k : ℤ) ↔
        ¬ |(((Fin.castSucc i : Fin (N + 1)) : ℤ) - j)| ≤ (k : ℤ)) ↔
      j.val + k = i.val ∨ i.val + 1 + k = j.val := by
  simpa [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one, add_assoc]
    using putnam2008B6_step_xor_iff i.val j.val k

lemma putnam2008B6_zmod_two_eq_of_add_eq_zero {x y : ZMod 2} (h : x + y = 0) :
    y = x := by
  calc
    y = (x + x) + y := by rw [CharTwo.add_self_eq_zero, zero_add]
    _ = x + (x + y) := by rw [add_assoc]
    _ = x + 0 := by rw [h]
    _ = x := add_zero x

lemma putnam2008B6_zmod_two_eq_one_of_ne_zero (d : ZMod 2) (hd : d ≠ 0) : d = 1 := by
  revert d
  decide

lemma putnam2008B6_det_band_eq_ncard (n k : ℕ) :
    (putnam2008B6Band n k).det =
      (Set.ncard {s : Equiv.Perm (Fin n) | klimited k n s} : ZMod 2) := by
  classical
  rw [Matrix.det_apply']
  trans ∑ s : Equiv.Perm (Fin n), ∏ i, putnam2008B6Band n k (s i) i
  · apply Finset.sum_congr rfl
    intro s _hs
    have hsign : (↑↑(Equiv.Perm.sign s) : ZMod 2) = 1 := by
      obtain h | h := Int.units_eq_one_or (Equiv.Perm.sign s) <;> rw [h] <;> simp
    rw [hsign, one_mul]
  trans ∑ s : Equiv.Perm (Fin n), if klimited k n s then (1 : ZMod 2) else 0
  · apply Finset.sum_congr rfl
    intro s _hs
    by_cases hlim : klimited k n s
    · rw [if_pos hlim]
      apply Finset.prod_eq_one
      intro i _hi
      rw [putnam2008B6Band, if_pos (hlim i)]
    · rw [if_neg hlim]
      rw [klimited] at hlim
      push_neg at hlim
      rcases hlim with ⟨i, hi⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (by rw [putnam2008B6Band, if_neg (not_le_of_gt hi)])
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard :
      (Finset.filter (fun s : Equiv.Perm (Fin n) => klimited k n s) Finset.univ).card =
        Set.ncard {s : Equiv.Perm (Fin n) | klimited k n s} := by
    rw [Set.ncard_eq_toFinset_card]
    congr 1
    ext s
    simp
  rw [hcard]

lemma putnam2008B6_det_band_eq_det_sparse (N k : ℕ) :
    (putnam2008B6Band (N + 1) k).det = (putnam2008B6Sparse N k).det := by
  classical
  apply Matrix.det_eq_of_forall_row_eq_smul_add_pred
    (A := putnam2008B6Band (N + 1) k) (B := putnam2008B6Sparse N k)
    (fun _ => (1 : ZMod 2))
  · intro j
    simp [putnam2008B6Band, putnam2008B6Sparse]
  · intro i j
    have hx := putnam2008B6_step_xor_iff_fin (k := k) i j
    by_cases hcurr : |(((i.succ : Fin (N + 1)) : ℤ) - j)| ≤ (k : ℤ)
    · have hcurr' : |((i.val : ℤ) + 1 - (j.val : ℤ))| ≤ (k : ℤ) := by
        simpa [Fin.val_succ, Nat.cast_add, Nat.cast_one] using hcurr
      by_cases hprev : |(((Fin.castSucc i : Fin (N + 1)) : ℤ) - j)| ≤ (k : ℤ)
      · have hprev' : |((i.val : ℤ) - (j.val : ℤ))| ≤ (k : ℤ) := by
          simpa [Fin.val_castSucc] using hprev
        have hE : ¬ (j.val + k = i.val ∨ i.val + 1 + k = j.val) := by
          intro hE
          have hiff := hx.mpr hE
          exact (hiff.mp hcurr) hprev
        simp [putnam2008B6Band, putnam2008B6Sparse, hcurr', hprev', hE]
      · have hprev' : ¬ |((i.val : ℤ) - (j.val : ℤ))| ≤ (k : ℤ) := by
          simpa [Fin.val_castSucc] using hprev
        have hE : j.val + k = i.val ∨ i.val + 1 + k = j.val := by
          exact hx.mp ⟨fun _ => hprev, fun _ => hcurr⟩
        simp [putnam2008B6Band, putnam2008B6Sparse, hcurr', hprev', hE]
    · have hcurr' : ¬ |((i.val : ℤ) + 1 - (j.val : ℤ))| ≤ (k : ℤ) := by
        simpa [Fin.val_succ, Nat.cast_add, Nat.cast_one] using hcurr
      by_cases hprev : |(((Fin.castSucc i : Fin (N + 1)) : ℤ) - j)| ≤ (k : ℤ)
      · have hprev' : |((i.val : ℤ) - (j.val : ℤ))| ≤ (k : ℤ) := by
          simpa [Fin.val_castSucc] using hprev
        have hE : j.val + k = i.val ∨ i.val + 1 + k = j.val := by
          exact hx.mp ⟨fun hc => False.elim (hcurr hc), fun hnp => False.elim (hnp hprev)⟩
        simp [putnam2008B6Band, putnam2008B6Sparse, hcurr', hprev', hE]
        rw [show (1 + 1 : ZMod 2) = 0 from CharTwo.add_self_eq_zero 1]
      · have hprev' : ¬ |((i.val : ℤ) - (j.val : ℤ))| ≤ (k : ℤ) := by
          simpa [Fin.val_castSucc] using hprev
        have hE : ¬ (j.val + k = i.val ∨ i.val + 1 + k = j.val) := by
          intro hE
          have hiff := hx.mpr hE
          exact hcurr (hiff.mpr hprev)
        simp [putnam2008B6Band, putnam2008B6Sparse, hcurr', hprev', hE]

lemma putnam2008B6_sparse_succ_mulVec_right {N k : ℕ} (v : Fin (N + 1) → ZMod 2)
    (i : Fin N) (hL : i.val < k) (hR : i.val + 1 + k < N + 1) :
    Matrix.mulVec (putnam2008B6Sparse N k) v i.succ = v ⟨i.val + 1 + k, hR⟩ := by
  simp [Matrix.mulVec, dotProduct, putnam2008B6Sparse]
  let right : Fin (N + 1) := ⟨i.val + 1 + k, hR⟩
  let f : Fin (N + 1) → ZMod 2 := fun x =>
    if x.val + k = i.val ∨ i.val + 1 + k = x.val then v x else 0
  calc
    (∑ x : Fin (N + 1), if x.val + k = i.val ∨ i.val + 1 + k = x.val then v x else 0)
        = f right := by
          apply Fintype.sum_eq_single right
          intro x hx
          have hEfalse : ¬ (x.val + k = i.val ∨ i.val + 1 + k = x.val) := by
            intro hE
            rcases hE with hE | hE
            · omega
            · apply hx
              ext
              simpa [right] using hE.symm
          simp [hEfalse]
    _ = v ⟨i.val + 1 + k, hR⟩ := by simp [f, right]

lemma putnam2008B6_sparse_succ_mulVec_left {N k : ℕ} (v : Fin (N + 1) → ZMod 2)
    (i : Fin N) (hL : k ≤ i.val) (hR : N + 1 ≤ i.val + 1 + k) :
    Matrix.mulVec (putnam2008B6Sparse N k) v i.succ = v ⟨i.val - k, by omega⟩ := by
  simp [Matrix.mulVec, dotProduct, putnam2008B6Sparse]
  let left : Fin (N + 1) := ⟨i.val - k, by omega⟩
  calc
    (∑ x : Fin (N + 1), if x.val + k = i.val ∨ i.val + 1 + k = x.val then v x else 0)
        = (if left.val + k = i.val ∨ i.val + 1 + k = left.val then v left else 0) := by
          apply Fintype.sum_eq_single left
          intro x hx
          have hEfalse : ¬ (x.val + k = i.val ∨ i.val + 1 + k = x.val) := by
            intro hE
            rcases hE with hE | hE
            · apply hx
              ext
              simp [left]
              omega
            · have : x.val < N + 1 := x.isLt
              omega
          simp [hEfalse]
    _ = v left := by
      simp [left]
      omega

lemma putnam2008B6_sparse_succ_mulVec_both {N k : ℕ} (v : Fin (N + 1) → ZMod 2)
    (i : Fin N) (hL : k ≤ i.val) (hR : i.val + 1 + k < N + 1) :
    Matrix.mulVec (putnam2008B6Sparse N k) v i.succ =
      v ⟨i.val - k, by omega⟩ + v ⟨i.val + 1 + k, hR⟩ := by
  simp [Matrix.mulVec, dotProduct, putnam2008B6Sparse]
  let left : Fin (N + 1) := ⟨i.val - k, by omega⟩
  let right : Fin (N + 1) := ⟨i.val + 1 + k, hR⟩
  have hne : right ≠ left := by
    intro h
    have := congrArg Fin.val h
    simp [left, right] at this
    omega
  let f : Fin (N + 1) → ZMod 2 := fun x =>
    if x.val + k = i.val ∨ i.val + 1 + k = x.val then v x else 0
  calc
    (∑ x : Fin (N + 1), if x.val + k = i.val ∨ i.val + 1 + k = x.val then v x else 0)
        = f left + ∑ x ∈ (Finset.univ.erase left), f x := by
          exact (Finset.add_sum_erase Finset.univ f (Finset.mem_univ left)).symm
    _ = v left + f right := by
          congr 1
          · simp [f, left]
            omega
          · apply Finset.sum_eq_single right
            · intro x hxmem hx
              have hEfalse : ¬ (x.val + k = i.val ∨ i.val + 1 + k = x.val) := by
                intro hE
                rcases hE with hE | hE
                · apply (Finset.mem_erase.mp hxmem).1
                  ext
                  simp [left]
                  omega
                · apply hx
                  ext
                  simp [right]
                  exact hE.symm
              simp [f, hEfalse]
            · intro hnot
              exact False.elim (hnot (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ right⟩))
    _ = v left + v right := by
          simp [f, right]

lemma putnam2008B6_sparse_succ_mulVec_none {N k : ℕ} (v : Fin (N + 1) → ZMod 2)
    (i : Fin N) (hL : i.val < k) (hR : N + 1 ≤ i.val + 1 + k) :
    Matrix.mulVec (putnam2008B6Sparse N k) v i.succ = 0 := by
  simp [Matrix.mulVec, dotProduct, putnam2008B6Sparse]
  apply Finset.sum_eq_zero
  intro x _hx
  have hEfalse : ¬ (x.val + k = i.val ∨ i.val + 1 + k = x.val) := by
    intro hE
    rcases hE with hE | hE
    · omega
    · have : x.val < N + 1 := x.isLt
      omega
  simp [hEfalse]

lemma putnam2008B6_sparse_zero_mulVec_single {N k a : ℕ} (v : Fin (N + 1) → ZMod 2)
    (ha : a < N + 1) (hak : a ≤ k)
    (hzero : ∀ j : Fin (N + 1), j.val ≤ k → j.val ≠ a → v j = 0) :
    Matrix.mulVec (putnam2008B6Sparse N k) v 0 = v ⟨a, ha⟩ := by
  simp [Matrix.mulVec, dotProduct, putnam2008B6Sparse]
  let target : Fin (N + 1) := ⟨a, ha⟩
  let f : Fin (N + 1) → ZMod 2 := fun x => if x.val ≤ k then v x else 0
  calc
    (∑ x : Fin (N + 1), if x.val ≤ k then v x else 0) = f target := by
      apply Fintype.sum_eq_single target
      intro x hx
      by_cases hxk : x.val ≤ k
      · have hxne : x.val ≠ a := by
          intro h
          apply hx
          ext
          exact h
        simp [hxk, hzero x hxk hxne]
      · simp [hxk]
    _ = v ⟨a, ha⟩ := by simp [f, target, hak]

lemma putnam2008B6_sparse_zero_mulVec_pair {N k a b : ℕ} (v : Fin (N + 1) → ZMod 2)
    (ha : a < N + 1) (hb : b < N + 1) (hab : a ≠ b) (hak : a ≤ k) (hbk : b ≤ k)
    (hzero : ∀ j : Fin (N + 1), j.val ≤ k → j.val ≠ a → j.val ≠ b → v j = 0) :
    Matrix.mulVec (putnam2008B6Sparse N k) v 0 = v ⟨a, ha⟩ + v ⟨b, hb⟩ := by
  simp [Matrix.mulVec, dotProduct, putnam2008B6Sparse]
  let left : Fin (N + 1) := ⟨a, ha⟩
  let right : Fin (N + 1) := ⟨b, hb⟩
  have hne : right ≠ left := by
    intro h
    apply hab
    have := congrArg Fin.val h
    simpa [left, right] using this.symm
  let f : Fin (N + 1) → ZMod 2 := fun x => if x.val ≤ k then v x else 0
  calc
    (∑ x : Fin (N + 1), if x.val ≤ k then v x else 0)
        = f left + ∑ x ∈ (Finset.univ.erase left), f x := by
          exact (Finset.add_sum_erase Finset.univ f (Finset.mem_univ left)).symm
    _ = v left + f right := by
          congr 1
          · simp [f, left, hak]
          · apply Finset.sum_eq_single right
            · intro x hxmem hx
              by_cases hxk : x.val ≤ k
              · have hxneleft : x.val ≠ a := by
                  intro hxa
                  apply (Finset.mem_erase.mp hxmem).1
                  ext
                  simpa [left] using hxa
                have hxneright : x.val ≠ b := by
                  intro hxb
                  apply hx
                  ext
                  simpa [right] using hxb
                simp [f, hxk, hzero x hxk hxneleft hxneright]
              · simp [f, hxk]
            · intro hnot
              exact False.elim (hnot (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ right⟩))
    _ = v ⟨a, ha⟩ + v ⟨b, hb⟩ := by simp [f, left, right, hbk]

lemma putnam2008B6_sparse_kernel_top_zero {N k a : ℕ} {v : Fin (N + 1) → ZMod 2}
    (hv : Matrix.mulVec (putnam2008B6Sparse N k) v = 0)
    (hka : k < a) (ha2 : a ≤ 2 * k) (han : a < N + 1) :
    v ⟨a, han⟩ = 0 := by
  let i : Fin N := ⟨a - k - 1, by omega⟩
  have hiL : i.val < k := by simp [i]; omega
  have hiR : i.val + 1 + k < N + 1 := by simp [i]; omega
  have hrow : Matrix.mulVec (putnam2008B6Sparse N k) v i.succ = 0 := by
    rw [hv]
    rfl
  rw [putnam2008B6_sparse_succ_mulVec_right v i hiL hiR] at hrow
  have hidx : (⟨i.val + 1 + k, hiR⟩ : Fin (N + 1)) = ⟨a, han⟩ := by
    ext
    simp [i]
    omega
  rwa [hidx] at hrow

lemma putnam2008B6_sparse_kernel_period {N k a : ℕ} {v : Fin (N + 1) → ZMod 2}
    (hv : Matrix.mulVec (putnam2008B6Sparse N k) v = 0)
    (hm : 2 * k + 1 ≤ a) (han : a < N + 1) :
    v ⟨a, han⟩ = v ⟨a - (2 * k + 1), by omega⟩ := by
  let i : Fin N := ⟨a - k - 1, by omega⟩
  have hiL : k ≤ i.val := by simp [i]; omega
  have hiR : i.val + 1 + k < N + 1 := by simp [i]; omega
  have hrow : Matrix.mulVec (putnam2008B6Sparse N k) v i.succ = 0 := by
    rw [hv]
    rfl
  rw [putnam2008B6_sparse_succ_mulVec_both v i hiL hiR] at hrow
  have hRL : v ⟨i.val + 1 + k, hiR⟩ = v ⟨i.val - k, by omega⟩ :=
    putnam2008B6_zmod_two_eq_of_add_eq_zero hrow
  have hidxR : (⟨i.val + 1 + k, hiR⟩ : Fin (N + 1)) = ⟨a, han⟩ := by
    ext
    simp [i]
    omega
  have hidxL : (⟨i.val - k, by omega⟩ : Fin (N + 1)) =
      ⟨a - (2 * k + 1), by omega⟩ := by
    ext
    simp [i]
    omega
  rwa [hidxR, hidxL] at hRL

lemma putnam2008B6_sparse_kernel_tail_zero {N k a : ℕ} {v : Fin (N + 1) → ZMod 2}
    (hv : Matrix.mulVec (putnam2008B6Sparse N k) v = 0)
    (haL : a + k < N) (haR : N + 1 ≤ a + (2 * k + 1)) :
    v ⟨a, by omega⟩ = 0 := by
  let i : Fin N := ⟨a + k, haL⟩
  have hiL : k ≤ i.val := by simp [i]
  have hiR : N + 1 ≤ i.val + 1 + k := by simp [i]; omega
  have hrow : Matrix.mulVec (putnam2008B6Sparse N k) v i.succ = 0 := by
    rw [hv]
    rfl
  rw [putnam2008B6_sparse_succ_mulVec_left v i hiL hiR] at hrow
  have hidx : (⟨i.val - k, by omega⟩ : Fin (N + 1)) = ⟨a, by omega⟩ := by
    ext
    simp [i]
  rwa [hidx] at hrow

lemma putnam2008B6_sparse_kernel_eq_mod {N k a : ℕ} {v : Fin (N + 1) → ZMod 2}
    (hv : Matrix.mulVec (putnam2008B6Sparse N k) v = 0) (han : a < N + 1) :
    v ⟨a, han⟩ =
      v ⟨a % (2 * k + 1), lt_of_le_of_lt (Nat.mod_le _ _) han⟩ := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
      by_cases hlt : a < 2 * k + 1
      · have hmod : a % (2 * k + 1) = a := Nat.mod_eq_of_lt hlt
        simp [hmod]
      · have hma : 2 * k + 1 ≤ a := le_of_not_gt hlt
        have han' : a - (2 * k + 1) < N + 1 := by omega
        have hlt_sub : a - (2 * k + 1) < a := by omega
        have hih := ih (a - (2 * k + 1)) hlt_sub han'
        have hmod : (a - (2 * k + 1)) % (2 * k + 1) = a % (2 * k + 1) :=
          (Nat.mod_eq_sub_mod hma).symm
        calc
          v ⟨a, han⟩ = v ⟨a - (2 * k + 1), by omega⟩ :=
            putnam2008B6_sparse_kernel_period hv hma han
          _ = v ⟨(a - (2 * k + 1)) % (2 * k + 1),
                lt_of_le_of_lt (Nat.mod_le _ _) han'⟩ := hih
          _ = v ⟨a % (2 * k + 1), lt_of_le_of_lt (Nat.mod_le _ _) han⟩ := by
            congr

lemma putnam2008B6_mod_tail_rem0 {n m b : ℕ} (hge : m ≤ n) (hrem : n % m = 0)
    (hb : b < m) :
    (n - m + b) % m = b := by
  have hnm : (n - m) % m = 0 := by
    rw [← Nat.mod_eq_sub_mod hge]
    exact hrem
  calc
    (n - m + b) % m = ((n - m) % m + b % m) % m := Nat.add_mod (n - m) b m
    _ = (0 + b) % m := by rw [hnm, Nat.mod_eq_of_lt hb]
    _ = b := by simpa using Nat.mod_eq_of_lt hb

lemma putnam2008B6_mod_tail_rem1 {n m b : ℕ} (hge : m ≤ n) (hrem : n % m = 1)
    (hbpos : 0 < b) (hb : b < m) :
    (n - m + (b - 1)) % m = b := by
  have hnm : (n - m) % m = 1 := by
    rw [← Nat.mod_eq_sub_mod hge]
    exact hrem
  have hb1 : (b - 1) % m = b - 1 := Nat.mod_eq_of_lt (by omega)
  calc
    (n - m + (b - 1)) % m =
        ((n - m) % m + (b - 1) % m) % m := Nat.add_mod (n - m) (b - 1) m
    _ = (1 + (b - 1)) % m := by rw [hnm, hb1]
    _ = b := by
      have h1 : 1 + (b - 1) = b := by omega
      rw [h1, Nat.mod_eq_of_lt hb]

lemma putnam2008B6_tail_not_residue {n k a r s : ℕ}
    (hr : n % (2 * k + 1) = r) (has : a % (2 * k + 1) = s)
    (hslt : s < r) (hdle : r - s ≤ k + 1)
    (haL : a + k + 1 < n) (haR : n ≤ a + (2 * k + 1)) : False := by
  let m := 2 * k + 1
  have hamod : a ≡ s [MOD m] := by
    have h := (Nat.mod_modEq a m).symm
    rwa [has] at h
  have hnmod : r ≡ n [MOD m] := by
    rw [← hr]
    exact Nat.mod_modEq n m
  have hsadd : s + (r - s) = r := by omega
  have hmod : a + (r - s) ≡ n [MOD m] := by
    have h1 : a + (r - s) ≡ s + (r - s) [MOD m] := hamod.add_right _
    exact h1.trans (by simpa [hsadd] using hnmod)
  have hlt : a + (r - s) < n := by omega
  have hle := hmod.add_le_of_lt hlt
  omega

lemma putnam2008B6_pairVec_low_kernel {N k r : ℕ} (hk : 0 < k)
    (hr : (N + 1) % (2 * k + 1) = r) (hrlo : 2 ≤ r) (hrhi : r ≤ k + 1) :
    Matrix.mulVec (putnam2008B6Sparse N k) (putnam2008B6PairVec N k 0 1) = 0 := by
  funext row
  cases row using Fin.cases with
  | zero =>
      have hrleN : r ≤ N + 1 := by
        rw [← hr]
        exact Nat.mod_le _ _
      have hN1 : 1 < N + 1 := by omega
      have hrow := putnam2008B6_sparse_zero_mulVec_pair
        (putnam2008B6PairVec N k 0 1) (N := N) (k := k) (a := 0) (b := 1)
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (by
          intro j hjk hj0 hj1
          have hjmod : j.val % (2 * k + 1) = j.val := Nat.mod_eq_of_lt (by omega)
          simp [putnam2008B6PairVec, hjmod, hj0, hj1])
      rw [hrow]
      simp [putnam2008B6PairVec, hk, Nat.ne_of_gt hk, CharTwo.add_self_eq_zero]
  | succ i =>
      by_cases hL : k ≤ i.val
      · by_cases hR : i.val + 1 + k < N + 1
        · rw [putnam2008B6_sparse_succ_mulVec_both
            (putnam2008B6PairVec N k 0 1) i hL hR]
          have hval :
              putnam2008B6PairVec N k 0 1 ⟨i.val + 1 + k, hR⟩ =
                putnam2008B6PairVec N k 0 1 ⟨i.val - k, by omega⟩ := by
            have hsum : i.val + 1 + k = (i.val - k) + (2 * k + 1) := by omega
            have hmod :
                (i.val + 1 + k) % (2 * k + 1) =
                  (i.val - k) % (2 * k + 1) := by
              rw [hsum, Nat.add_mod, Nat.mod_self, add_zero, Nat.mod_mod]
            simp [putnam2008B6PairVec, hmod]
          rw [hval, CharTwo.add_self_eq_zero]
          simp
        · have hRle : N + 1 ≤ i.val + 1 + k := le_of_not_gt hR
          rw [putnam2008B6_sparse_succ_mulVec_left
            (putnam2008B6PairVec N k 0 1) i hL hRle]
          have hnot :
              ¬ ((i.val - k) % (2 * k + 1) = 0 ∨
                (i.val - k) % (2 * k + 1) = 1) := by
            intro hs
            rcases hs with hs | hs
            · exact putnam2008B6_tail_not_residue (n := N + 1) (k := k)
                (a := i.val - k) (r := r) (s := 0) hr hs (by omega) (by omega)
                (by omega) (by omega)
            · exact putnam2008B6_tail_not_residue (n := N + 1) (k := k)
                (a := i.val - k) (r := r) (s := 1) hr hs (by omega) (by omega)
                (by omega) (by omega)
          simp [putnam2008B6PairVec, hnot]
      · have hLlt : i.val < k := lt_of_not_ge hL
        by_cases hR : i.val + 1 + k < N + 1
        · rw [putnam2008B6_sparse_succ_mulVec_right
            (putnam2008B6PairVec N k 0 1) i hLlt hR]
          have hmod : (i.val + 1 + k) % (2 * k + 1) = i.val + 1 + k :=
            Nat.mod_eq_of_lt (by omega)
          have hnot0 : i.val + 1 + k ≠ 0 := by omega
          have hnot1 : i.val + 1 + k ≠ 1 := by omega
          simp [putnam2008B6PairVec, hmod, hnot1]
        · have hRle : N + 1 ≤ i.val + 1 + k := le_of_not_gt hR
          rw [putnam2008B6_sparse_succ_mulVec_none
            (putnam2008B6PairVec N k 0 1) i hLlt hRle]
          simp

lemma putnam2008B6_pairVec_high_kernel {N k r : ℕ} (hk : 0 < k)
    (hr : (N + 1) % (2 * k + 1) = r) (hrlo : k + 1 < r) :
    Matrix.mulVec (putnam2008B6Sparse N k)
      (putnam2008B6PairVec N k (k - 1) k) = 0 := by
  funext row
  have hrlt : r < 2 * k + 1 := by
    rw [← hr]
    exact Nat.mod_lt _ (by omega)
  cases row using Fin.cases with
  | zero =>
      have hrleN : r ≤ N + 1 := by
        rw [← hr]
        exact Nat.mod_le _ _
      have hkN : k < N + 1 := by omega
      have hrow := putnam2008B6_sparse_zero_mulVec_pair
        (putnam2008B6PairVec N k (k - 1) k) (N := N) (k := k) (a := k - 1) (b := k)
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (by
          intro j hjk hjkm1 hjk'
          have hjmod : j.val % (2 * k + 1) = j.val := Nat.mod_eq_of_lt (by omega)
          simp [putnam2008B6PairVec, hjmod, hjkm1, hjk'])
      rw [hrow]
      simp [putnam2008B6PairVec, Nat.mod_eq_of_lt (by omega : k - 1 < 2 * k + 1),
        Nat.mod_eq_of_lt (by omega : k < 2 * k + 1)]
      rw [show (1 + 1 : ZMod 2) = 0 from CharTwo.add_self_eq_zero 1]
  | succ i =>
      by_cases hL : k ≤ i.val
      · by_cases hR : i.val + 1 + k < N + 1
        · rw [putnam2008B6_sparse_succ_mulVec_both
            (putnam2008B6PairVec N k (k - 1) k) i hL hR]
          have hval :
              putnam2008B6PairVec N k (k - 1) k ⟨i.val + 1 + k, hR⟩ =
                putnam2008B6PairVec N k (k - 1) k ⟨i.val - k, by omega⟩ := by
            have hsum : i.val + 1 + k = (i.val - k) + (2 * k + 1) := by omega
            have hmod :
                (i.val + 1 + k) % (2 * k + 1) =
                  (i.val - k) % (2 * k + 1) := by
              rw [hsum, Nat.add_mod, Nat.mod_self, add_zero, Nat.mod_mod]
            simp [putnam2008B6PairVec, hmod]
          rw [hval, CharTwo.add_self_eq_zero]
          simp
        · have hRle : N + 1 ≤ i.val + 1 + k := le_of_not_gt hR
          rw [putnam2008B6_sparse_succ_mulVec_left
            (putnam2008B6PairVec N k (k - 1) k) i hL hRle]
          have hnot :
              ¬ ((i.val - k) % (2 * k + 1) = k - 1 ∨
                (i.val - k) % (2 * k + 1) = k) := by
            intro hs
            rcases hs with hs | hs
            · exact putnam2008B6_tail_not_residue (n := N + 1) (k := k)
                (a := i.val - k) (r := r) (s := k - 1) hr hs (by omega) (by omega)
                (by omega) (by omega)
            · exact putnam2008B6_tail_not_residue (n := N + 1) (k := k)
                (a := i.val - k) (r := r) (s := k) hr hs (by omega) (by omega)
                (by omega) (by omega)
          simp [putnam2008B6PairVec, hnot]
      · have hLlt : i.val < k := lt_of_not_ge hL
        by_cases hR : i.val + 1 + k < N + 1
        · rw [putnam2008B6_sparse_succ_mulVec_right
            (putnam2008B6PairVec N k (k - 1) k) i hLlt hR]
          have hmod : (i.val + 1 + k) % (2 * k + 1) = i.val + 1 + k :=
            Nat.mod_eq_of_lt (by omega)
          have hnotkm1 : i.val + 1 + k ≠ k - 1 := by omega
          have hnotk : i.val + 1 + k ≠ k := by omega
          simp [putnam2008B6PairVec, hmod, hnotkm1]
        · have hRle : N + 1 ≤ i.val + 1 + k := le_of_not_gt hR
          rw [putnam2008B6_sparse_succ_mulVec_none
            (putnam2008B6PairVec N k (k - 1) k) i hLlt hRle]
          simp

lemma putnam2008B6_sparse_kernel_trivial_rem0 {N k : ℕ} (hk : 0 < k)
    (hrem : (N + 1) % (2 * k + 1) = 0) {v : Fin (N + 1) → ZMod 2}
    (hv : Matrix.mulVec (putnam2008B6Sparse N k) v = 0) : v = 0 := by
  let m := 2 * k + 1
  have hmle : m ≤ N + 1 := by
    by_contra h
    have hlt : N + 1 < m := lt_of_not_ge h
    have hmod : (N + 1) % m = N + 1 := Nat.mod_eq_of_lt hlt
    have hremm : (N + 1) % m = 0 := by simpa [m] using hrem
    rw [hmod] at hremm
    omega
  have hlt_base : ∀ (b : ℕ) (hb : b < k) (hbN : b < N + 1), v ⟨b, hbN⟩ = 0 := by
    intro b hb hbN
    let t := N + 1 - m + b
    have htL : t + k < N := by
      simp [t, m]
      omega
    have htR : N + 1 ≤ t + (2 * k + 1) := by
      simp [t, m]
      omega
    have htail := putnam2008B6_sparse_kernel_tail_zero (N := N) (k := k) (a := t)
      (v := v) hv htL htR
    have htlt : t < N + 1 := by
      simp [t, m]
      omega
    have hred := putnam2008B6_sparse_kernel_eq_mod (N := N) (k := k) (a := t)
      (v := v) hv htlt
    rw [hred] at htail
    have htmod : t % (2 * k + 1) = b := by
      simpa [t, m] using putnam2008B6_mod_tail_rem0 (n := N + 1) (m := m)
        (b := b) hmle (by simpa [m] using hrem) (by omega)
    have hidx :
        (⟨t % (2 * k + 1), lt_of_le_of_lt (Nat.mod_le _ _) htlt⟩ : Fin (N + 1)) =
          ⟨b, hbN⟩ := by
      ext
      exact htmod
    rwa [hidx] at htail
  have hkzero : v ⟨k, by omega⟩ = 0 := by
    have hzero : ∀ j : Fin (N + 1), j.val ≤ k → j.val ≠ k → v j = 0 := by
      intro j hjle hjne
      have hjlt : j.val < k := lt_of_le_of_ne hjle hjne
      have hz := hlt_base j.val hjlt j.isLt
      simpa using hz
    have hrow0 : Matrix.mulVec (putnam2008B6Sparse N k) v 0 = 0 := by
      rw [hv]
      rfl
    rw [putnam2008B6_sparse_zero_mulVec_single (N := N) (k := k) (a := k)
      v (by omega) (le_rfl) hzero] at hrow0
    exact hrow0
  funext x
  have hred := putnam2008B6_sparse_kernel_eq_mod (N := N) (k := k) (a := x.val)
    (v := v) hv x.isLt
  rw [hred]
  let r := x.val % (2 * k + 1)
  by_cases hrle : r ≤ k
  · by_cases hrk : r = k
    · have hidx :
          (⟨x.val % (2 * k + 1), lt_of_le_of_lt (Nat.mod_le _ _) x.isLt⟩ :
            Fin (N + 1)) = ⟨k, by omega⟩ := by
        ext
        simpa [r] using hrk
      rwa [hidx]
    · have hrlt : r < k := lt_of_le_of_ne hrle hrk
      have hrN : r < N + 1 := by
        dsimp [r]
        exact lt_of_le_of_lt (Nat.mod_le _ _) x.isLt
      have hz := hlt_base r hrlt hrN
      have hidx :
          (⟨x.val % (2 * k + 1), lt_of_le_of_lt (Nat.mod_le _ _) x.isLt⟩ :
            Fin (N + 1)) = ⟨r, hrN⟩ := by
        ext
        rfl
      rwa [hidx]
  · have hrgt : k < r := lt_of_not_ge hrle
    have hrN : r < N + 1 := by
      dsimp [r]
      exact lt_of_le_of_lt (Nat.mod_le _ _) x.isLt
    have hr2 : r ≤ 2 * k := by
      have hrltm : r < 2 * k + 1 := by
        dsimp [r]
        exact Nat.mod_lt _ (by omega)
      omega
    have hz := putnam2008B6_sparse_kernel_top_zero (N := N) (k := k) (a := r)
      (v := v) hv hrgt hr2 hrN
    have hidx :
        (⟨x.val % (2 * k + 1), lt_of_le_of_lt (Nat.mod_le _ _) x.isLt⟩ :
          Fin (N + 1)) = ⟨r, hrN⟩ := by
      ext
      rfl
    rwa [hidx]

lemma putnam2008B6_sparse_kernel_trivial_rem1 {N k : ℕ} (hk : 0 < k)
    (hrem : (N + 1) % (2 * k + 1) = 1) {v : Fin (N + 1) → ZMod 2}
    (hv : Matrix.mulVec (putnam2008B6Sparse N k) v = 0) : v = 0 := by
  let m := 2 * k + 1
  have hbase_pos :
      ∀ (b : ℕ) (hbpos : 0 < b) (_hbk : b ≤ k) (hbN : b < N + 1),
        v ⟨b, hbN⟩ = 0 := by
    intro b hbpos hbk hbN
    have hmle : m ≤ N + 1 := by
      by_contra h
      have hlt : N + 1 < m := lt_of_not_ge h
      have hmod : (N + 1) % m = N + 1 := Nat.mod_eq_of_lt hlt
      have hremm : (N + 1) % m = 1 := by simpa [m] using hrem
      rw [hmod] at hremm
      omega
    let t := N + 1 - m + (b - 1)
    have htL : t + k < N := by
      simp [t, m]
      omega
    have htR : N + 1 ≤ t + (2 * k + 1) := by
      simp [t, m]
      omega
    have htail := putnam2008B6_sparse_kernel_tail_zero (N := N) (k := k) (a := t)
      (v := v) hv htL htR
    have htlt : t < N + 1 := by
      simp [t, m]
      omega
    have hred := putnam2008B6_sparse_kernel_eq_mod (N := N) (k := k) (a := t)
      (v := v) hv htlt
    rw [hred] at htail
    have htmod : t % (2 * k + 1) = b := by
      simpa [t, m] using putnam2008B6_mod_tail_rem1 (n := N + 1) (m := m)
        (b := b) hmle (by simpa [m] using hrem) hbpos (by omega)
    have hidx :
        (⟨t % (2 * k + 1), lt_of_le_of_lt (Nat.mod_le _ _) htlt⟩ : Fin (N + 1)) =
          ⟨b, hbN⟩ := by
      ext
      exact htmod
    rwa [hidx] at htail
  have hzero0 : v ⟨0, by omega⟩ = 0 := by
    have hzero : ∀ j : Fin (N + 1), j.val ≤ k → j.val ≠ 0 → v j = 0 := by
      intro j hjle hjne
      have hjpos : 0 < j.val := Nat.pos_of_ne_zero hjne
      have hz := hbase_pos j.val hjpos hjle j.isLt
      simpa using hz
    have hrow0 : Matrix.mulVec (putnam2008B6Sparse N k) v 0 = 0 := by
      rw [hv]
      rfl
    rw [putnam2008B6_sparse_zero_mulVec_single (N := N) (k := k) (a := 0)
      v (by omega) (by omega) hzero] at hrow0
    exact hrow0
  funext x
  have hred := putnam2008B6_sparse_kernel_eq_mod (N := N) (k := k) (a := x.val)
    (v := v) hv x.isLt
  rw [hred]
  let r := x.val % (2 * k + 1)
  by_cases hrzero : r = 0
  · have hidx :
        (⟨x.val % (2 * k + 1), lt_of_le_of_lt (Nat.mod_le _ _) x.isLt⟩ :
          Fin (N + 1)) = ⟨0, by omega⟩ := by
      ext
      simpa [r] using hrzero
    rwa [hidx]
  · by_cases hrle : r ≤ k
    · have hrpos : 0 < r := Nat.pos_of_ne_zero hrzero
      have hrN : r < N + 1 := by
        dsimp [r]
        exact lt_of_le_of_lt (Nat.mod_le _ _) x.isLt
      have hz := hbase_pos r hrpos hrle hrN
      have hidx :
          (⟨x.val % (2 * k + 1), lt_of_le_of_lt (Nat.mod_le _ _) x.isLt⟩ :
            Fin (N + 1)) = ⟨r, hrN⟩ := by
        ext
        rfl
      rwa [hidx]
    · have hrgt : k < r := lt_of_not_ge hrle
      have hrN : r < N + 1 := by
        dsimp [r]
        exact lt_of_le_of_lt (Nat.mod_le _ _) x.isLt
      have hr2 : r ≤ 2 * k := by
        have hrltm : r < 2 * k + 1 := by
          dsimp [r]
          exact Nat.mod_lt _ (by omega)
        omega
      have hz := putnam2008B6_sparse_kernel_top_zero (N := N) (k := k) (a := r)
        (v := v) hv hrgt hr2 hrN
      have hidx :
          (⟨x.val % (2 * k + 1), lt_of_le_of_lt (Nat.mod_le _ _) x.isLt⟩ :
            Fin (N + 1)) = ⟨r, hrN⟩ := by
        ext
        rfl
      rw [hidx]
      simpa using hz

lemma putnam2008B6_det_sparse_eq_one_iff (N k : ℕ) (hk : 0 < k) :
    (putnam2008B6Sparse N k).det = 1 ↔
      (N + 1) % (2 * k + 1) = 0 ∨ (N + 1) % (2 * k + 1) = 1 := by
  constructor
  · intro hdet
    have hdet_ne : (putnam2008B6Sparse N k).det ≠ 0 := by
      rw [hdet]
      exact one_ne_zero
    by_contra hbad
    push_neg at hbad
    let r := (N + 1) % (2 * k + 1)
    have hr : (N + 1) % (2 * k + 1) = r := rfl
    have hrne0 : r ≠ 0 := by
      intro h
      exact hbad.1 (by simpa [r] using h)
    have hrne1 : r ≠ 1 := by
      intro h
      exact hbad.2 (by simpa [r] using h)
    by_cases hrle : r ≤ k + 1
    · have hrlo : 2 ≤ r := by
        have hrpos : 0 < r := Nat.pos_of_ne_zero hrne0
        omega
      let v := putnam2008B6PairVec N k 0 1
      have hvker : Matrix.mulVec (putnam2008B6Sparse N k) v = 0 :=
        putnam2008B6_pairVec_low_kernel hk hr hrlo hrle
      have hvne : v ≠ 0 := by
        intro hv
        have h0 := congr_fun hv (0 : Fin (N + 1))
        simp [v, putnam2008B6PairVec] at h0
      have hzero : (putnam2008B6Sparse N k).det = 0 :=
        (Matrix.exists_mulVec_eq_zero_iff (M := putnam2008B6Sparse N k)).mp
          ⟨v, hvne, hvker⟩
      exact hdet_ne hzero
    · have hrgt : k + 1 < r := lt_of_not_ge hrle
      let v := putnam2008B6PairVec N k (k - 1) k
      have hvker : Matrix.mulVec (putnam2008B6Sparse N k) v = 0 :=
        putnam2008B6_pairVec_high_kernel hk hr hrgt
      have hvne : v ≠ 0 := by
        intro hv
        have hrleN : r ≤ N + 1 := by
          rw [← hr]
          exact Nat.mod_le _ _
        have hkN : k < N + 1 := by omega
        have hkmod : k % (2 * k + 1) = k := Nat.mod_eq_of_lt (by omega)
        have h0 := congr_fun hv (⟨k, hkN⟩ : Fin (N + 1))
        simp [v, putnam2008B6PairVec, hkmod] at h0
      have hzero : (putnam2008B6Sparse N k).det = 0 :=
        (Matrix.exists_mulVec_eq_zero_iff (M := putnam2008B6Sparse N k)).mp
          ⟨v, hvne, hvker⟩
      exact hdet_ne hzero
  · intro hrem
    have htriv : ∀ v : Fin (N + 1) → ZMod 2,
        Matrix.mulVec (putnam2008B6Sparse N k) v = 0 → v = 0 := by
      intro v hv
      rcases hrem with hrem | hrem
      · exact putnam2008B6_sparse_kernel_trivial_rem0 hk hrem hv
      · exact putnam2008B6_sparse_kernel_trivial_rem1 hk hrem hv
    have hdet_ne : (putnam2008B6Sparse N k).det ≠ 0 := by
      intro hdet0
      rcases (Matrix.exists_mulVec_eq_zero_iff (M := putnam2008B6Sparse N k)).mpr hdet0
        with ⟨v, hvne, hvker⟩
      exact hvne (htriv v hvker)
    exact putnam2008B6_zmod_two_eq_one_of_ne_zero _ hdet_ne
/--
Let $n$ and $k$ be positive integers. Say that a permutation $\sigma$ of $\{1,2,\dots,n\} is $k-limited$ if \|\sigma(i) - i\| \leq k$ for all $i$. Prove that the number of $k-limited$ permutations $\{1,2,\dots,n\}$ is odd if and only if $n \equiv 0$ or $1 (mod 2k+1)$.
-/
theorem putnam_2008_b6
(n k : ℕ)
(hnk : n > 0 ∧ k > 0)
: Odd (Set.ncard {s : Equiv.Perm (Fin n) | klimited k n s}) ↔ (n ≡ 0 [MOD 2*k+1] ∨ n ≡ 1 [MOD 2*k+1]) := by
  cases n with
  | zero =>
      omega
  | succ N =>
      have hk : 0 < k := hnk.2
      have hcount :
          ((Set.ncard {s : Equiv.Perm (Fin (N + 1)) | klimited k (N + 1) s}) : ZMod 2) =
            (putnam2008B6Sparse N k).det := by
        rw [← putnam2008B6_det_band_eq_ncard (N + 1) k,
          putnam2008B6_det_band_eq_det_sparse N k]
      have hm1 : 1 < 2 * k + 1 := by omega
      have hmod0 : ((N + 1) ≡ 0 [MOD 2 * k + 1]) ↔
          (N + 1) % (2 * k + 1) = 0 := by
        rw [Nat.ModEq, Nat.zero_mod]
      have hmod1 : ((N + 1) ≡ 1 [MOD 2 * k + 1]) ↔
          (N + 1) % (2 * k + 1) = 1 := by
        rw [Nat.ModEq, Nat.mod_eq_of_lt hm1]
      rw [← ZMod.natCast_eq_one_iff_odd]
      rw [hcount]
      rw [putnam2008B6_det_sparse_eq_one_iff N k hk]
      simp [hmod0, hmod1]
