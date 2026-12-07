import Mathlib

open Function

namespace Putnam2015B5

open Equiv

def good (n : ℕ) (e : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, Nat.dist i.1 j.1 = 1 → Nat.dist (e i).1 (e j).1 ≤ 2

def finIccEquiv (n : ℕ) : Fin n ≃ Finset.Icc 1 n where
  toFun i := ⟨i.1 + 1, by
    rw [Finset.mem_Icc]
    omega⟩
  invFun x := ⟨x.1 - 1, by
    have hx := x.2
    rw [Finset.mem_Icc] at hx
    omega⟩
  left_inv i := by
    ext
    simp
  right_inv x := by
    ext
    have hx := x.2
    rw [Finset.mem_Icc] at hx
    simp
    omega

def originalGood (n : ℕ) (pi : Finset.Icc 1 n → Finset.Icc 1 n) : Prop :=
  Bijective pi ∧
    ∀ i j : Finset.Icc 1 n,
      Nat.dist i j = 1 → Nat.dist (pi i) (pi j) ≤ 2

lemma dist_sub_one_sub_one {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Nat.dist (a - 1) (b - 1) = Nat.dist a b := by
  unfold Nat.dist
  omega

lemma dist_sub_three_sub_three {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) :
    Nat.dist (a - 3) (b - 3) = Nat.dist a b := by
  unfold Nat.dist
  omega

lemma fin_val_ofNat_of_lt (n k : ℕ) [NeZero n] (h : k < n) :
    ((OfNat.ofNat k : Fin n) : ℕ) = k := by
  rw [Fin.coe_ofNat_eq_mod]
  exact Nat.mod_eq_of_lt h

noncomputable def originalToFinPerm
    (n : ℕ) (pi : Finset.Icc 1 n → Finset.Icc 1 n) (hpi : Bijective pi) :
    Equiv.Perm (Fin n) :=
  ((finIccEquiv n).trans (Equiv.ofBijective pi hpi)).trans (finIccEquiv n).symm

lemma originalToFinPerm_good
    (n : ℕ) (pi : Finset.Icc 1 n → Finset.Icc 1 n) (hpi : originalGood n pi) :
    good n (originalToFinPerm n pi hpi.1) := by
  intro i j hij
  have hd :
      Nat.dist ((finIccEquiv n i : Finset.Icc 1 n) : ℕ)
        ((finIccEquiv n j : Finset.Icc 1 n) : ℕ) = 1 := by
    change Nat.dist (i.1 + 1) (j.1 + 1) = 1
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
      (Nat.dist_add_add_right i.1 1 j.1).trans hij
  have h := hpi.2 (finIccEquiv n i) (finIccEquiv n j) hd
  rw [show (originalToFinPerm n pi hpi.1 i).1 = (pi (finIccEquiv n i)).1 - 1 by rfl]
  rw [show (originalToFinPerm n pi hpi.1 j).1 = (pi (finIccEquiv n j)).1 - 1 by rfl]
  rw [dist_sub_one_sub_one]
  · exact h
  · have hx := (pi (finIccEquiv n i)).2
    rw [Finset.mem_Icc] at hx
    exact hx.1
  · have hx := (pi (finIccEquiv n j)).2
    rw [Finset.mem_Icc] at hx
    exact hx.1

noncomputable def finPermToOriginal
    (n : ℕ) (e : Equiv.Perm (Fin n)) :
    Finset.Icc 1 n → Finset.Icc 1 n :=
  fun x => finIccEquiv n (e ((finIccEquiv n).symm x))

lemma finPermToOriginal_bijective (n : ℕ) (e : Equiv.Perm (Fin n)) :
    Bijective (finPermToOriginal n e) := by
  exact (((finIccEquiv n).symm.trans e).trans (finIccEquiv n)).bijective

lemma finPermToOriginal_good
    (n : ℕ) (e : Equiv.Perm (Fin n)) (he : good n e) :
    originalGood n (finPermToOriginal n e) := by
  refine ⟨finPermToOriginal_bijective n e, ?_⟩
  intro x y hxy
  have hxmem := x.2
  have hymem := y.2
  rw [Finset.mem_Icc] at hxmem hymem
  have hidx :
      Nat.dist (((finIccEquiv n).symm x).1) (((finIccEquiv n).symm y).1) = 1 := by
    rw [show (((finIccEquiv n).symm x).1) = x.1 - 1 by rfl]
    rw [show (((finIccEquiv n).symm y).1) = y.1 - 1 by rfl]
    rw [dist_sub_one_sub_one hxmem.1 hymem.1]
    exact hxy
  have h := he ((finIccEquiv n).symm x) ((finIccEquiv n).symm y) hidx
  change Nat.dist ((finIccEquiv n (e ((finIccEquiv n).symm x)) : Finset.Icc 1 n) : ℕ)
      ((finIccEquiv n (e ((finIccEquiv n).symm y)) : Finset.Icc 1 n) : ℕ) ≤ 2
  change Nat.dist ((e ((finIccEquiv n).symm x)).1 + 1)
      ((e ((finIccEquiv n).symm y)).1 + 1) ≤ 2
  simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
    (Nat.dist_add_add_right (e ((finIccEquiv n).symm x)).1 1
      (e ((finIccEquiv n).symm y)).1).trans_le h

noncomputable def originalFinEquiv (n : ℕ) :
    {pi : Finset.Icc 1 n → Finset.Icc 1 n // originalGood n pi} ≃
      {e : Equiv.Perm (Fin n) // good n e} where
  toFun pi := ⟨originalToFinPerm n pi.1 pi.2.1, originalToFinPerm_good n pi.1 pi.2⟩
  invFun e := ⟨finPermToOriginal n e.1, finPermToOriginal_good n e.1 e.2⟩
  left_inv pi := by
    ext x
    change ((finIccEquiv n
        (originalToFinPerm n pi.1 pi.2.1 ((finIccEquiv n).symm x)) : Finset.Icc 1 n) : ℕ) =
      (pi.1 x : ℕ)
    simp [originalToFinPerm]
  right_inv e := by
    ext x
    rfl

def seqGood (n : ℕ) (f : Fin n → Fin n) : Prop :=
  Bijective f ∧
    ∀ i j : Fin n, Nat.dist i.1 j.1 = 1 → Nat.dist (f i).1 (f j).1 ≤ 2

def seqAdjGoodSucc (m : ℕ) (f : Fin (m + 1) → Fin (m + 1)) : Prop :=
  Bijective f ∧
    ∀ i : Fin m, Nat.dist (f i.castSucc).1 (f i.succ).1 ≤ 2

lemma nat_dist_eq_one_iff {a b : ℕ} :
    Nat.dist a b = 1 ↔ a + 1 = b ∨ b + 1 = a := by
  unfold Nat.dist
  omega

lemma seqGood_succ_iff_seqAdjGoodSucc (m : ℕ) (f : Fin (m + 1) → Fin (m + 1)) :
    seqGood (m + 1) f ↔ seqAdjGoodSucc m f := by
  constructor
  · intro hf
    refine ⟨hf.1, ?_⟩
    intro i
    exact hf.2 i.castSucc i.succ (by
      rw [nat_dist_eq_one_iff]
      left
      simp)
  · intro hf
    refine ⟨hf.1, ?_⟩
    intro i j hij
    rw [nat_dist_eq_one_iff] at hij
    rcases hij with hij | hij
    · have hi : i.1 < m := by
        have hjlt := j.2
        omega
      have h := hf.2 ⟨i.1, hi⟩
      simpa [Fin.ext_iff, hij] using h
    · have hj : j.1 < m := by
        have hilt := i.2
        omega
      have h := hf.2 ⟨j.1, hj⟩
      simpa [Fin.ext_iff, hij, Nat.dist_comm] using h

noncomputable def permSeqEquiv (n : ℕ) :
    {e : Equiv.Perm (Fin n) // good n e} ≃
      {f : Fin n → Fin n // seqGood n f} where
  toFun e := ⟨e.1, e.1.bijective, e.2⟩
  invFun f := ⟨Equiv.ofBijective f.1 f.2.1, f.2.2⟩
  left_inv e := by
    ext i
    rfl
  right_inv f := by
    ext i
    rfl

noncomputable def seqGoodCount (n : ℕ) : ℕ := by
  classical
  exact Fintype.card {f : Fin n → Fin n // seqGood n f}

def seqStarts (n k : ℕ) (f : Fin n → Fin n) : Prop :=
  ∃ h : 0 < n, (f ⟨0, h⟩).1 = k

noncomputable def seqStartCount (n k : ℕ) : ℕ := by
  classical
  exact Fintype.card
    {f : Fin n → Fin n // seqGood n f ∧ seqStarts n k f}

def seqEdge01At (n : ℕ) (f : Fin (n + 1) → Fin (n + 1)) (i : Fin n) : Prop :=
  ((f i.castSucc).1 = 0 ∧ (f i.succ).1 = 1) ∨
    ((f i.castSucc).1 = 1 ∧ (f i.succ).1 = 0)

noncomputable def seqEdge01Count (n : ℕ) : ℕ := by
  classical
  exact Fintype.card
    {x : (f : Fin (n + 1) → Fin (n + 1)) × Fin n //
      seqGood (n + 1) x.1 ∧ seqEdge01At n x.1 x.2}

abbrev SeqStartZero (n : ℕ) : Type :=
  {f : Fin n → Fin n // seqGood n f ∧ seqStarts n 0 f}

def zigVal (n i : ℕ) : ℕ :=
  if 2 * i < n then 2 * i else 2 * (n - 1 - i) + 1

lemma zigVal_lt (n : ℕ) (i : Fin n) : zigVal n i.1 < n := by
  dsimp [zigVal]
  split_ifs with h
  · exact h
  · have hi := i.2
    omega

def zig (n : ℕ) : Fin n → Fin n :=
  fun i => ⟨zigVal n i.1, zigVal_lt n i⟩

lemma zig_injective (n : ℕ) : Injective (zig n) := by
  intro i j hij
  apply Fin.ext
  have hv := congrArg (fun z : Fin n => z.1) hij
  dsimp [zig, zigVal] at hv
  split_ifs at hv <;>
    have hit := i.2 <;>
    have hjt := j.2 <;>
    omega

lemma zig_bijective (n : ℕ) : Bijective (zig n) := by
  classical
  exact (zig_injective n).bijective_of_finite

lemma zig_adj (n : ℕ) (i : Fin n) :
    Nat.dist (zig (n + 1) i.castSucc).1 (zig (n + 1) i.succ).1 ≤ 2 := by
  dsimp [zig, zigVal]
  split_ifs <;> unfold Nat.dist <;> omega

lemma zig_seqGood (n : ℕ) : seqGood n (zig n) := by
  classical
  cases n with
  | zero =>
      exact ⟨zig_bijective 0, by intro i; exact i.elim0⟩
  | succ n =>
      rw [seqGood_succ_iff_seqAdjGoodSucc]
      exact ⟨zig_bijective (n + 1), zig_adj n⟩

lemma zig_start_zero (n : ℕ) :
    seqStarts (n + 1) 0 (zig (n + 1)) := by
  refine ⟨Nat.succ_pos n, ?_⟩
  simp [zig, zigVal]

lemma zig_val_zero (n : ℕ) :
    (zig (n + 1) (0 : Fin (n + 1))).1 = 0 := by
  simpa using (zig_start_zero n).choose_spec

lemma zig_val_one_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    (zig n ⟨1, by omega⟩).1 = 2 := by
  change zigVal n 1 = 2
  rw [zigVal, if_pos (by omega)]

lemma zig_val_two_ne_one_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    (zig n ⟨2, by omega⟩).1 ≠ 1 := by
  change zigVal n 2 ≠ 1
  rw [zigVal]
  split_ifs <;> omega

lemma zig_last_one (m : ℕ) :
    (zig (m + 2) (Fin.last (m + 1))).1 = 1 := by
  simp [zig, zigVal]
  omega

lemma zig_penultimate_three (m : ℕ) :
    (zig (m + 4) ⟨m + 2, by omega⟩).1 = 3 := by
  change zigVal (m + 4) (m + 2) = 3
  rw [zigVal]
  split_ifs <;> omega

lemma zig_middle_val (m : ℕ) (i : Fin (m + 2)) :
    (zig (m + 6) ⟨i.1 + 2, by omega⟩).1 = (zig (m + 2) i).1 + 4 := by
  dsimp [zig, zigVal]
  split_ifs <;>
    have hi := i.2 <;>
    omega

lemma dist_sub_four_sub_four {a b : ℕ} (ha : 4 ≤ a) (hb : 4 ≤ b) :
    Nat.dist (a - 4) (b - 4) = Nat.dist a b := by
  unfold Nat.dist
  omega

lemma value_ne_of_ne_index {n : ℕ} {f : Fin n → Fin n} (hinj : Injective f)
    {i j : Fin n} (hij : i ≠ j) {v : ℕ}
    (hj : (f j).1 = v) : (f i).1 ≠ v := by
  intro hi
  apply hij
  apply hinj
  ext
  rw [hi, hj]

lemma startEnd_first_two {m : ℕ} {f : Fin (m + 3) → Fin (m + 3)}
    (hf : seqGood (m + 3) f)
    (h0 : (f (0 : Fin (m + 3))).1 = 0)
    (hend : (f (Fin.last (m + 2))).1 = 1) :
    (f (1 : Fin (m + 3))).1 = 2 := by
  have hidx : Nat.dist ((0 : Fin (m + 3)) : ℕ) ((1 : Fin (m + 3)) : ℕ) = 1 := by
    rw [nat_dist_eq_one_iff]
    left
    simp
  have hd := hf.2 (0 : Fin (m + 3)) (1 : Fin (m + 3)) hidx
  have hne0 : (f (1 : Fin (m + 3))).1 ≠ 0 := by
    exact value_ne_of_ne_index hf.1.1 (by
      intro h
      have hv := congrArg (fun z : Fin (m + 3) => z.1) h
      simp at hv) h0
  have hne1 : (f (1 : Fin (m + 3))).1 ≠ 1 := by
    exact value_ne_of_ne_index hf.1.1 (by
      intro h
      have hv := congrArg (fun z : Fin (m + 3) => z.1) h
      simp at hv) hend
  unfold Nat.dist at hd
  omega

lemma startEnd_penultimate_three {m : ℕ} {f : Fin (m + 4) → Fin (m + 4)}
    (hf : seqGood (m + 4) f)
    (h0 : (f (0 : Fin (m + 4))).1 = 0)
    (hfirst : (f (1 : Fin (m + 4))).1 = 2)
    (hend : (f (Fin.last (m + 3))).1 = 1) :
    (f ⟨m + 2, by omega⟩).1 = 3 := by
  let p : Fin (m + 4) := ⟨m + 2, by omega⟩
  have hidx : Nat.dist p.1 (Fin.last (m + 3)).1 = 1 := by
    dsimp [p]
    unfold Nat.dist
    omega
  have hd := hf.2 p (Fin.last (m + 3)) hidx
  have hne0 : (f p).1 ≠ 0 := by
    exact value_ne_of_ne_index hf.1.1 (by
      intro h
      have hv := congrArg (fun z : Fin (m + 4) => z.1) h
      dsimp [p] at hv
      simp at hv) h0
  have hne1 : (f p).1 ≠ 1 := by
    exact value_ne_of_ne_index hf.1.1 (by
      intro h
      have hv := congrArg (fun z : Fin (m + 4) => z.1) h
      dsimp [p] at hv
      simp at hv) hend
  have hne2 : (f p).1 ≠ 2 := by
    exact value_ne_of_ne_index hf.1.1 (by
      intro h
      have hv := congrArg (fun z : Fin (m + 4) => z.1) h
      dsimp [p] at hv
      simp at hv) hfirst
  unfold Nat.dist at hd
  have hcases : (f p).1 = 0 ∨ (f p).1 = 1 ∨ (f p).1 = 2 ∨ (f p).1 = 3 := by
    omega
  rcases hcases with h | h | h | h
  · exact (hne0 h).elim
  · exact (hne1 h).elim
  · exact (hne2 h).elim
  · exact h

lemma middleStartEnd_value_ge_four {m : ℕ} {f : Fin (m + 6) → Fin (m + 6)}
    (hf : Bijective f)
    (h0 : (f (0 : Fin (m + 6))).1 = 0)
    (hfirst : (f (1 : Fin (m + 6))).1 = 2)
    (hpen : (f ⟨m + 4, by omega⟩).1 = 3)
    (hend : (f (Fin.last (m + 5))).1 = 1) (i : Fin (m + 2)) :
    4 ≤ (f ⟨i.1 + 2, by omega⟩).1 := by
  let p : Fin (m + 6) := ⟨i.1 + 2, by omega⟩
  change 4 ≤ (f p).1
  have hne0 : (f p).1 ≠ 0 := by
    exact value_ne_of_ne_index hf.1 (by
      intro h
      have hv := congrArg (fun z : Fin (m + 6) => z.1) h
      dsimp [p] at hv
      simp at hv) h0
  have hne1 : (f p).1 ≠ 1 := by
    exact value_ne_of_ne_index hf.1 (by
      intro h
      have hv := congrArg (fun z : Fin (m + 6) => z.1) h
      dsimp [p] at hv
      simp at hv
      omega) hend
  have hne2 : (f p).1 ≠ 2 := by
    exact value_ne_of_ne_index hf.1 (by
      intro h
      have hv := congrArg (fun z : Fin (m + 6) => z.1) h
      dsimp [p] at hv
      simp at hv) hfirst
  have hne3 : (f p).1 ≠ 3 := by
    exact value_ne_of_ne_index hf.1 (by
      intro h
      have hv := congrArg (fun z : Fin (m + 6) => z.1) h
      dsimp [p] at hv
      simp at hv
      have hi := i.2
      omega) hpen
  by_contra hlt
  have hcases : (f p).1 = 0 ∨ (f p).1 = 1 ∨ (f p).1 = 2 ∨ (f p).1 = 3 := by
    omega
  rcases hcases with h | h | h | h
  · exact hne0 h
  · exact hne1 h
  · exact hne2 h
  · exact hne3 h

noncomputable def dropStartEnd (m : ℕ) (f : Fin (m + 6) → Fin (m + 6))
    (hf : Bijective f)
    (h0 : (f (0 : Fin (m + 6))).1 = 0)
    (hfirst : (f (1 : Fin (m + 6))).1 = 2)
    (hpen : (f ⟨m + 4, by omega⟩).1 = 3)
    (hend : (f (Fin.last (m + 5))).1 = 1) : Fin (m + 2) → Fin (m + 2) :=
  fun i => ⟨(f ⟨i.1 + 2, by omega⟩).1 - 4, by
    have hge := middleStartEnd_value_ge_four hf h0 hfirst hpen hend i
    have hlt := (f ⟨i.1 + 2, by omega⟩).2
    omega⟩

lemma dropStartEnd_bijective {m : ℕ} {f : Fin (m + 6) → Fin (m + 6)}
    (hf : Bijective f)
    (h0 : (f (0 : Fin (m + 6))).1 = 0)
    (hfirst : (f (1 : Fin (m + 6))).1 = 2)
    (hpen : (f ⟨m + 4, by omega⟩).1 = 3)
    (hend : (f (Fin.last (m + 5))).1 = 1) :
    Bijective (dropStartEnd m f hf h0 hfirst hpen hend) := by
  classical
  refine (show Injective (dropStartEnd m f hf h0 hfirst hpen hend) from ?_).bijective_of_finite
  intro i j hij
  have hgei := middleStartEnd_value_ge_four hf h0 hfirst hpen hend i
  have hgej := middleStartEnd_value_ge_four hf h0 hfirst hpen hend j
  have hvsub := congrArg (fun z : Fin (m + 2) => z.1) hij
  simp [dropStartEnd] at hvsub
  have hv : (f ⟨i.1 + 2, by omega⟩).1 = (f ⟨j.1 + 2, by omega⟩).1 := by
    omega
  have hp : (⟨i.1 + 2, by omega⟩ : Fin (m + 6)) =
      (⟨j.1 + 2, by omega⟩ : Fin (m + 6)) := hf.1 (Fin.ext hv)
  apply Fin.ext
  have hpv := congrArg (fun z : Fin (m + 6) => z.1) hp
  change i.1 = j.1
  have hpv' : i.1 + 2 = j.1 + 2 := by
    simpa using hpv
  omega

lemma dropStartEnd_seqGood {m : ℕ} {f : Fin (m + 6) → Fin (m + 6)}
    (hf : seqGood (m + 6) f)
    (h0 : (f (0 : Fin (m + 6))).1 = 0)
    (hfirst : (f (1 : Fin (m + 6))).1 = 2)
    (hpen : (f ⟨m + 4, by omega⟩).1 = 3)
    (hend : (f (Fin.last (m + 5))).1 = 1) :
    seqGood (m + 2) (dropStartEnd m f hf.1 h0 hfirst hpen hend) := by
  classical
  rw [seqGood_succ_iff_seqAdjGoodSucc]
  refine ⟨dropStartEnd_bijective hf.1 h0 hfirst hpen hend, ?_⟩
  intro i
  let p : Fin (m + 6) := ⟨i.1 + 2, by omega⟩
  let q : Fin (m + 6) := ⟨i.1 + 3, by omega⟩
  have hidx : Nat.dist p.1 q.1 = 1 := by
    dsimp [p, q]
    unfold Nat.dist
    omega
  have h := hf.2 p q hidx
  have hpge : 4 ≤ (f p).1 := by
    simpa [p] using middleStartEnd_value_ge_four hf.1 h0 hfirst hpen hend i.castSucc
  have hqge : 4 ≤ (f q).1 := by
    simpa [q] using middleStartEnd_value_ge_four hf.1 h0 hfirst hpen hend i.succ
  change Nat.dist ((f p).1 - 4) ((f q).1 - 4) ≤ 2
  exact (dist_sub_four_sub_four hpge hqge).trans_le h

lemma dropStartEnd_starts {m : ℕ} {f : Fin (m + 6) → Fin (m + 6)}
    (hf : seqGood (m + 6) f)
    (h0 : (f (0 : Fin (m + 6))).1 = 0)
    (hfirst : (f (1 : Fin (m + 6))).1 = 2)
    (hpen : (f ⟨m + 4, by omega⟩).1 = 3)
    (hend : (f (Fin.last (m + 5))).1 = 1) :
    seqStarts (m + 2) 0 (dropStartEnd m f hf.1 h0 hfirst hpen hend) := by
  refine ⟨by omega, ?_⟩
  change (f (2 : Fin (m + 6))).1 - 4 = 0
  have hge := middleStartEnd_value_ge_four hf.1 h0 hfirst hpen hend (0 : Fin (m + 2))
  have hidx : Nat.dist ((1 : Fin (m + 6)) : ℕ) ((2 : Fin (m + 6)) : ℕ) = 1 := by
    have h1 : ((1 : Fin (m + 6)) : ℕ) = 1 :=
      fin_val_ofNat_of_lt (m + 6) 1 (by omega)
    have h2 : ((2 : Fin (m + 6)) : ℕ) = 2 :=
      fin_val_ofNat_of_lt (m + 6) 2 (by omega)
    rw [h1, h2]
    norm_num [Nat.dist]
  have hd := hf.2 (1 : Fin (m + 6)) (2 : Fin (m + 6)) hidx
  unfold Nat.dist at hd
  omega

lemma dropStartEnd_ends {m : ℕ} {f : Fin (m + 6) → Fin (m + 6)}
    (hf : seqGood (m + 6) f)
    (h0 : (f (0 : Fin (m + 6))).1 = 0)
    (hfirst : (f (1 : Fin (m + 6))).1 = 2)
    (hpen : (f ⟨m + 4, by omega⟩).1 = 3)
    (hend : (f (Fin.last (m + 5))).1 = 1) :
    (dropStartEnd m f hf.1 h0 hfirst hpen hend (Fin.last (m + 1))).1 = 1 := by
  change (f ⟨m + 3, by omega⟩).1 - 4 = 1
  have hge := middleStartEnd_value_ge_four hf.1 h0 hfirst hpen hend (Fin.last (m + 1))
  have hge' : 4 ≤ (f ⟨m + 3, by omega⟩).1 := by
    simpa using hge
  have hf2 : (f (⟨2, by omega⟩ : Fin (m + 6))).1 = 4 := by
    have hge2 := middleStartEnd_value_ge_four hf.1 h0 hfirst hpen hend (0 : Fin (m + 2))
    have hge2' : 4 ≤ (f (⟨2, by omega⟩ : Fin (m + 6))).1 := by
      simpa using hge2
    have hidx2 : Nat.dist (⟨1, by omega⟩ : Fin (m + 6)).1
        (⟨2, by omega⟩ : Fin (m + 6)).1 = 1 := by
      norm_num [Nat.dist]
    have hd2 := hf.2 (⟨1, by omega⟩ : Fin (m + 6))
      (⟨2, by omega⟩ : Fin (m + 6)) hidx2
    have hfirst' : (f (⟨1, by omega⟩ : Fin (m + 6))).1 = 2 := by
      simpa using hfirst
    unfold Nat.dist at hd2
    omega
  have hne4 : (f ⟨m + 3, by omega⟩).1 ≠ 4 := by
    exact value_ne_of_ne_index hf.1.1 (by
      intro h
      have hv := congrArg (fun z : Fin (m + 6) => z.1) h
      simp at hv) hf2
  have hidx : Nat.dist (⟨m + 3, by omega⟩ : Fin (m + 6)).1
      (⟨m + 4, by omega⟩ : Fin (m + 6)).1 = 1 := by
    dsimp
    unfold Nat.dist
    omega
  have hd := hf.2 (⟨m + 3, by omega⟩ : Fin (m + 6))
    (⟨m + 4, by omega⟩ : Fin (m + 6)) hidx
  unfold Nat.dist at hd
  have hcases : (f ⟨m + 3, by omega⟩).1 = 4 ∨
      (f ⟨m + 3, by omega⟩).1 = 5 := by
    omega
  rcases hcases with h | h
  · exact (hne4 h).elim
  · omega

lemma startZeroEndOne_eq_zig :
    ∀ m (f : Fin (m + 2) → Fin (m + 2)),
      seqGood (m + 2) f →
      (f (0 : Fin (m + 2))).1 = 0 →
      (f (Fin.last (m + 1))).1 = 1 →
      f = zig (m + 2) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
      intro f hf h0 hend
      cases m with
      | zero =>
          ext i
          fin_cases i
          · simpa [zig, zigVal] using h0
          · simpa [zig, zigVal] using hend
      | succ m =>
          cases m with
          | zero =>
              have hfirst := startEnd_first_two (m := 0) hf h0 hend
              ext i
              fin_cases i
              · simpa [zig, zigVal] using h0
              · simpa [zig, zigVal] using hfirst
              · simpa [zig, zigVal] using hend
          | succ m =>
              cases m with
              | zero =>
                  have hfirst := startEnd_first_two (m := 1) hf h0 hend
                  have hpen := startEnd_penultimate_three (m := 0) hf h0 hfirst hend
                  ext i
                  fin_cases i
                  · simpa [zig, zigVal] using h0
                  · simpa [zig, zigVal] using hfirst
                  · simpa [zig, zigVal] using hpen
                  · simpa [zig, zigVal] using hend
              | succ m =>
                  cases m with
                  | zero =>
                      have hfirst := startEnd_first_two (m := 2) hf h0 hend
                      have hpen := startEnd_penultimate_three (m := 1) hf h0 hfirst hend
                      have hmid : (f (2 : Fin 5)).1 = 4 := by
                        have hne0 : (f (2 : Fin 5)).1 ≠ 0 :=
                          value_ne_of_ne_index hf.1.1 (by
                            intro h
                            have hv := congrArg (fun z : Fin 5 => z.1) h
                            norm_num at hv) h0
                        have hne1 : (f (2 : Fin 5)).1 ≠ 1 :=
                          value_ne_of_ne_index hf.1.1 (by
                            intro h
                            have hv := congrArg (fun z : Fin 5 => z.1) h
                            norm_num at hv) hend
                        have hne2 : (f (2 : Fin 5)).1 ≠ 2 :=
                          value_ne_of_ne_index hf.1.1 (by
                            intro h
                            have hv := congrArg (fun z : Fin 5 => z.1) h
                            norm_num at hv) hfirst
                        have hne3 : (f (2 : Fin 5)).1 ≠ 3 :=
                          value_ne_of_ne_index hf.1.1 (by
                            intro h
                            have hv := congrArg (fun z : Fin 5 => z.1) h
                            norm_num at hv) hpen
                        omega
                      ext i
                      fin_cases i
                      · simpa [zig, zigVal] using h0
                      · simpa [zig, zigVal] using hfirst
                      · simpa [zig, zigVal] using hmid
                      · simpa [zig, zigVal] using hpen
                      · simpa [zig, zigVal] using hend
                  | succ k =>
                      have hfirst := startEnd_first_two (m := k + 3) hf h0 hend
                      have hpen := startEnd_penultimate_three (m := k + 2) hf h0 hfirst hend
                      let g := dropStartEnd k f hf.1 h0 hfirst hpen hend
                      have hg : seqGood (k + 2) g :=
                        dropStartEnd_seqGood hf h0 hfirst hpen hend
                      have hg0 : (g (0 : Fin (k + 2))).1 = 0 := by
                        rcases dropStartEnd_starts hf h0 hfirst hpen hend with ⟨_, hv⟩
                        simpa [g] using hv
                      have hgend : (g (Fin.last (k + 1))).1 = 1 := by
                        simpa [g] using dropStartEnd_ends hf h0 hfirst hpen hend
                      have hgzig : g = zig (k + 2) := ih k (by omega) g hg hg0 hgend
                      ext i
                      change (f i).1 = (zig (k + 6) i).1
                      by_cases hi0 : i.1 = 0
                      · have hi : i = (0 : Fin (k + 6)) := Fin.ext hi0
                        subst hi
                        rw [h0]
                        exact (zig_val_zero (k + 5)).symm
                      by_cases hi1 : i.1 = 1
                      · have hi : i = (1 : Fin (k + 6)) := by
                          apply Fin.ext
                          simpa using hi1
                        subst hi
                        rw [hfirst]
                        exact (zig_val_one_of_three_le (n := k + 6) (by omega)).symm
                      by_cases hipen : i.1 = k + 4
                      · have hi : i = (⟨k + 4, by omega⟩ : Fin (k + 6)) := Fin.ext hipen
                        rw [hi]
                        change (f (⟨k + 4, by omega⟩ : Fin (k + 6))).1 =
                          (zig (k + 6) (⟨k + 4, by omega⟩ : Fin (k + 6))).1
                        rw [hpen]
                        exact (zig_penultimate_three (k + 2)).symm
                      by_cases hilast : i.1 = k + 5
                      · have hi : i = Fin.last (k + 5) := by
                          apply Fin.ext
                          simpa using hilast
                        subst hi
                        rw [hend]
                        exact (zig_last_one (k + 4)).symm
                      have hlow : 2 ≤ i.1 := by omega
                      have hhigh : i.1 < k + 4 := by
                        have hi_lt := i.2
                        omega
                      let t : Fin (k + 2) := ⟨i.1 - 2, by omega⟩
                      have htidx : (⟨t.1 + 2, by omega⟩ : Fin (k + 6)) = i := by
                        apply Fin.ext
                        dsimp [t]
                        omega
                      have hdrop :
                          (dropStartEnd k f hf.1 h0 hfirst hpen hend t).1 =
                            (zig (k + 2) t).1 := by
                        change (g t).1 = (zig (k + 2) t).1
                        rw [hgzig]
                      have hdrop' :
                          (f (⟨t.1 + 2, by omega⟩ : Fin (k + 6))).1 - 4 =
                            (zig (k + 2) t).1 := by
                        simpa [dropStartEnd] using hdrop
                      have hge := middleStartEnd_value_ge_four hf.1 h0 hfirst hpen hend t
                      have hfval : (f i).1 = (zig (k + 2) t).1 + 4 := by
                        rw [← htidx]
                        change (f (⟨t.1 + 2, by omega⟩ : Fin (k + 6))).1 =
                          (zig (k + 2) t).1 + 4
                        omega
                      have hzigmid :
                          (zig (k + 6) i).1 = (zig (k + 2) t).1 + 4 := by
                        have hz := zig_middle_val k t
                        simpa [htidx] using hz
                      omega

lemma exceptional_start_end_one {m : ℕ} {f : Fin (m + 4) → Fin (m + 4)}
    (hf : seqGood (m + 4) f)
    (h0 : (f (0 : Fin (m + 4))).1 = 0)
    (h1 : (f (1 : Fin (m + 4))).1 = 2)
    (h2ne : (f (2 : Fin (m + 4))).1 ≠ 1) :
    (f (Fin.last (m + 3))).1 = 1 := by
  classical
  obtain ⟨p, hp⟩ := hf.1.2 (⟨1, by omega⟩ : Fin (m + 4))
  have hpval : (f p).1 = 1 := congrArg (fun z : Fin (m + 4) => z.1) hp
  have hpne0 : p.1 ≠ 0 := by
    intro hp0
    have hp_eq : p = (0 : Fin (m + 4)) := Fin.ext hp0
    have : (f p).1 = 0 := by rw [hp_eq, h0]
    omega
  have hpne1 : p.1 ≠ 1 := by
    intro hp1
    have hp_eq : p = (1 : Fin (m + 4)) := by
      apply Fin.ext
      simpa using hp1
    have : (f p).1 = 2 := by rw [hp_eq, h1]
    omega
  have hpne2 : p.1 ≠ 2 := by
    intro hp2
    have hp_eq : p = (2 : Fin (m + 4)) := by
      apply Fin.ext
      simpa [Nat.mod_eq_of_lt (show 2 < m + 4 by omega)] using hp2
    have : (f (2 : Fin (m + 4))).1 = 1 := by
      simpa [hp_eq] using hpval
    exact h2ne this
  by_contra hlast
  have hplast : p.1 ≠ m + 3 := by
    intro hp_last
    have hp_eq : p = Fin.last (m + 3) := Fin.ext hp_last
    have : (f (Fin.last (m + 3))).1 = 1 := by
      rw [← hp_eq]
      exact hpval
    exact hlast this
  have hpgt : 2 < p.1 := by omega
  have hplt : p.1 < m + 3 := by
    have hp_le := p.2
    omega
  let l : Fin (m + 4) := ⟨p.1 - 1, by omega⟩
  let r : Fin (m + 4) := ⟨p.1 + 1, by omega⟩
  have hidxl : Nat.dist l.1 p.1 = 1 := by
    dsimp [l]
    unfold Nat.dist
    omega
  have hidxr : Nat.dist r.1 p.1 = 1 := by
    dsimp [r]
    unfold Nat.dist
    omega
  have hdl := hf.2 l p hidxl
  have hdr := hf.2 r p hidxr
  have hlne0 : (f l).1 ≠ 0 := by
    exact value_ne_of_ne_index hf.1.1 (by
      intro h
      have hv := congrArg (fun z : Fin (m + 4) => z.1) h
      dsimp [l] at hv
      omega) h0
  have hrne0 : (f r).1 ≠ 0 := by
    exact value_ne_of_ne_index hf.1.1 (by
      intro h
      have hv := congrArg (fun z : Fin (m + 4) => z.1) h
      dsimp [r] at hv
      omega) h0
  have hlne1 : (f l).1 ≠ 1 := by
    exact value_ne_of_ne_index hf.1.1 (by
      intro h
      have hv := congrArg (fun z : Fin (m + 4) => z.1) h
      dsimp [l] at hv
      exact hpgt.ne' (by omega)) hpval
  have hrne1 : (f r).1 ≠ 1 := by
    exact value_ne_of_ne_index hf.1.1 (by
      intro h
      have hv := congrArg (fun z : Fin (m + 4) => z.1) h
      dsimp [r] at hv
      omega) hpval
  have hlne2 : (f l).1 ≠ 2 := by
    exact value_ne_of_ne_index hf.1.1 (by
      intro h
      have hv := congrArg (fun z : Fin (m + 4) => z.1) h
      have h1v : ((1 : Fin (m + 4)) : ℕ) = 1 :=
        fin_val_ofNat_of_lt (m + 4) 1 (by omega)
      have hmod : 1 % (m + 4) = 1 := Nat.mod_eq_of_lt (by omega)
      dsimp [l] at hv
      rw [hmod] at hv
      omega) h1
  have hrne2 : (f r).1 ≠ 2 := by
    exact value_ne_of_ne_index hf.1.1 (by
      intro h
      have hv := congrArg (fun z : Fin (m + 4) => z.1) h
      have h1v : ((1 : Fin (m + 4)) : ℕ) = 1 :=
        fin_val_ofNat_of_lt (m + 4) 1 (by omega)
      have hmod : 1 % (m + 4) = 1 := Nat.mod_eq_of_lt (by omega)
      dsimp [r] at hv
      rw [hmod] at hv
      omega) h1
  have hl3 : (f l).1 = 3 := by
    unfold Nat.dist at hdl
    have hcases : (f l).1 = 0 ∨ (f l).1 = 1 ∨ (f l).1 = 2 ∨ (f l).1 = 3 := by
      omega
    rcases hcases with h | h | h | h
    · exact (hlne0 h).elim
    · exact (hlne1 h).elim
    · exact (hlne2 h).elim
    · exact h
  have hr3 : (f r).1 = 3 := by
    unfold Nat.dist at hdr
    have hcases : (f r).1 = 0 ∨ (f r).1 = 1 ∨ (f r).1 = 2 ∨ (f r).1 = 3 := by
      omega
    rcases hcases with h | h | h | h
    · exact (hrne0 h).elim
    · exact (hrne1 h).elim
    · exact (hrne2 h).elim
    · exact h
  have hlr : l = r := hf.1.1 (Fin.ext (by rw [hl3, hr3]))
  have hv := congrArg (fun z : Fin (m + 4) => z.1) hlr
  dsimp [l, r] at hv
  omega

lemma exceptional_start_eq_zig {m : ℕ} {x : SeqStartZero (m + 4)}
    (h1 : (x.1 (1 : Fin (m + 4))).1 = 2)
    (h2ne : (x.1 (2 : Fin (m + 4))).1 ≠ 1) :
    x.1 = zig (m + 4) := by
  have hf : seqGood (m + 4) x.1 := x.2.1
  have h0 : (x.1 (0 : Fin (m + 4))).1 = 0 := by
    rcases x.2.2 with ⟨_, hv⟩
    simpa using hv
  have hend := exceptional_start_end_one hf h0 h1 h2ne
  simpa [Nat.add_assoc] using startZeroEndOne_eq_zig (m + 2) x.1 hf h0 hend

abbrev SeqStartZeroExceptional (m : ℕ) : Type :=
  {x : SeqStartZero (m + 4) //
    (x.1 (1 : Fin (m + 4))).1 = 2 ∧ (x.1 (2 : Fin (m + 4))).1 ≠ 1}

lemma seqStartZeroExceptional_card (m : ℕ) :
    Nat.card (SeqStartZeroExceptional m) = 1 := by
  classical
  let z : SeqStartZeroExceptional m :=
    ⟨⟨zig (m + 4), zig_seqGood (m + 4), by
        refine ⟨by omega, ?_⟩
        simp [zig, zigVal]⟩,
      by
        constructor
        · simpa using zig_val_one_of_three_le (n := m + 4) (by omega)
        · have h := zig_val_two_ne_one_of_four_le (n := m + 4) (by omega)
          rw [show (⟨2, by omega⟩ : Fin (m + 4)) = 2 from
            Fin.ext (fin_val_ofNat_of_lt (m + 4) 2 (by omega)).symm] at h
          simpa using h⟩
  let e : SeqStartZeroExceptional m ≃ ULift.{1, 0} Unit :=
    { toFun := fun _ => ⟨()⟩
      invFun := fun _ => z
      left_inv := by
        intro y
        apply Subtype.ext
        apply Subtype.ext
        exact (exceptional_start_eq_zig y.2.1 y.2.2).symm
      right_inv := by
        intro u
        cases u with
        | up u =>
            cases u
            rfl }
  simpa using Nat.card_congr e

def consZero (m : ℕ) (f : Fin m → Fin m) : Fin (m + 1) → Fin (m + 1) :=
  Fin.cons 0 (fun i : Fin m => (f i).succ)

def raiseThree (m : ℕ) (i : Fin m) : Fin (m + 3) :=
  ⟨i.1 + 3, by
    have hi := i.2
    omega⟩

def consZeroTwoOne (m : ℕ) (f : Fin m → Fin m) : Fin (m + 3) → Fin (m + 3) :=
  Fin.cons 0 (Fin.cons 2 (Fin.cons 1 (fun i : Fin m => raiseThree m (f i))))

lemma consZeroTwoOne_bijective {m : ℕ} {f : Fin m → Fin m} (hf : Bijective f) :
    Bijective (consZeroTwoOne m f) := by
  classical
  have hraise : Injective (fun i : Fin m => raiseThree m (f i)) := by
    intro i j hij
    apply hf.1
    ext
    have hv := congrArg (fun z : Fin (m + 3) => z.1) hij
    simp [raiseThree] at hv
    omega
  have hnot1 : (1 : Fin (m + 3)) ∉ Set.range (fun i : Fin m => raiseThree m (f i)) := by
    rintro ⟨i, hi⟩
    have hv := congrArg (fun z : Fin (m + 3) => z.1) hi
    simp [raiseThree] at hv
  have htail1 : Injective (Fin.cons (1 : Fin (m + 3))
      (fun i : Fin m => raiseThree m (f i))) :=
    Fin.cons_injective_of_injective hnot1 hraise
  have hnot2 : (2 : Fin (m + 3)) ∉ Set.range
      (Fin.cons (1 : Fin (m + 3)) (fun i : Fin m => raiseThree m (f i))) := by
    rintro ⟨i, hi⟩
    cases i using Fin.cases
    · have hv := congrArg (fun z : Fin (m + 3) => z.1) hi
      have h1 : ((1 : Fin (m + 3)) : ℕ) = 1 := by
        show 1 % (m + 3) = 1
        rw [Nat.mod_eq_of_lt]
        omega
      have h2 : 2 % (m + 3) = 2 := by
        rw [Nat.mod_eq_of_lt]
        omega
      rw [Fin.cons_zero] at hv
      norm_num at hv
      rw [h2] at hv
      omega
    · rename_i i
      have hv := congrArg (fun z : Fin (m + 3) => z.1) hi
      have h2 : 2 % (m + 3) = 2 := by
        rw [Nat.mod_eq_of_lt]
        omega
      simp [raiseThree] at hv
      rw [h2] at hv
      omega
  have htail2 : Injective (Fin.cons (2 : Fin (m + 3))
      (Fin.cons (1 : Fin (m + 3)) (fun i : Fin m => raiseThree m (f i)))) :=
    Fin.cons_injective_of_injective hnot2 htail1
  have hnot0 : (0 : Fin (m + 3)) ∉ Set.range
      (Fin.cons (2 : Fin (m + 3))
        (Fin.cons (1 : Fin (m + 3)) (fun i : Fin m => raiseThree m (f i)))) := by
    rintro ⟨i, hi⟩
    cases i using Fin.cases
    · have hv := congrArg (fun z : Fin (m + 3) => z.1) hi
      have h2 : 2 % (m + 3) = 2 := by
        rw [Nat.mod_eq_of_lt]
        omega
      rw [Fin.cons_zero] at hv
      norm_num at hv
      rw [h2] at hv
      omega
    · rename_i i
      cases i using Fin.cases
      · have hv := congrArg (fun z : Fin (m + 3) => z.1) hi
        simp at hv
      · rename_i i
        have hv := congrArg (fun z : Fin (m + 3) => z.1) hi
        simp [raiseThree] at hv
  exact (Fin.cons_injective_of_injective hnot0 htail2).bijective_of_finite

lemma consZero_bijective {m : ℕ} {f : Fin m → Fin m} (hf : Bijective f) :
    Bijective (consZero m f) := by
  classical
  refine (Fin.cons_injective_of_injective ?_ ((Fin.succ_injective _).comp hf.1)).bijective_of_finite
  rintro ⟨i, hi⟩
  exact Fin.succ_ne_zero (f i) hi

lemma consZero_seqGood {m : ℕ} {f : Fin m → Fin m}
    (hf : seqGood m f) (h0 : seqStarts m 0 f) :
    seqGood (m + 1) (consZero m f) := by
  classical
  rw [seqGood_succ_iff_seqAdjGoodSucc]
  refine ⟨consZero_bijective hf.1, ?_⟩
  intro i
  cases m with
  | zero =>
      exact i.elim0
  | succ m =>
      cases i using Fin.cases
      · rcases h0 with ⟨hpos, hval⟩
        have hval' : (f (0 : Fin (m + 1))).1 = 0 := by
          simpa using hval
        simp [consZero, hval', Nat.dist]
      · rename_i i
        have hfadj := (seqGood_succ_iff_seqAdjGoodSucc m f).mp hf
        have h := hfadj.2 i
        simpa [consZero, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
          (Nat.dist_add_add_right (f i.castSucc).1 1 (f i.succ).1).trans_le h

lemma consZeroTwoOne_seqGood {m : ℕ} {f : Fin m → Fin m}
    (hf : seqGood m f) (h0 : seqStarts m 0 f) :
    seqGood (m + 3) (consZeroTwoOne m f) := by
  classical
  cases m with
  | zero =>
      rcases h0 with ⟨hpos, _⟩
      omega
  | succ m =>
      rw [seqGood_succ_iff_seqAdjGoodSucc]
      refine ⟨consZeroTwoOne_bijective hf.1, ?_⟩
      intro i
      cases i using Fin.cases
      · simp [consZeroTwoOne, Nat.dist]
        repeat rw [Nat.mod_eq_of_lt] <;> omega
      · rename_i i
        cases i using Fin.cases
        · change Nat.dist ((2 : Fin (m + 4)) : ℕ) ((1 : Fin (m + 4)) : ℕ) ≤ 2
          simp [Nat.dist]
          repeat rw [Nat.mod_eq_of_lt] <;> omega
        · rename_i i
          cases i using Fin.cases
          · rcases h0 with ⟨hpos, hval⟩
            have hf0 : (f (0 : Fin (m + 1))).1 = 0 := by
              simpa using hval
            change Nat.dist ((1 : Fin (m + 4)) : ℕ)
              ((raiseThree (m + 1) (f (0 : Fin (m + 1)))).1) ≤ 2
            simp [raiseThree, hf0, Nat.dist]
          · rename_i i
            have hfadj := (seqGood_succ_iff_seqAdjGoodSucc m f).mp hf
            have h := hfadj.2 i
            simpa [consZeroTwoOne, raiseThree, Nat.add_comm, Nat.add_left_comm,
              Nat.add_assoc] using
              (Nat.dist_add_add_right (f i.castSucc).1 3 (f i.succ).1).trans_le h

noncomputable def dropInitialZero (m : ℕ) (f : Fin (m + 1) → Fin (m + 1))
    (hf : Bijective f) (h0 : f 0 = 0) : Fin m → Fin m :=
  fun i => (f i.succ).pred (by
    intro hi
    have hsame : f i.succ = f 0 := by
      rw [h0]
      exact hi
    exact Fin.succ_ne_zero i (hf.1 hsame))

lemma dropInitialZero_bijective {m : ℕ} {f : Fin (m + 1) → Fin (m + 1)}
    (hf : Bijective f) (h0 : f 0 = 0) :
    Bijective (dropInitialZero m f hf h0) := by
  classical
  refine (show Injective (dropInitialZero m f hf h0) from ?_).bijective_of_finite
  intro i j hij
  have hs : f i.succ = f j.succ := by
    apply Fin.succ_injective
    simpa [dropInitialZero] using congrArg Fin.succ hij
  exact Fin.succ_injective _ (hf.1 hs)

lemma dropInitialZero_seqGood {m : ℕ} {f : Fin (m + 1) → Fin (m + 1)}
    (hf : seqGood (m + 1) f) (h0 : f 0 = 0) :
    seqGood m (dropInitialZero m f hf.1 h0) := by
  classical
  cases m with
  | zero =>
      exact ⟨dropInitialZero_bijective hf.1 h0, by intro i; exact i.elim0⟩
  | succ m =>
      rw [seqGood_succ_iff_seqAdjGoodSucc]
      refine ⟨dropInitialZero_bijective hf.1 h0, ?_⟩
      intro i
      have hfadj := (seqGood_succ_iff_seqAdjGoodSucc (m + 1) f).mp hf
      have h := hfadj.2 i.succ
      have hidx : i.castSucc.succ = i.succ.castSucc := by
        ext
        rfl
      have hpos₁ : 1 ≤ (f i.castSucc.succ).1 := by
        have hne : f i.castSucc.succ ≠ 0 := by
          intro hz
          have hsame : f i.castSucc.succ = f 0 := by
            rw [h0]
            exact hz
          exact Fin.succ_ne_zero i.castSucc (hf.1.1 hsame)
        exact Nat.pos_iff_ne_zero.2 (by
          intro hz
          exact hne (Fin.ext hz))
      have hpos₂ : 1 ≤ (f i.succ.succ).1 := by
        have hne : f i.succ.succ ≠ 0 := by
          intro hz
          have hsame : f i.succ.succ = f 0 := by
            rw [h0]
            exact hz
          exact Fin.succ_ne_zero i.succ (hf.1.1 hsame)
        exact Nat.pos_iff_ne_zero.2 (by
          intro hz
          exact hne (Fin.ext hz))
      change Nat.dist ((f i.castSucc.succ).1 - 1) ((f i.succ.succ).1 - 1) ≤ 2
      have h' : Nat.dist (f i.castSucc.succ).1 (f i.succ.succ).1 ≤ 2 := by
        rw [hidx]
        exact h
      exact (dist_sub_one_sub_one hpos₁ hpos₂).trans_le h'

lemma prefix021_value_ge_three {m : ℕ} {f : Fin (m + 3) → Fin (m + 3)}
    (hf : Bijective f) (h0 : f 0 = 0)
    (h1 : (f (1 : Fin (m + 3))).1 = 2)
    (h2 : (f (2 : Fin (m + 3))).1 = 1) (i : Fin m) :
    3 ≤ (f i.succ.succ.succ).1 := by
  let p : Fin (m + 3) := i.succ.succ.succ
  have hpval : p.1 = i.1 + 3 := rfl
  have hne0 : (f p).1 ≠ 0 := by
    intro hv
    have hsame : f p = f (0 : Fin (m + 3)) := by
      rw [h0]
      exact Fin.ext hv
    have hp : p = (0 : Fin (m + 3)) := hf.1 hsame
    have hpne : p ≠ (0 : Fin (m + 3)) := by
      dsimp [p]
      exact Fin.succ_ne_zero _
    exact hpne hp
  have hne1 : (f p).1 ≠ 1 := by
    intro hv
    have hsame : f p = f (2 : Fin (m + 3)) := by
      ext
      rw [hv, h2]
    have hp : p = (2 : Fin (m + 3)) := hf.1 hsame
    have hpv := congrArg (fun z : Fin (m + 3) => z.1) hp
    have h2val : 2 % (m + 3) = 2 := by
      rw [Nat.mod_eq_of_lt]
      omega
    dsimp [p] at hpv
    rw [h2val] at hpv
    omega
  have hne2 : (f p).1 ≠ 2 := by
    intro hv
    have hsame : f p = f (1 : Fin (m + 3)) := by
      ext
      rw [hv, h1]
    have hp : p = (1 : Fin (m + 3)) := hf.1 hsame
    have hpv := congrArg (fun z : Fin (m + 3) => z.1) hp
    have h1val : 1 % (m + 3) = 1 := by
      rw [Nat.mod_eq_of_lt]
      omega
    dsimp [p] at hpv
    rw [h1val] at hpv
    omega
  change 3 ≤ (f p).1
  omega

noncomputable def dropInitialZeroTwoOne (m : ℕ) (f : Fin (m + 3) → Fin (m + 3))
    (hf : Bijective f) (h0 : f 0 = 0)
    (h1 : (f (1 : Fin (m + 3))).1 = 2)
    (h2 : (f (2 : Fin (m + 3))).1 = 1) : Fin m → Fin m :=
  fun i => ⟨(f i.succ.succ.succ).1 - 3, by
    have hge := prefix021_value_ge_three hf h0 h1 h2 i
    have hlt := (f i.succ.succ.succ).2
    omega⟩

lemma dropInitialZeroTwoOne_bijective {m : ℕ} {f : Fin (m + 3) → Fin (m + 3)}
    (hf : Bijective f) (h0 : f 0 = 0)
    (h1 : (f (1 : Fin (m + 3))).1 = 2)
    (h2 : (f (2 : Fin (m + 3))).1 = 1) :
    Bijective (dropInitialZeroTwoOne m f hf h0 h1 h2) := by
  classical
  refine (show Injective (dropInitialZeroTwoOne m f hf h0 h1 h2) from ?_).bijective_of_finite
  intro i j hij
  have hgei := prefix021_value_ge_three hf h0 h1 h2 i
  have hgej := prefix021_value_ge_three hf h0 h1 h2 j
  have hvsub := congrArg (fun z : Fin m => z.1) hij
  simp [dropInitialZeroTwoOne] at hvsub
  have hv : (f i.succ.succ.succ).1 = (f j.succ.succ.succ).1 := by
    omega
  have hpos : i.succ.succ.succ = j.succ.succ.succ := hf.1 (Fin.ext hv)
  exact Fin.succ_injective _ (Fin.succ_injective _ (Fin.succ_injective _ hpos))

lemma prefix021_next_three {m : ℕ} {f : Fin (m + 4) → Fin (m + 4)}
    (hf : seqGood (m + 4) f) (h0 : f 0 = 0)
    (h1 : (f (1 : Fin (m + 4))).1 = 2)
    (h2 : (f (2 : Fin (m + 4))).1 = 1) :
    (f (3 : Fin (m + 4))).1 = 3 := by
  have h2v : ((2 : Fin (m + 4)) : ℕ) = 2 :=
    fin_val_ofNat_of_lt (m + 4) 2 (by omega)
  have h3v : ((3 : Fin (m + 4)) : ℕ) = 3 :=
    fin_val_ofNat_of_lt (m + 4) 3 (by omega)
  have hidx : Nat.dist ((2 : Fin (m + 4)) : ℕ) ((3 : Fin (m + 4)) : ℕ) = 1 := by
    rw [h2v, h3v]
    norm_num [Nat.dist]
  have hdist := hf.2 (2 : Fin (m + 4)) (3 : Fin (m + 4)) hidx
  have hge : 3 ≤ (f (3 : Fin (m + 4))).1 := by
    have h3 := prefix021_value_ge_three hf.1 h0 h1 h2 (0 : Fin (m + 1))
    have he : ((0 : Fin (m + 1)).succ.succ.succ : Fin (m + 4)) = 3 := Fin.ext (by rw [h3v]; simp)
    rw [he] at h3
    exact h3
  unfold Nat.dist at hdist
  omega

lemma dropInitialZeroTwoOne_seqGood {m : ℕ} {f : Fin (m + 3) → Fin (m + 3)}
    (hf : seqGood (m + 3) f) (h0 : f 0 = 0)
    (h1 : (f (1 : Fin (m + 3))).1 = 2)
    (h2 : (f (2 : Fin (m + 3))).1 = 1) :
    seqGood m (dropInitialZeroTwoOne m f hf.1 h0 h1 h2) := by
  classical
  cases m with
  | zero =>
      exact ⟨dropInitialZeroTwoOne_bijective hf.1 h0 h1 h2, by intro i; exact i.elim0⟩
  | succ m =>
      rw [seqGood_succ_iff_seqAdjGoodSucc]
      refine ⟨dropInitialZeroTwoOne_bijective hf.1 h0 h1 h2, ?_⟩
      intro i
      let p : Fin (m + 4) := i.castSucc.succ.succ.succ
      let q : Fin (m + 4) := i.succ.succ.succ.succ
      have hidx : Nat.dist p.1 q.1 = 1 := by
        dsimp [p, q]
        unfold Nat.dist
        omega
      have h := hf.2 p q hidx
      have hpge : 3 ≤ (f p).1 := by
        simpa [p] using
          (prefix021_value_ge_three hf.1 h0 h1 h2 i.castSucc)
      have hqge : 3 ≤ (f q).1 := by
        simpa [q] using
          (prefix021_value_ge_three hf.1 h0 h1 h2 i.succ)
      change Nat.dist ((f p).1 - 3) ((f q).1 - 3) ≤ 2
      exact (dist_sub_three_sub_three hpge hqge).trans_le h

noncomputable def startZeroOneEquiv (m : ℕ) :
    {x : SeqStartZero (m + 2) // (x.1 (1 : Fin (m + 2))).1 = 1} ≃
      SeqStartZero (m + 1) where
  toFun x := by
    classical
    let f := x.1.1
    have hf : seqGood (m + 2) f := x.1.2.1
    have hstart : seqStarts (m + 2) 0 f := x.1.2.2
    have h0 : f 0 = 0 := by
      rcases hstart with ⟨hpos, hval⟩
      ext
      simpa using hval
    refine ⟨dropInitialZero (m + 1) f hf.1 h0, ?_, ?_⟩
    · exact dropInitialZero_seqGood hf h0
    · refine ⟨Nat.succ_pos m, ?_⟩
      change (f ((0 : Fin (m + 1)).succ)).1 - 1 = 0
      have h1 : (f ((0 : Fin (m + 1)).succ)).1 = 1 := by
        simpa using x.2
      omega
  invFun y := by
    classical
    refine ⟨⟨consZero (m + 1) y.1, ?_, ?_⟩, ?_⟩
    · exact consZero_seqGood y.2.1 y.2.2
    · refine ⟨Nat.succ_pos (m + 1), ?_⟩
      simp [consZero]
    · rcases y.2.2 with ⟨hpos, hval⟩
      have hy0 : (y.1 (0 : Fin (m + 1))).1 = 0 := by
        simpa using hval
      simp [consZero, hy0]
  left_inv x := by
    classical
    ext i
    let f := x.1.1
    have hf : seqGood (m + 2) f := x.1.2.1
    have hstart : seqStarts (m + 2) 0 f := x.1.2.2
    have h0 : f 0 = 0 := by
      rcases hstart with ⟨hpos, hval⟩
      ext
      simpa using hval
    dsimp
    cases i using Fin.cases
    · change (0 : ℕ) = (f 0).1
      rw [h0]
      rfl
    · rename_i i
      have hne : f i.succ ≠ 0 := by
        intro hz
        have hsame : f i.succ = f 0 := by
          rw [h0]
          exact hz
        exact Fin.succ_ne_zero i (hf.1.1 hsame)
      change (((f i.succ).pred hne).succ : Fin (m + 2)).1 = (f i.succ).1
      exact congrArg (fun z : Fin (m + 2) => z.1) (Fin.succ_pred _ hne)
  right_inv y := by
    classical
    ext i
    cases i using Fin.cases <;> simp [dropInitialZero, consZero]

noncomputable def startZeroTwoOneEquiv (m : ℕ) :
    {x : SeqStartZero (m + 4) //
      (x.1 (1 : Fin (m + 4))).1 = 2 ∧ (x.1 (2 : Fin (m + 4))).1 = 1} ≃
      SeqStartZero (m + 1) where
  toFun x := by
    classical
    let f := x.1.1
    have hf : seqGood (m + 4) f := x.1.2.1
    have hstart : seqStarts (m + 4) 0 f := x.1.2.2
    have h0 : f 0 = 0 := by
      rcases hstart with ⟨hpos, hval⟩
      ext
      simpa using hval
    have h1 : (f (1 : Fin (m + 4))).1 = 2 := x.2.1
    have h2 : (f (2 : Fin (m + 4))).1 = 1 := x.2.2
    refine ⟨dropInitialZeroTwoOne (m + 1) f hf.1 h0 h1 h2, ?_, ?_⟩
    · exact dropInitialZeroTwoOne_seqGood hf h0 h1 h2
    · refine ⟨Nat.succ_pos m, ?_⟩
      change (f (3 : Fin (m + 4))).1 - 3 = 0
      have h3 := prefix021_next_three hf h0 h1 h2
      omega
  invFun y := by
    classical
    refine ⟨⟨consZeroTwoOne (m + 1) y.1, ?_, ?_⟩, ?_⟩
    · exact consZeroTwoOne_seqGood y.2.1 y.2.2
    · refine ⟨Nat.succ_pos (m + 3), ?_⟩
      simp [consZeroTwoOne]
    · constructor
      · change ((2 : Fin (m + 4)) : ℕ) = 2
        exact fin_val_ofNat_of_lt (m + 4) 2 (by omega)
      · change ((1 : Fin (m + 4)) : ℕ) = 1
        exact fin_val_ofNat_of_lt (m + 4) 1 (by omega)
  left_inv x := by
    classical
    ext i
    let f := x.1.1
    have hf : seqGood (m + 4) f := x.1.2.1
    have hstart : seqStarts (m + 4) 0 f := x.1.2.2
    have h0 : f 0 = 0 := by
      rcases hstart with ⟨hpos, hval⟩
      ext
      simpa using hval
    have h1 : (f (1 : Fin (m + 4))).1 = 2 := x.2.1
    have h2 : (f (2 : Fin (m + 4))).1 = 1 := x.2.2
    dsimp
    cases i using Fin.cases
    · change ((0 : Fin (m + 4)) : ℕ) = (f 0).1
      rw [h0]
    · rename_i i
      cases i using Fin.cases
      · change ((2 : Fin (m + 4)) : ℕ) = (f (1 : Fin (m + 4))).1
        rw [h1]
        exact fin_val_ofNat_of_lt (m + 4) 2 (by omega)
      · rename_i i
        cases i using Fin.cases
        · change ((1 : Fin (m + 4)) : ℕ) = (f (2 : Fin (m + 4))).1
          rw [h2]
          exact fin_val_ofNat_of_lt (m + 4) 1 (by omega)
        · rename_i i
          have hge := prefix021_value_ge_three hf.1 h0 h1 h2 i
          change
            (raiseThree (m + 1)
              (dropInitialZeroTwoOne (m + 1) f hf.1 h0 h1 h2 i)).1 =
                (f i.succ.succ.succ).1
          simp [dropInitialZeroTwoOne, raiseThree]
          omega
  right_inv y := by
    classical
    ext i
    simp [dropInitialZeroTwoOne, consZeroTwoOne, raiseThree]

lemma seqStartZero_next_one_or_two_three (x : SeqStartZero 3) :
    (x.1 (1 : Fin 3)).1 = 1 ∨ (x.1 (1 : Fin 3)).1 = 2 := by
  have hf : seqGood 3 x.1 := x.2.1
  have h0 : (x.1 (0 : Fin 3)).1 = 0 := by
    rcases x.2.2 with ⟨_, hv⟩
    simpa using hv
  have hidx : Nat.dist ((0 : Fin 3) : ℕ) ((1 : Fin 3) : ℕ) = 1 := by
    norm_num [Nat.dist]
  have hd := hf.2 (0 : Fin 3) (1 : Fin 3) hidx
  have hne0 : (x.1 (1 : Fin 3)).1 ≠ 0 := by
    exact value_ne_of_ne_index hf.1.1 (by
      intro h
      have hv := congrArg (fun z : Fin 3 => z.1) h
      norm_num at hv) h0
  unfold Nat.dist at hd
  omega

lemma seqStartZero_next_one_or_two_four {m : ℕ} (x : SeqStartZero (m + 4)) :
    (x.1 (1 : Fin (m + 4))).1 = 1 ∨
      (x.1 (1 : Fin (m + 4))).1 = 2 := by
  have hf : seqGood (m + 4) x.1 := x.2.1
  have h0 : (x.1 (0 : Fin (m + 4))).1 = 0 := by
    rcases x.2.2 with ⟨_, hv⟩
    simpa using hv
  have hidx : Nat.dist ((0 : Fin (m + 4)) : ℕ) ((1 : Fin (m + 4)) : ℕ) = 1 := by
    norm_num [Nat.dist]
  have hd := hf.2 (0 : Fin (m + 4)) (1 : Fin (m + 4)) hidx
  have hne0 : (x.1 (1 : Fin (m + 4))).1 ≠ 0 := by
    exact value_ne_of_ne_index hf.1.1 (by
      intro h
      have hv := congrArg (fun z : Fin (m + 4) => z.1) h
      simp at hv) h0
  unfold Nat.dist at hd
  omega

noncomputable def seqStartZeroThreeSplitEquiv :
    SeqStartZero 3 ≃
      ({x : SeqStartZero 3 // (x.1 (1 : Fin 3)).1 = 1} ⊕
        {x : SeqStartZero 3 // (x.1 (1 : Fin 3)).1 = 2}) where
  toFun x := by
    classical
    by_cases h1 : (x.1 (1 : Fin 3)).1 = 1
    · exact Sum.inl ⟨x, h1⟩
    · have h2 : (x.1 (1 : Fin 3)).1 = 2 := by
        rcases seqStartZero_next_one_or_two_three x with h | h
        · exact (h1 h).elim
        · exact h
      exact Sum.inr ⟨x, h2⟩
  invFun y := by
    exact match y with
      | Sum.inl x => x.1
      | Sum.inr x => x.1
  left_inv x := by
    classical
    dsimp
    by_cases h1 : (x.1 (1 : Fin 3)).1 = 1 <;> simp [h1]
  right_inv y := by
    classical
    cases y with
    | inl y =>
        dsimp
        simp [y.2]
    | inr y =>
        dsimp
        simp [y.2]

noncomputable def seqStartZeroSplitEquiv (m : ℕ) :
    SeqStartZero (m + 4) ≃
      ({x : SeqStartZero (m + 4) // (x.1 (1 : Fin (m + 4))).1 = 1} ⊕
        ({x : SeqStartZero (m + 4) //
          (x.1 (1 : Fin (m + 4))).1 = 2 ∧
            (x.1 (2 : Fin (m + 4))).1 = 1} ⊕
          SeqStartZeroExceptional m)) where
  toFun x := by
    classical
    by_cases h1 : (x.1 (1 : Fin (m + 4))).1 = 1
    · exact Sum.inl ⟨x, h1⟩
    · have h2 : (x.1 (1 : Fin (m + 4))).1 = 2 := by
        rcases seqStartZero_next_one_or_two_four x with h | h
        · exact (h1 h).elim
        · exact h
      by_cases h21 : (x.1 (2 : Fin (m + 4))).1 = 1
      · exact Sum.inr (Sum.inl ⟨x, h2, h21⟩)
      · exact Sum.inr (Sum.inr ⟨x, h2, h21⟩)
  invFun y := by
    exact match y with
      | Sum.inl x => x.1
      | Sum.inr (Sum.inl x) => x.1
      | Sum.inr (Sum.inr x) => x.1
  left_inv x := by
    classical
    dsimp
    by_cases h1 : (x.1 (1 : Fin (m + 4))).1 = 1
    · simp [h1]
    · by_cases h21 : (x.1 (2 : Fin (m + 4))).1 = 1 <;> simp [h1, h21]
  right_inv y := by
    classical
    cases y with
    | inl y =>
        dsimp
        simp [y.2]
    | inr yz =>
        cases yz with
        | inl y =>
            dsimp
            have hnot1 : ¬(y.1.1 (1 : Fin (m + 4))).1 = 1 := by omega
            simp [hnot1, y.2.1, y.2.2]
        | inr y =>
            dsimp
            have hnot1 : ¬(y.1.1 (1 : Fin (m + 4))).1 = 1 := by omega
            simp [hnot1, y.2.1, y.2.2]

lemma seqStartCount_zero : seqStartCount 0 0 = 0 := by
  classical
  rw [seqStartCount]
  haveI : IsEmpty {f : Fin 0 → Fin 0 // seqGood 0 f ∧ seqStarts 0 0 f} := by
    refine ⟨?_⟩
    intro f
    rcases f.2.2 with ⟨h, _⟩
    omega
  simp

lemma seqStartZero_card_zero : Nat.card (SeqStartZero 0) = 0 := by
  classical
  rw [Nat.card_eq_zero]
  left
  refine ⟨?_⟩
  intro x
  rcases x.2.2 with ⟨h, _⟩
  omega

lemma seqStartZero_card_one : Nat.card (SeqStartZero 1) = 1 := by
  classical
  let z : SeqStartZero 1 := ⟨zig 1, zig_seqGood 1, zig_start_zero 0⟩
  refine Nat.card_eq_one_iff_exists.2 ⟨z, ?_⟩
  intro y
  apply Subtype.ext
  ext i
  fin_cases i
  rcases y.2.2 with ⟨_, h0⟩
  simpa [z, zig, zigVal] using h0

lemma seqStartZero_card_two : Nat.card (SeqStartZero 2) = 1 := by
  classical
  let z : SeqStartZero 2 := ⟨zig 2, zig_seqGood 2, zig_start_zero 1⟩
  refine Nat.card_eq_one_iff_exists.2 ⟨z, ?_⟩
  intro y
  apply Subtype.ext
  ext i
  have hf : seqGood 2 y.1 := y.2.1
  have h0 : (y.1 (0 : Fin 2)).1 = 0 := by
    rcases y.2.2 with ⟨_, hv⟩
    simpa using hv
  fin_cases i
  · simpa [z, zig, zigVal] using h0
  · have hne0 : (y.1 (1 : Fin 2)).1 ≠ 0 := by
      exact value_ne_of_ne_index hf.1.1 (by
        intro h
        have hv := congrArg (fun z : Fin 2 => z.1) h
        norm_num at hv) h0
    have hlt := (y.1 (1 : Fin 2)).2
    have h1 : (y.1 (1 : Fin 2)).1 = 1 := by omega
    simpa [z, zig, zigVal] using h1

lemma seqStartZero_three_two_card :
    Nat.card {x : SeqStartZero 3 // (x.1 (1 : Fin 3)).1 = 2} = 1 := by
  classical
  let z : {x : SeqStartZero 3 // (x.1 (1 : Fin 3)).1 = 2} :=
    ⟨⟨zig 3, zig_seqGood 3, zig_start_zero 2⟩,
      by simpa using zig_val_one_of_three_le (n := 3) (by omega)⟩
  refine Nat.card_eq_one_iff_exists.2 ⟨z, ?_⟩
  intro y
  apply Subtype.ext
  apply Subtype.ext
  have hf : seqGood 3 y.1.1 := y.1.2.1
  have h0 : (y.1.1 (0 : Fin 3)).1 = 0 := by
    rcases y.1.2.2 with ⟨_, hv⟩
    simpa using hv
  have hend : (y.1.1 (Fin.last 2)).1 = 1 := by
    have hne0 : (y.1.1 (Fin.last 2)).1 ≠ 0 := by
      exact value_ne_of_ne_index hf.1.1 (by
        intro h
        have hv := congrArg (fun z : Fin 3 => z.1) h
        norm_num at hv) h0
    have hne2 : (y.1.1 (Fin.last 2)).1 ≠ 2 := by
      exact value_ne_of_ne_index hf.1.1 (by
        intro h
        have hv := congrArg (fun z : Fin 3 => z.1) h
        norm_num at hv) y.2
    have hlt := (y.1.1 (Fin.last 2)).2
    omega
  exact startZeroEndOne_eq_zig 1 y.1.1 hf h0 hend

lemma seqStartZero_card_three : Nat.card (SeqStartZero 3) = 2 := by
  classical
  have hsplit := Nat.card_congr seqStartZeroThreeSplitEquiv
  have hleft :
      Nat.card {x : SeqStartZero 3 // (x.1 (1 : Fin 3)).1 = 1} = 1 := by
    calc
      Nat.card {x : SeqStartZero 3 // (x.1 (1 : Fin 3)).1 = 1}
          = Nat.card (SeqStartZero 2) := Nat.card_congr (startZeroOneEquiv 1)
      _ = 1 := seqStartZero_card_two
  rw [Nat.card_sum, hleft, seqStartZero_three_two_card] at hsplit
  omega

lemma seqStartZero_card_recurrence (m : ℕ) :
    Nat.card (SeqStartZero (m + 4)) =
      Nat.card (SeqStartZero (m + 3)) +
        Nat.card (SeqStartZero (m + 1)) + 1 := by
  classical
  have hsplit := Nat.card_congr (seqStartZeroSplitEquiv m)
  have hone :
      Nat.card {x : SeqStartZero (m + 4) //
        (x.1 (1 : Fin (m + 4))).1 = 1} =
        Nat.card (SeqStartZero (m + 3)) := by
    simpa [Nat.add_assoc] using Nat.card_congr (startZeroOneEquiv (m + 2))
  have htwoone :
      Nat.card {x : SeqStartZero (m + 4) //
        (x.1 (1 : Fin (m + 4))).1 = 2 ∧
          (x.1 (2 : Fin (m + 4))).1 = 1} =
        Nat.card (SeqStartZero (m + 1)) := by
    simpa [Nat.add_assoc] using Nat.card_congr (startZeroTwoOneEquiv m)
  have hex :
      Nat.card (SeqStartZeroExceptional m) = 1 := seqStartZeroExceptional_card m
  rw [Nat.card_sum, Nat.card_sum, hone, htwoone, hex] at hsplit
  omega

def dropZeroAt (m : ℕ) (p : Fin (m + 2)) (f : Fin (m + 2) → Fin (m + 2)) :
    Fin (m + 1) → Fin (m + 1) :=
  fun i => (0 : Fin (m + 1)).predAbove (f (p.succAbove i))

def insertZeroAt (m : ℕ) (p : Fin (m + 2)) (g : Fin (m + 1) → Fin (m + 1)) :
    Fin (m + 2) → Fin (m + 2) :=
  p.insertNth (0 : Fin (m + 2)) (fun i : Fin (m + 1) => (g i).succ)

lemma succAbove_val_eq {n : ℕ} (p : Fin (n + 1)) (i : Fin n) :
    (p.succAbove i).1 = if i.1 < p.1 then i.1 else i.1 + 1 := by
  by_cases h : i.1 < p.1
  · rw [if_pos h]
    have hfin : i.castSucc < p := h
    rw [Fin.succAbove_of_castSucc_lt p i hfin]
    rfl
  · rw [if_neg h]
    have hfin : p ≤ i.castSucc := by
      exact Fin.le_iff_val_le_val.2 (by simpa using le_of_not_gt h)
    rw [Fin.succAbove_of_le_castSucc p i hfin]
    rfl

lemma dropZeroAt_value_ne_zero {m : ℕ} {p : Fin (m + 2)}
    {f : Fin (m + 2) → Fin (m + 2)} (hf : Injective f) (hp : f p = 0)
    (i : Fin (m + 1)) : f (p.succAbove i) ≠ 0 := by
  intro hzero
  have hsame : f (p.succAbove i) = f p := by
    rw [hp]
    exact hzero
  exact (Fin.succAbove_ne p i) (hf hsame)

lemma dropZeroAt_bijective {m : ℕ} {p : Fin (m + 2)}
    {f : Fin (m + 2) → Fin (m + 2)} (hf : Bijective f) (hp : f p = 0) :
    Bijective (dropZeroAt m p f) := by
  classical
  refine (show Injective (dropZeroAt m p f) from ?_).bijective_of_finite
  intro i j hij
  have hni := dropZeroAt_value_ne_zero hf.1 hp i
  have hnj := dropZeroAt_value_ne_zero hf.1 hp j
  have hs := congrArg Fin.succ hij
  dsimp [dropZeroAt] at hs
  rw [Fin.succ_predAbove_zero hni, Fin.succ_predAbove_zero hnj] at hs
  exact Fin.succAbove_right_injective (hf.1 hs)

lemma dropZeroAt_cross_left {m : ℕ} (p : Fin (m + 2)) (i : Fin m)
    (h : Nat.dist (p.succAbove i.castSucc).1 (p.succAbove i.succ).1 ≠ 1) :
    Nat.dist (p.succAbove i.castSucc).1 p.1 = 1 := by
  simp [succAbove_val_eq, Nat.dist] at h ⊢
  split_ifs at h ⊢ <;> omega

lemma dropZeroAt_cross_right {m : ℕ} (p : Fin (m + 2)) (i : Fin m)
    (h : Nat.dist (p.succAbove i.castSucc).1 (p.succAbove i.succ).1 ≠ 1) :
    Nat.dist (p.succAbove i.succ).1 p.1 = 1 := by
  simp [succAbove_val_eq, Nat.dist] at h ⊢
  split_ifs at h ⊢ <;> omega

lemma dropZeroAt_seqGood {m : ℕ} {p : Fin (m + 2)}
    {f : Fin (m + 2) → Fin (m + 2)} (hf : seqGood (m + 2) f) (hp : f p = 0) :
    seqGood (m + 1) (dropZeroAt m p f) := by
  classical
  rw [seqGood_succ_iff_seqAdjGoodSucc]
  refine ⟨dropZeroAt_bijective hf.1 hp, ?_⟩
  intro i
  let a : Fin (m + 2) := p.succAbove i.castSucc
  let b : Fin (m + 2) := p.succAbove i.succ
  have hane : f a ≠ 0 := by
    simpa [a] using dropZeroAt_value_ne_zero hf.1.1 hp i.castSucc
  have hbne : f b ≠ 0 := by
    simpa [b] using dropZeroAt_value_ne_zero hf.1.1 hp i.succ
  have hapos : 1 ≤ (f a).1 := by
    exact Nat.pos_iff_ne_zero.2 (by
      intro hz
      exact hane (Fin.ext hz))
  have hbpos : 1 ≤ (f b).1 := by
    exact Nat.pos_iff_ne_zero.2 (by
      intro hz
      exact hbne (Fin.ext hz))
  change Nat.dist ((0 : Fin (m + 1)).predAbove (f a)).1
      ((0 : Fin (m + 1)).predAbove (f b)).1 ≤ 2
  rw [Fin.predAbove_zero_of_ne_zero hane, Fin.predAbove_zero_of_ne_zero hbne]
  change Nat.dist ((f a).1 - 1) ((f b).1 - 1) ≤ 2
  by_cases hidx : Nat.dist a.1 b.1 = 1
  · have h := hf.2 a b hidx
    exact (dist_sub_one_sub_one hapos hbpos).trans_le h
  · have hap := dropZeroAt_cross_left p i hidx
    have hbp := dropZeroAt_cross_right p i hidx
    have hpa : (f p).1 = 0 := by
      rw [hp]
      rfl
    have hda := hf.2 a p hap
    have hdb := hf.2 b p hbp
    rw [hpa] at hda hdb
    unfold Nat.dist at hda hdb ⊢
    omega

lemma insertZeroAt_bijective {m : ℕ} {p : Fin (m + 2)}
    {g : Fin (m + 1) → Fin (m + 1)} (hg : Bijective g) :
    Bijective (insertZeroAt m p g) := by
  classical
  refine (show Injective (insertZeroAt m p g) from ?_).bijective_of_finite
  intro x y hxy
  by_cases hx : x = p
  · subst x
    by_cases hy : y = p
    · exact hy.symm
    · obtain ⟨iy, hiy⟩ := Fin.exists_succAbove_eq hy
      rw [← hiy] at hxy
      have hv := congrArg (fun z : Fin (m + 2) => z.1) hxy
      simp [insertZeroAt] at hv
  · obtain ⟨ix, hix⟩ := Fin.exists_succAbove_eq hx
    by_cases hy : y = p
    · subst hy
      rw [← hix] at hxy
      have hv := congrArg (fun z : Fin (m + 2) => z.1) hxy
      simp [insertZeroAt] at hv
    · obtain ⟨iy, hiy⟩ := Fin.exists_succAbove_eq hy
      rw [← hix, ← hiy] at hxy
      have hgij : g ix = g iy := by
        apply Fin.succ_injective
        simpa [insertZeroAt] using hxy
      rw [← hix, ← hiy, hg.1 hgij]

lemma insertZeroAt_seqGood_of_edge {m : ℕ} {g : Fin (m + 1) → Fin (m + 1)}
    {j : Fin m} (hg : seqGood (m + 1) g) (hj : seqEdge01At m g j) :
    seqGood (m + 2) (insertZeroAt m j.castSucc.succ g) := by
  classical
  rw [seqGood_succ_iff_seqAdjGoodSucc]
  refine ⟨insertZeroAt_bijective hg.1, ?_⟩
  intro i
  by_cases hij : i.1 = j.1
  · have hpos₁ : (i.castSucc : Fin (m + 2)) = j.castSucc.succ.succAbove j.castSucc := by
      ext
      simp [succAbove_val_eq, hij]
    have hpos₂ : (i.succ : Fin (m + 2)) = j.castSucc.succ := by
      ext
      simp [hij]
    rw [hpos₁, hpos₂]
    have hvleft :
        ((insertZeroAt m j.castSucc.succ g)
          (j.castSucc.succ.succAbove j.castSucc)).1 =
          (g j.castSucc).1 + 1 := by
      have happ := Fin.insertNth_apply_succAbove
        (α := fun _ : Fin (m + 2) => Fin (m + 2)) (i := j.castSucc.succ)
        (x := (0 : Fin (m + 2)))
        (p := fun i : Fin (m + 1) => (g i).succ) j.castSucc
      simpa [insertZeroAt] using congrArg (fun z : Fin (m + 2) => z.1) happ
    have hvzero : ((insertZeroAt m j.castSucc.succ g) j.castSucc.succ).1 = 0 := by
      simp [insertZeroAt]
    rcases hj with hj | hj
    · rw [hvleft, hvzero]
      unfold Nat.dist
      omega
    · rw [hvleft, hvzero]
      unfold Nat.dist
      omega
  · by_cases hij' : i.1 = j.1 + 1
    · have hpos₁ : (i.castSucc : Fin (m + 2)) = j.castSucc.succ := by
        ext
        simp [hij']
      have hpos₂ : (i.succ : Fin (m + 2)) = j.castSucc.succ.succAbove j.succ := by
          ext
          simp [succAbove_val_eq, hij']
      rw [hpos₁, hpos₂]
      have hvright :
          ((insertZeroAt m j.castSucc.succ g)
            (j.castSucc.succ.succAbove j.succ)).1 =
            (g j.succ).1 + 1 := by
        have happ := Fin.insertNth_apply_succAbove
          (α := fun _ : Fin (m + 2) => Fin (m + 2)) (i := j.castSucc.succ)
          (x := (0 : Fin (m + 2)))
          (p := fun i : Fin (m + 1) => (g i).succ) j.succ
        simpa [insertZeroAt] using congrArg (fun z : Fin (m + 2) => z.1) happ
      have hvzero : ((insertZeroAt m j.castSucc.succ g) j.castSucc.succ).1 = 0 := by
        simp [insertZeroAt]
      rcases hj with hj | hj
      · rw [hvright, hvzero]
        unfold Nat.dist
        omega
      · rw [hvright, hvzero]
        unfold Nat.dist
        omega
    · have hside : i.1 < j.1 ∨ j.1 + 1 < i.1 := by omega
      rcases hside with hlt | hgt
      · let k : Fin m := ⟨i.1, by
          have hi := i.2
          omega⟩
        have hpos₁ : (i.castSucc : Fin (m + 2)) =
            j.castSucc.succ.succAbove k.castSucc := by
          have hklt : (k.castSucc : Fin (m + 1)).1 < (j.castSucc.succ : Fin (m + 2)).1 := by
            dsimp [k]
            omega
          ext
          simp [succAbove_val_eq, k, hklt]
          omega
        have hpos₂ : (i.succ : Fin (m + 2)) =
            j.castSucc.succ.succAbove k.succ := by
          have hklt : (k.succ : Fin (m + 1)).1 < (j.castSucc.succ : Fin (m + 2)).1 := by
            dsimp [k]
            omega
          ext
          simp [succAbove_val_eq, k, hklt]
          omega
        rw [hpos₁, hpos₂]
        have hv₁ :
            ((insertZeroAt m j.castSucc.succ g)
              (j.castSucc.succ.succAbove k.castSucc)).1 =
              (g k.castSucc).1 + 1 := by
          have happ := Fin.insertNth_apply_succAbove
            (α := fun _ : Fin (m + 2) => Fin (m + 2)) (i := j.castSucc.succ)
            (x := (0 : Fin (m + 2)))
            (p := fun i : Fin (m + 1) => (g i).succ) k.castSucc
          simpa [insertZeroAt] using congrArg (fun z : Fin (m + 2) => z.1) happ
        have hv₂ :
            ((insertZeroAt m j.castSucc.succ g)
              (j.castSucc.succ.succAbove k.succ)).1 =
              (g k.succ).1 + 1 := by
          have happ := Fin.insertNth_apply_succAbove
            (α := fun _ : Fin (m + 2) => Fin (m + 2)) (i := j.castSucc.succ)
            (x := (0 : Fin (m + 2)))
            (p := fun i : Fin (m + 1) => (g i).succ) k.succ
          simpa [insertZeroAt] using congrArg (fun z : Fin (m + 2) => z.1) happ
        rw [hv₁, hv₂]
        have hadj := (seqGood_succ_iff_seqAdjGoodSucc m g).mp hg
        have h := hadj.2 k
        simpa [insertZeroAt, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
          (Nat.dist_add_add_right (g k.castSucc).1 1 (g k.succ).1).trans_le h
      · let k : Fin m := ⟨i.1 - 1, by
          have hi := i.2
          omega⟩
        have hpos₁ : (i.castSucc : Fin (m + 2)) =
            j.castSucc.succ.succAbove k.castSucc := by
          ext
          have hsub : i.1 - 1 + 1 = i.1 := by omega
          simp [succAbove_val_eq, k, hsub]
          omega
        have hpos₂ : (i.succ : Fin (m + 2)) =
            j.castSucc.succ.succAbove k.succ := by
          ext
          have hsub : i.1 - 1 + 1 = i.1 := by omega
          simp [succAbove_val_eq, k, hsub]
          omega
        rw [hpos₁, hpos₂]
        have hv₁ :
            ((insertZeroAt m j.castSucc.succ g)
              (j.castSucc.succ.succAbove k.castSucc)).1 =
              (g k.castSucc).1 + 1 := by
          have happ := Fin.insertNth_apply_succAbove
            (α := fun _ : Fin (m + 2) => Fin (m + 2)) (i := j.castSucc.succ)
            (x := (0 : Fin (m + 2)))
            (p := fun i : Fin (m + 1) => (g i).succ) k.castSucc
          simpa [insertZeroAt] using congrArg (fun z : Fin (m + 2) => z.1) happ
        have hv₂ :
            ((insertZeroAt m j.castSucc.succ g)
              (j.castSucc.succ.succAbove k.succ)).1 =
              (g k.succ).1 + 1 := by
          have happ := Fin.insertNth_apply_succAbove
            (α := fun _ : Fin (m + 2) => Fin (m + 2)) (i := j.castSucc.succ)
            (x := (0 : Fin (m + 2)))
            (p := fun i : Fin (m + 1) => (g i).succ) k.succ
          simpa [insertZeroAt] using congrArg (fun z : Fin (m + 2) => z.1) happ
        rw [hv₁, hv₂]
        have hadj := (seqGood_succ_iff_seqAdjGoodSucc m g).mp hg
        have h := hadj.2 k
        simpa [insertZeroAt, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
          (Nat.dist_add_add_right (g k.castSucc).1 1 (g k.succ).1).trans_le h

lemma dropZeroAt_insertZeroAt (m : ℕ) (p : Fin (m + 2))
    (g : Fin (m + 1) → Fin (m + 1)) :
    dropZeroAt m p (insertZeroAt m p g) = g := by
  ext i
  simp [dropZeroAt, insertZeroAt]

lemma insertZeroAt_dropZeroAt {m : ℕ} {p : Fin (m + 2)}
    {f : Fin (m + 2) → Fin (m + 2)} (hf : Injective f) (hp : f p = 0) :
    insertZeroAt m p (dropZeroAt m p f) = f := by
  ext x
  by_cases hx : x = p
  · subst x
    simp [insertZeroAt, hp]
  · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hx
    rw [← hi]
    have hne := dropZeroAt_value_ne_zero hf hp i
    simp [insertZeroAt, dropZeroAt, hne]

def internalZeroEdgeIndex (m : ℕ) (p : Fin (m + 2))
    (hp0 : p ≠ 0) (hplast : p ≠ Fin.last (m + 1)) : Fin m :=
  ⟨p.1 - 1, by
    have hp_lt := p.2
    have hp_pos : p.1 ≠ 0 := by
      intro h
      exact hp0 (Fin.ext h)
    have hp_last : p.1 ≠ m + 1 := by
      intro h
      apply hplast
      apply Fin.ext
      simpa using h
    omega⟩

lemma dropZeroAt_edge01At {m : ℕ} {p : Fin (m + 2)}
    {f : Fin (m + 2) → Fin (m + 2)} (hf : seqGood (m + 2) f) (hp : f p = 0)
    (hp0 : p ≠ 0) (hplast : p ≠ Fin.last (m + 1)) :
    seqEdge01At m (dropZeroAt m p f) (internalZeroEdgeIndex m p hp0 hplast) := by
  classical
  let q : Fin m := internalZeroEdgeIndex m p hp0 hplast
  let l : Fin (m + 2) := ⟨p.1 - 1, by
    have hp_pos : p.1 ≠ 0 := by
      intro h
      exact hp0 (Fin.ext h)
    omega⟩
  let r : Fin (m + 2) := ⟨p.1 + 1, by
    have hp_last : p.1 ≠ m + 1 := by
      intro h
      apply hplast
      apply Fin.ext
      simpa using h
    have hp_lt := p.2
    omega⟩
  have hq : q.1 = p.1 - 1 := rfl
  have hposl : p.succAbove q.castSucc = l := by
    ext
    simp [succAbove_val_eq, q, l, internalZeroEdgeIndex]
    omega
  have hposr : p.succAbove q.succ = r := by
    ext
    have hsub : p.1 - 1 + 1 = p.1 := by
      have hp_pos : p.1 ≠ 0 := by
        intro h
        exact hp0 (Fin.ext h)
      omega
    simp [succAbove_val_eq, q, r, internalZeroEdgeIndex, hsub]
  have hflne0 : f l ≠ 0 := by
    have hlp : l ≠ p := by
      intro h
      have hv := congrArg (fun z : Fin (m + 2) => z.1) h
      dsimp [l] at hv
      have hp_pos : p.1 ≠ 0 := by
        intro hz
        exact hp0 (Fin.ext hz)
      omega
    intro hz
    have hsame : f l = f p := by rw [hp]; exact hz
    exact hlp (hf.1.1 hsame)
  have hfrne0 : f r ≠ 0 := by
    have hrp : r ≠ p := by
      intro h
      have hv := congrArg (fun z : Fin (m + 2) => z.1) h
      dsimp [r] at hv
      omega
    intro hz
    have hsame : f r = f p := by rw [hp]; exact hz
    exact hrp (hf.1.1 hsame)
  have hflpos : 1 ≤ (f l).1 := by
    exact Nat.pos_iff_ne_zero.2 (by intro hz; exact hflne0 (Fin.ext hz))
  have hfrpos : 1 ≤ (f r).1 := by
    exact Nat.pos_iff_ne_zero.2 (by intro hz; exact hfrne0 (Fin.ext hz))
  have hdlidx : Nat.dist l.1 p.1 = 1 := by
    have hp_pos : p.1 ≠ 0 := by
      intro h
      exact hp0 (Fin.ext h)
    dsimp [l]
    unfold Nat.dist
    omega
  have hdridx : Nat.dist r.1 p.1 = 1 := by
    dsimp [r]
    unfold Nat.dist
    omega
  have hfp : (f p).1 = 0 := by rw [hp]; rfl
  have hdl := hf.2 l p hdlidx
  have hdr := hf.2 r p hdridx
  rw [hfp] at hdl hdr
  unfold Nat.dist at hdl hdr
  have hfl_cases : (f l).1 = 1 ∨ (f l).1 = 2 := by omega
  have hfr_cases : (f r).1 = 1 ∨ (f r).1 = 2 := by omega
  have hflr_ne : (f l).1 ≠ (f r).1 := by
    intro hv
    have hlr : l = r := hf.1.1 (Fin.ext hv)
    have hvpos := congrArg (fun z : Fin (m + 2) => z.1) hlr
    dsimp [l, r] at hvpos
    omega
  change
    (((dropZeroAt m p f) q.castSucc).1 = 0 ∧ ((dropZeroAt m p f) q.succ).1 = 1) ∨
      (((dropZeroAt m p f) q.castSucc).1 = 1 ∧ ((dropZeroAt m p f) q.succ).1 = 0)
  simp [dropZeroAt, hposl, hposr]
  rw [Fin.predAbove_zero_of_ne_zero hflne0, Fin.predAbove_zero_of_ne_zero hfrne0]
  simp [Fin.ext_iff]
  rcases hfl_cases with hfl | hfl <;> rcases hfr_cases with hfr | hfr
  · exact (hflr_ne (by rw [hfl, hfr])).elim
  · left
    omega
  · right
    omega
  · exact (hflr_ne (by rw [hfl, hfr])).elim

abbrev SeqAll (n : ℕ) : Type :=
  {f : Fin n → Fin n // seqGood n f}

abbrev SeqEdge01Marked (n : ℕ) : Type :=
  {x : (f : Fin (n + 1) → Fin (n + 1)) × Fin n //
    seqGood (n + 1) x.1 ∧ seqEdge01At n x.1 x.2}

abbrev SeqAllInternalZero (m : ℕ) : Type :=
  {x : SeqAll (m + 2) //
    (x.1 (0 : Fin (m + 2))).1 ≠ 0 ∧ (x.1 (Fin.last (m + 1))).1 ≠ 0}

noncomputable def zeroPos (m : ℕ) (f : Fin (m + 2) → Fin (m + 2))
    (hf : Bijective f) : Fin (m + 2) :=
  Classical.choose (hf.2 (0 : Fin (m + 2)))

lemma zeroPos_spec (m : ℕ) (f : Fin (m + 2) → Fin (m + 2))
    (hf : Bijective f) : f (zeroPos m f hf) = 0 :=
  Classical.choose_spec (hf.2 (0 : Fin (m + 2)))

lemma insertZeroAt_zero_value (m : ℕ) (p : Fin (m + 2))
    (g : Fin (m + 1) → Fin (m + 1)) :
    insertZeroAt m p g p = 0 := by
  simp [insertZeroAt]

noncomputable def internalZeroEquivEdge (m : ℕ) :
    SeqAllInternalZero m ≃ SeqEdge01Marked m where
  toFun x := by
    classical
    let f : Fin (m + 2) → Fin (m + 2) := x.1.1
    have hf : seqGood (m + 2) f := x.1.2
    let p : Fin (m + 2) := zeroPos m f hf.1
    have hp : f p = 0 := zeroPos_spec m f hf.1
    have hp0 : p ≠ 0 := by
      intro h
      have h0 : (f (0 : Fin (m + 2))).1 = 0 := by
        rw [← h, hp]
        rfl
      exact x.2.1 h0
    have hplast : p ≠ Fin.last (m + 1) := by
      intro h
      have hlast : (f (Fin.last (m + 1))).1 = 0 := by
        rw [← h, hp]
        rfl
      exact x.2.2 hlast
    exact ⟨⟨dropZeroAt m p f, internalZeroEdgeIndex m p hp0 hplast⟩,
      dropZeroAt_seqGood hf hp, dropZeroAt_edge01At hf hp hp0 hplast⟩
  invFun y := by
    classical
    let g : Fin (m + 1) → Fin (m + 1) := y.1.1
    let j : Fin m := y.1.2
    let p : Fin (m + 2) := j.castSucc.succ
    have hg : seqGood (m + 1) g := y.2.1
    have hedge : seqEdge01At m g j := y.2.2
    let f : Fin (m + 2) → Fin (m + 2) := insertZeroAt m p g
    have hf : seqGood (m + 2) f := insertZeroAt_seqGood_of_edge hg hedge
    have hp : f p = 0 := insertZeroAt_zero_value m p g
    have hp0 : p ≠ 0 := by
      intro h
      have hv := congrArg (fun z : Fin (m + 2) => z.1) h
      dsimp [p] at hv
      omega
    have hplast : p ≠ Fin.last (m + 1) := by
      intro h
      have hv := congrArg (fun z : Fin (m + 2) => z.1) h
      dsimp [p] at hv
      have hjlt := j.2
      omega
    refine ⟨⟨f, hf⟩, ?_⟩
    constructor
    · intro h0
      have hsame : f (0 : Fin (m + 2)) = f p := by
        rw [hp]
        exact Fin.ext h0
      exact hp0 ((hf.1.1 hsame).symm)
    · intro hlast
      have hsame : f (Fin.last (m + 1)) = f p := by
        rw [hp]
        exact Fin.ext hlast
      exact hplast ((hf.1.1 hsame).symm)
  left_inv x := by
    classical
    apply Subtype.ext
    apply Subtype.ext
    let f : Fin (m + 2) → Fin (m + 2) := x.1.1
    have hf : seqGood (m + 2) f := x.1.2
    let p : Fin (m + 2) := zeroPos m f hf.1
    have hp : f p = 0 := zeroPos_spec m f hf.1
    have hp0 : p ≠ 0 := by
      intro h
      have h0 : (f (0 : Fin (m + 2))).1 = 0 := by
        rw [← h, hp]
        rfl
      exact x.2.1 h0
    have hplast : p ≠ Fin.last (m + 1) := by
      intro h
      have hlast : (f (Fin.last (m + 1))).1 = 0 := by
        rw [← h, hp]
        rfl
      exact x.2.2 hlast
    have hpeq : (internalZeroEdgeIndex m p hp0 hplast).castSucc.succ = p := by
      ext
      have hp_pos : p.1 ≠ 0 := by
        intro h
        exact hp0 (Fin.ext h)
      simp [internalZeroEdgeIndex]
      omega
    change insertZeroAt m ((internalZeroEdgeIndex m p hp0 hplast).castSucc.succ)
        (dropZeroAt m p f) = f
    rw [hpeq]
    exact insertZeroAt_dropZeroAt hf.1.1 hp
  right_inv y := by
    classical
    rcases y with ⟨⟨g, j⟩, hy⟩
    apply Subtype.ext
    let p : Fin (m + 2) := j.castSucc.succ
    let f : Fin (m + 2) → Fin (m + 2) := insertZeroAt m p g
    have hg : seqGood (m + 1) g := hy.1
    have hedge : seqEdge01At m g j := hy.2
    have hf : seqGood (m + 2) f := insertZeroAt_seqGood_of_edge hg hedge
    have hp : f p = 0 := insertZeroAt_zero_value m p g
    have hz : f (zeroPos m f hf.1) = 0 := zeroPos_spec m f hf.1
    have hzpos : zeroPos m f hf.1 = p := by
      exact hf.1.1 (by rw [hz, hp])
    apply Sigma.ext
    · change dropZeroAt m (zeroPos m f hf.1) f = g
      rw [hzpos]
      exact dropZeroAt_insertZeroAt m p g
    · simp
      ext
      have hzval : (zeroPos m f hf.1).1 = p.1 := congrArg (fun z : Fin (m + 2) => z.1) hzpos
      have hp0 : p ≠ 0 := by
        intro h
        have hv := congrArg (fun z : Fin (m + 2) => z.1) h
        dsimp [p] at hv
        omega
      have hplast : p ≠ Fin.last (m + 1) := by
        intro h
        have hv := congrArg (fun z : Fin (m + 2) => z.1) h
        dsimp [p] at hv
        have hjlt := j.2
        omega
      change (zeroPos m f hf.1).1 - 1 = j.1
      dsimp [p] at hzval
      omega

def revSeq (n : ℕ) (f : Fin n → Fin n) : Fin n → Fin n :=
  fun i => f i.rev

lemma dist_rev (n : ℕ) (i j : Fin n) :
    Nat.dist i.rev.1 j.rev.1 = Nat.dist i.1 j.1 := by
  rw [Fin.val_rev, Fin.val_rev]
  unfold Nat.dist
  omega

lemma revSeq_seqGood {n : ℕ} {f : Fin n → Fin n} (hf : seqGood n f) :
    seqGood n (revSeq n f) := by
  refine ⟨?_, ?_⟩
  · exact hf.1.comp Fin.rev_bijective
  · intro i j hij
    exact hf.2 i.rev j.rev ((dist_rev n i j).trans hij)

noncomputable def startZeroAllEquiv (m : ℕ) :
    {x : SeqAll (m + 2) // (x.1 (0 : Fin (m + 2))).1 = 0} ≃
      SeqStartZero (m + 2) where
  toFun x := ⟨x.1.1, x.1.2, by
    refine ⟨by omega, ?_⟩
    simpa using x.2⟩
  invFun x := ⟨⟨x.1, x.2.1⟩, by
    rcases x.2.2 with ⟨_, h0⟩
    simpa using h0⟩
  left_inv x := by
    rfl
  right_inv x := by
    rfl

noncomputable def endZeroAllEquiv (m : ℕ) :
    {x : SeqAll (m + 2) // (x.1 (Fin.last (m + 1))).1 = 0} ≃
      SeqStartZero (m + 2) where
  toFun x := ⟨revSeq (m + 2) x.1.1, revSeq_seqGood x.1.2, by
    refine ⟨by omega, ?_⟩
    simp [revSeq]
    simpa using x.2⟩
  invFun x := by
    refine ⟨⟨revSeq (m + 2) x.1, revSeq_seqGood x.2.1⟩, ?_⟩
    simp [revSeq]
    rcases x.2.2 with ⟨_, h0⟩
    simpa using h0
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    ext i
    simp [revSeq]
  right_inv x := by
    apply Subtype.ext
    ext i
    simp [revSeq]

noncomputable def seqAllSplitEquiv (m : ℕ) :
    SeqAll (m + 2) ≃
      ({x : SeqAll (m + 2) // (x.1 (0 : Fin (m + 2))).1 = 0} ⊕
        ({x : SeqAll (m + 2) // (x.1 (Fin.last (m + 1))).1 = 0} ⊕
          SeqAllInternalZero m)) where
  toFun x := by
    classical
    by_cases h0 : (x.1 (0 : Fin (m + 2))).1 = 0
    · exact Sum.inl ⟨x, h0⟩
    · by_cases hl : (x.1 (Fin.last (m + 1))).1 = 0
      · exact Sum.inr (Sum.inl ⟨x, hl⟩)
      · exact Sum.inr (Sum.inr ⟨x, h0, hl⟩)
  invFun y := by
    exact match y with
      | Sum.inl x => x.1
      | Sum.inr (Sum.inl x) => x.1
      | Sum.inr (Sum.inr x) => x.1
  left_inv x := by
    classical
    dsimp
    by_cases h0 : (x.1 (0 : Fin (m + 2))).1 = 0
    · simp [h0]
    · by_cases hl : (x.1 (Fin.last (m + 1))).1 = 0 <;> simp [h0, hl]
  right_inv y := by
    classical
    cases y with
    | inl y =>
        dsimp
        simp [y.2]
    | inr yz =>
        cases yz with
        | inl y =>
            dsimp
            have hnot0 : ¬(y.1.1 (0 : Fin (m + 2))).1 = 0 := by
              intro h0
              have hsame : y.1.1 (0 : Fin (m + 2)) = y.1.1 (Fin.last (m + 1)) := by
                ext
                rw [h0, y.2]
              have hidx := y.1.2.1.1 hsame
              have hv := congrArg (fun z : Fin (m + 2) => z.1) hidx
              simp at hv
            simp [hnot0, y.2]
        | inr y =>
            dsimp
            simp [y.2.1, y.2.2]

lemma seqAll_card_recurrence (m : ℕ) :
    Nat.card (SeqAll (m + 2)) =
      2 * Nat.card (SeqStartZero (m + 2)) + Nat.card (SeqEdge01Marked m) := by
  classical
  have hsplit := Nat.card_congr (seqAllSplitEquiv m)
  have hstart :
      Nat.card {x : SeqAll (m + 2) // (x.1 (0 : Fin (m + 2))).1 = 0} =
        Nat.card (SeqStartZero (m + 2)) :=
    Nat.card_congr (startZeroAllEquiv m)
  have hend :
      Nat.card {x : SeqAll (m + 2) // (x.1 (Fin.last (m + 1))).1 = 0} =
        Nat.card (SeqStartZero (m + 2)) :=
    Nat.card_congr (endZeroAllEquiv m)
  have hint :
      Nat.card (SeqAllInternalZero m) = Nat.card (SeqEdge01Marked m) :=
    Nat.card_congr (internalZeroEquivEdge m)
  rw [Nat.card_sum, Nat.card_sum, hstart, hend, hint] at hsplit
  omega

abbrev SeqEdgeStartZero (m : ℕ) : Type :=
  {x : SeqEdge01Marked (m + 1) // (x.1.1 (0 : Fin (m + 2))).1 = 0}

abbrev SeqEdgeEndZero (m : ℕ) : Type :=
  {x : SeqEdge01Marked (m + 1) // (x.1.1 (Fin.last (m + 1))).1 = 0}

abbrev SeqEdgeInternalZeroMarked (m : ℕ) : Type :=
  {x : SeqEdge01Marked (m + 1) //
    (x.1.1 (0 : Fin (m + 2))).1 ≠ 0 ∧
      (x.1.1 (Fin.last (m + 1))).1 ≠ 0}

lemma edge01At_start_zero_index {m : ℕ} {f : Fin (m + 2) → Fin (m + 2)}
    {j : Fin (m + 1)} (hf : Injective f) (h0 : (f (0 : Fin (m + 2))).1 = 0)
    (hj : seqEdge01At (m + 1) f j) :
    j = 0 ∧ (f (1 : Fin (m + 2))).1 = 1 := by
  rcases hj with hj | hj
  · have hjcast : j.castSucc = (0 : Fin (m + 2)) := by
      apply hf
      ext
      rw [hj.1, h0]
    have hj0 : j = 0 := by
      apply Fin.ext
      have hv := congrArg (fun z : Fin (m + 2) => z.1) hjcast
      simpa using hv
    refine ⟨hj0, ?_⟩
    have hsucc : j.succ = (1 : Fin (m + 2)) := by
      ext
      simp [hj0]
    rw [← hsucc]
    exact hj.2
  · have hjsucc : j.succ = (0 : Fin (m + 2)) := by
      apply hf
      ext
      rw [hj.2, h0]
    exact (Fin.succ_ne_zero j hjsucc).elim

lemma edge01At_end_zero_index {m : ℕ} {f : Fin (m + 2) → Fin (m + 2)}
    {j : Fin (m + 1)} (hf : Injective f)
    (hlast : (f (Fin.last (m + 1))).1 = 0) (hj : seqEdge01At (m + 1) f j) :
    j = Fin.last m ∧ (f (⟨m, by omega⟩ : Fin (m + 2))).1 = 1 := by
  rcases hj with hj | hj
  · have hjcast : j.castSucc = Fin.last (m + 1) := by
      apply hf
      ext
      rw [hj.1, hlast]
    have hv := congrArg (fun z : Fin (m + 2) => z.1) hjcast
    simp at hv
    omega
  · have hjsucc : j.succ = Fin.last (m + 1) := by
      apply hf
      ext
      rw [hj.2, hlast]
    have hjlast : j = Fin.last m := by
      apply Fin.ext
      have hv := congrArg (fun z : Fin (m + 2) => z.1) hjsucc
      simp at hv ⊢
      omega
    refine ⟨hjlast, ?_⟩
    have hcast : j.castSucc = (⟨m, by omega⟩ : Fin (m + 2)) := by
      ext
      simp [hjlast]
    rw [← hcast]
    exact hj.1

noncomputable def edgeStartZeroEquivStartZeroOne (m : ℕ) :
    SeqEdgeStartZero m ≃
      {x : SeqStartZero (m + 2) // (x.1 (1 : Fin (m + 2))).1 = 1} where
  toFun x := by
    classical
    let f : Fin (m + 2) → Fin (m + 2) := x.1.1.1
    have hf : seqGood (m + 2) f := x.1.2.1
    have hstart : seqStarts (m + 2) 0 f := by
      refine ⟨by omega, ?_⟩
      simpa [f] using x.2
    have hnext := (edge01At_start_zero_index (m := m) hf.1.1 (by simpa [f] using x.2)
      x.1.2.2).2
    exact ⟨⟨f, hf, hstart⟩, hnext⟩
  invFun y := by
    classical
    refine ⟨⟨⟨y.1.1, (0 : Fin (m + 1))⟩, y.1.2.1, ?_⟩, ?_⟩
    · left
      constructor
      · rcases y.1.2.2 with ⟨_, h0⟩
        simpa using h0
      · simpa using y.2
    · rcases y.1.2.2 with ⟨_, h0⟩
      simpa using h0
  left_inv x := by
    classical
    rcases x with ⟨⟨⟨f, j⟩, hx⟩, h0⟩
    dsimp
    have hj0 := (edge01At_start_zero_index (m := m) hx.1.1.1 h0 hx.2).1
    cases hj0
    rfl
  right_inv y := by
    rfl

noncomputable def edgeStartZeroEquiv (m : ℕ) :
    SeqEdgeStartZero m ≃ SeqStartZero (m + 1) :=
  (edgeStartZeroEquivStartZeroOne m).trans (startZeroOneEquiv m)

noncomputable def edgeEndZeroEquivStartZeroOne (m : ℕ) :
    SeqEdgeEndZero m ≃
      {x : SeqStartZero (m + 2) // (x.1 (1 : Fin (m + 2))).1 = 1} where
  toFun x := by
    classical
    let f : Fin (m + 2) → Fin (m + 2) := x.1.1.1
    have hf : seqGood (m + 2) f := x.1.2.1
    have hstart : seqStarts (m + 2) 0 (revSeq (m + 2) f) := by
      refine ⟨by omega, ?_⟩
      simp [revSeq]
      simpa [f] using x.2
    have hpen := (edge01At_end_zero_index (m := m) hf.1.1 (by simpa [f] using x.2)
      x.1.2.2).2
    have hnext : ((revSeq (m + 2) f) (1 : Fin (m + 2))).1 = 1 := by
      have hrev : (1 : Fin (m + 2)).rev = (⟨m, by omega⟩ : Fin (m + 2)) := by
        ext
        simp [Fin.val_rev]
      rw [revSeq, hrev]
      exact hpen
    exact ⟨⟨revSeq (m + 2) f, revSeq_seqGood hf, hstart⟩, hnext⟩
  invFun y := by
    classical
    let f : Fin (m + 2) → Fin (m + 2) := revSeq (m + 2) y.1.1
    refine ⟨⟨⟨f, Fin.last m⟩, revSeq_seqGood y.1.2.1, ?_⟩, ?_⟩
    · right
      constructor
      · have hrev : ((Fin.last m).castSucc : Fin (m + 2)).rev =
            (1 : Fin (m + 2)) := by
          ext
          simp [Fin.val_rev]
        change (y.1.1 (((Fin.last m).castSucc : Fin (m + 2)).rev)).1 = 1
        rw [hrev]
        exact y.2
      · rcases y.1.2.2 with ⟨_, h0⟩
        have hrev : ((Fin.last m).succ : Fin (m + 2)).rev =
            (0 : Fin (m + 2)) := by
          ext
          simp [Fin.val_rev]
        change (y.1.1 (((Fin.last m).succ : Fin (m + 2)).rev)).1 = 0
        rw [hrev]
        exact h0
    · rcases y.1.2.2 with ⟨_, h0⟩
      have hrev : (Fin.last (m + 1)).rev = (0 : Fin (m + 2)) := by
        ext
        simp [Fin.val_rev]
      change (y.1.1 ((Fin.last (m + 1)).rev)).1 = 0
      rw [hrev]
      exact h0
  left_inv x := by
    classical
    rcases x with ⟨⟨⟨f, j⟩, hx⟩, hlast⟩
    dsimp
    have hjlast := (edge01At_end_zero_index (m := m) hx.1.1.1 hlast hx.2).1
    cases hjlast
    apply Subtype.ext
    apply Subtype.ext
    apply Sigma.ext
    · ext i
      simp [revSeq]
    · apply heq_of_eq
      apply Fin.ext
      rfl
  right_inv y := by
    classical
    apply Subtype.ext
    apply Subtype.ext
    ext i
    simp [revSeq]

noncomputable def edgeEndZeroEquiv (m : ℕ) :
    SeqEdgeEndZero m ≃ SeqStartZero (m + 1) :=
  (edgeEndZeroEquivStartZeroOne m).trans (startZeroOneEquiv m)

def internalLeft (m : ℕ) (p : Fin (m + 2)) (hp0 : p ≠ 0) : Fin (m + 2) :=
  ⟨p.1 - 1, by
    have hp_pos : p.1 ≠ 0 := by
      intro h
      exact hp0 (Fin.ext h)
    omega⟩

def internalRight (m : ℕ) (p : Fin (m + 2))
    (hplast : p ≠ Fin.last (m + 1)) : Fin (m + 2) :=
  ⟨p.1 + 1, by
    have hp_last : p.1 ≠ m + 1 := by
      intro h
      apply hplast
      apply Fin.ext
      simpa using h
    have hp_lt := p.2
    omega⟩

def originalInternalEdgeIndex (m : ℕ) (f : Fin (m + 2) → Fin (m + 2))
    (p : Fin (m + 2)) (hp0 : p ≠ 0) (hplast : p ≠ Fin.last (m + 1)) :
    Fin (m + 1) :=
  if (f (internalLeft m p hp0)).1 = 1 then
    ⟨p.1 - 1, by
      have hp_pos : p.1 ≠ 0 := by
        intro h
        exact hp0 (Fin.ext h)
      omega⟩
  else
    ⟨p.1, by
      have hp_last : p.1 ≠ m + 1 := by
        intro h
        apply hplast
        apply Fin.ext
        simpa using h
      have hp_lt := p.2
      omega⟩

lemma internal_neighbors_one_two {m : ℕ} {f : Fin (m + 2) → Fin (m + 2)}
    {p : Fin (m + 2)} (hf : seqGood (m + 2) f) (hp : f p = 0)
    (hp0 : p ≠ 0) (hplast : p ≠ Fin.last (m + 1)) :
    ((f (internalLeft m p hp0)).1 = 1 ∧
      (f (internalRight m p hplast)).1 = 2) ∨
      ((f (internalLeft m p hp0)).1 = 2 ∧
        (f (internalRight m p hplast)).1 = 1) := by
  let l : Fin (m + 2) := internalLeft m p hp0
  let r : Fin (m + 2) := internalRight m p hplast
  have hlp : l ≠ p := by
    intro h
    have hv := congrArg (fun z : Fin (m + 2) => z.1) h
    have hp_pos : p.1 ≠ 0 := by
      intro hz
      exact hp0 (Fin.ext hz)
    dsimp [l, internalLeft] at hv
    omega
  have hrp : r ≠ p := by
    intro h
    have hv := congrArg (fun z : Fin (m + 2) => z.1) h
    dsimp [r, internalRight] at hv
    omega
  have hflne0 : (f l).1 ≠ 0 := by
    intro hv
    have hsame : f l = f p := by
      rw [hp]
      exact Fin.ext hv
    exact hlp (hf.1.1 hsame)
  have hfrne0 : (f r).1 ≠ 0 := by
    intro hv
    have hsame : f r = f p := by
      rw [hp]
      exact Fin.ext hv
    exact hrp (hf.1.1 hsame)
  have hdlidx : Nat.dist l.1 p.1 = 1 := by
    have hp_pos : p.1 ≠ 0 := by
      intro h
      exact hp0 (Fin.ext h)
    dsimp [l, internalLeft]
    unfold Nat.dist
    omega
  have hdridx : Nat.dist r.1 p.1 = 1 := by
    dsimp [r, internalRight]
    unfold Nat.dist
    omega
  have hfp : (f p).1 = 0 := by rw [hp]; rfl
  have hdl := hf.2 l p hdlidx
  have hdr := hf.2 r p hdridx
  rw [hfp] at hdl hdr
  unfold Nat.dist at hdl hdr
  have hfl_cases : (f l).1 = 1 ∨ (f l).1 = 2 := by omega
  have hfr_cases : (f r).1 = 1 ∨ (f r).1 = 2 := by omega
  have hflr_ne : (f l).1 ≠ (f r).1 := by
    intro hv
    have hlr : l = r := hf.1.1 (Fin.ext hv)
    have hvpos := congrArg (fun z : Fin (m + 2) => z.1) hlr
    dsimp [l, r, internalLeft, internalRight] at hvpos
    omega
  rcases hfl_cases with hfl | hfl <;> rcases hfr_cases with hfr | hfr
  · exact (hflr_ne (by rw [hfl, hfr])).elim
  · exact Or.inl ⟨hfl, hfr⟩
  · exact Or.inr ⟨hfl, hfr⟩
  · exact (hflr_ne (by rw [hfl, hfr])).elim

lemma originalInternalEdgeIndex_edge01At {m : ℕ}
    {f : Fin (m + 2) → Fin (m + 2)} {p : Fin (m + 2)}
    (hf : seqGood (m + 2) f) (hp : f p = 0)
    (hp0 : p ≠ 0) (hplast : p ≠ Fin.last (m + 1)) :
    seqEdge01At (m + 1) f (originalInternalEdgeIndex m f p hp0 hplast) := by
  classical
  let l : Fin (m + 2) := internalLeft m p hp0
  let r : Fin (m + 2) := internalRight m p hplast
  have hpval : (f p).1 = 0 := by rw [hp]; rfl
  have hneigh := internal_neighbors_one_two hf hp hp0 hplast
  dsimp [originalInternalEdgeIndex]
  by_cases hl : (f (internalLeft m p hp0)).1 = 1
  · rw [if_pos hl]
    right
    constructor
    · change (f (((⟨p.1 - 1, by
          have hp_pos : p.1 ≠ 0 := by
            intro h
            exact hp0 (Fin.ext h)
          omega⟩ : Fin (m + 1)).castSucc : Fin (m + 2)))).1 = 1
      have hcast : ((⟨p.1 - 1, by
          have hp_pos : p.1 ≠ 0 := by
            intro h
            exact hp0 (Fin.ext h)
          omega⟩ : Fin (m + 1)).castSucc : Fin (m + 2)) =
          internalLeft m p hp0 := by
        ext
        rfl
      rw [hcast]
      exact hl
    · change (f ((⟨p.1 - 1, by
          have hp_pos : p.1 ≠ 0 := by
            intro h
            exact hp0 (Fin.ext h)
          omega⟩ : Fin (m + 1)).succ)).1 = 0
      have hsucc : (⟨p.1 - 1, by
          have hp_pos : p.1 ≠ 0 := by
            intro h
            exact hp0 (Fin.ext h)
          omega⟩ : Fin (m + 1)).succ = p := by
        ext
        simp
        have hp_pos : p.1 ≠ 0 := by
          intro h
          exact hp0 (Fin.ext h)
        omega
      rw [hsucc]
      exact hpval
  · rw [if_neg hl]
    left
    constructor
    · change (f (((⟨p.1, by
          have hp_last : p.1 ≠ m + 1 := by
            intro h
            apply hplast
            apply Fin.ext
            simpa using h
          have hp_lt := p.2
          omega⟩ : Fin (m + 1)).castSucc : Fin (m + 2)))).1 = 0
      have hcast : ((⟨p.1, by
          have hp_last : p.1 ≠ m + 1 := by
            intro h
            apply hplast
            apply Fin.ext
            simpa using h
          have hp_lt := p.2
          omega⟩ : Fin (m + 1)).castSucc : Fin (m + 2)) = p := by
        ext
        rfl
      rw [hcast]
      exact hpval
    · rcases hneigh with hneigh | hneigh
      · exact (hl hneigh.1).elim
      · change (f ((⟨p.1, by
            have hp_last : p.1 ≠ m + 1 := by
              intro h
              apply hplast
              apply Fin.ext
              simpa using h
            have hp_lt := p.2
            omega⟩ : Fin (m + 1)).succ)).1 = 1
        have hsucc : (⟨p.1, by
            have hp_last : p.1 ≠ m + 1 := by
              intro h
              apply hplast
              apply Fin.ext
              simpa using h
            have hp_lt := p.2
            omega⟩ : Fin (m + 1)).succ = internalRight m p hplast := by
          ext
          rfl
        rw [hsucc]
        exact hneigh.2

lemma edge01At_eq_originalInternalEdgeIndex {m : ℕ}
    {f : Fin (m + 2) → Fin (m + 2)} {p : Fin (m + 2)} {j : Fin (m + 1)}
    (hf : seqGood (m + 2) f) (hp : f p = 0)
    (hp0 : p ≠ 0) (hplast : p ≠ Fin.last (m + 1))
    (hj : seqEdge01At (m + 1) f j) :
    j = originalInternalEdgeIndex m f p hp0 hplast := by
  classical
  let l : Fin (m + 2) := internalLeft m p hp0
  let r : Fin (m + 2) := internalRight m p hplast
  have hpval : (f p).1 = 0 := by rw [hp]; rfl
  have hl_cast : ((⟨p.1 - 1, by
      have hp_pos : p.1 ≠ 0 := by
        intro h
        exact hp0 (Fin.ext h)
      omega⟩ : Fin (m + 1)).castSucc : Fin (m + 2)) = l := by
    ext
    rfl
  have hl_succ : (⟨p.1 - 1, by
      have hp_pos : p.1 ≠ 0 := by
        intro h
        exact hp0 (Fin.ext h)
      omega⟩ : Fin (m + 1)).succ = p := by
    ext
    simp
    have hp_pos : p.1 ≠ 0 := by
      intro h
      exact hp0 (Fin.ext h)
    omega
  have hr_cast : ((⟨p.1, by
      have hp_last : p.1 ≠ m + 1 := by
        intro h
        apply hplast
        apply Fin.ext
        simpa using h
      have hp_lt := p.2
      omega⟩ : Fin (m + 1)).castSucc : Fin (m + 2)) = p := by
    ext
    rfl
  have hr_succ : (⟨p.1, by
      have hp_last : p.1 ≠ m + 1 := by
        intro h
        apply hplast
        apply Fin.ext
        simpa using h
      have hp_lt := p.2
      omega⟩ : Fin (m + 1)).succ = r := by
    ext
    rfl
  rcases hj with hj | hj
  · have hjp : j.castSucc = p := by
      apply hf.1.1
      ext
      rw [hj.1, hpval]
    have hjval : j.1 = p.1 := by
      have hv := congrArg (fun z : Fin (m + 2) => z.1) hjp
      simpa using hv
    have hjsuccr : j.succ = r := by
      ext
      dsimp [r, internalRight]
      simp [hjval]
    have hlnot : (f l).1 ≠ 1 := by
      intro hfl
      have hsame : f l = f j.succ := by
        ext
        rw [hfl, hj.2]
      have hl_eq : l = j.succ := hf.1.1 hsame
      have hv := congrArg (fun z : Fin (m + 2) => z.1) hl_eq
      dsimp [l, internalLeft] at hv
      simp [hjval] at hv
    dsimp [originalInternalEdgeIndex]
    rw [if_neg hlnot]
    apply Fin.ext
    simp [hjval]
  · have hjp : j.succ = p := by
      apply hf.1.1
      ext
      rw [hj.2, hpval]
    have hjval : j.1 + 1 = p.1 := by
      have hv := congrArg (fun z : Fin (m + 2) => z.1) hjp
      simpa using hv
    have hleft : (f l).1 = 1 := by
      have hcastl : j.castSucc = l := by
        apply Fin.ext
        change j.1 = p.1 - 1
        omega
      rw [← hcastl]
      exact hj.1
    dsimp [originalInternalEdgeIndex]
    rw [if_pos hleft]
    apply Fin.ext
    change j.1 = p.1 - 1
    omega

noncomputable def edgeInternalZeroMarkedEquivAllInternal (m : ℕ) :
    SeqEdgeInternalZeroMarked m ≃ SeqAllInternalZero m where
  toFun x := ⟨⟨x.1.1.1, x.1.2.1⟩, x.2⟩
  invFun y := by
    classical
    let f : Fin (m + 2) → Fin (m + 2) := y.1.1
    have hf : seqGood (m + 2) f := y.1.2
    let p : Fin (m + 2) := zeroPos m f hf.1
    have hp : f p = 0 := zeroPos_spec m f hf.1
    have hp0 : p ≠ 0 := by
      intro h
      have h0 : (f (0 : Fin (m + 2))).1 = 0 := by
        rw [← h, hp]
        rfl
      exact y.2.1 h0
    have hplast : p ≠ Fin.last (m + 1) := by
      intro h
      have hlast : (f (Fin.last (m + 1))).1 = 0 := by
        rw [← h, hp]
        rfl
      exact y.2.2 hlast
    refine ⟨⟨⟨f, originalInternalEdgeIndex m f p hp0 hplast⟩, hf,
      originalInternalEdgeIndex_edge01At hf hp hp0 hplast⟩, y.2⟩
  left_inv x := by
    classical
    rcases x with ⟨⟨⟨f, j⟩, hx⟩, hzero⟩
    dsimp
    let p : Fin (m + 2) := zeroPos m f hx.1.1
    have hp : f p = 0 := zeroPos_spec m f hx.1.1
    have hp0 : p ≠ 0 := by
      intro h
      have h0 : (f (0 : Fin (m + 2))).1 = 0 := by
        rw [← h, hp]
        rfl
      exact hzero.1 h0
    have hplast : p ≠ Fin.last (m + 1) := by
      intro h
      have hlast : (f (Fin.last (m + 1))).1 = 0 := by
        rw [← h, hp]
        rfl
      exact hzero.2 hlast
    have hj := edge01At_eq_originalInternalEdgeIndex (m := m) hx.1 hp hp0 hplast hx.2
    apply Subtype.ext
    apply Subtype.ext
    apply Sigma.ext
    · rfl
    · exact heq_of_eq hj.symm
  right_inv y := by
    rfl

noncomputable def edgeInternalZeroMarkedEquiv (m : ℕ) :
    SeqEdgeInternalZeroMarked m ≃ SeqEdge01Marked m :=
  (edgeInternalZeroMarkedEquivAllInternal m).trans (internalZeroEquivEdge m)

noncomputable def seqEdgeMarkedSplitEquiv (m : ℕ) :
    SeqEdge01Marked (m + 1) ≃
      (SeqEdgeStartZero m ⊕ (SeqEdgeEndZero m ⊕ SeqEdgeInternalZeroMarked m)) where
  toFun x := by
    classical
    by_cases h0 : (x.1.1 (0 : Fin (m + 2))).1 = 0
    · exact Sum.inl ⟨x, h0⟩
    · by_cases hl : (x.1.1 (Fin.last (m + 1))).1 = 0
      · exact Sum.inr (Sum.inl ⟨x, hl⟩)
      · exact Sum.inr (Sum.inr ⟨x, h0, hl⟩)
  invFun y := by
    exact match y with
      | Sum.inl x => x.1
      | Sum.inr (Sum.inl x) => x.1
      | Sum.inr (Sum.inr x) => x.1
  left_inv x := by
    classical
    dsimp
    by_cases h0 : (x.1.1 (0 : Fin (m + 2))).1 = 0
    · simp [h0]
    · by_cases hl : (x.1.1 (Fin.last (m + 1))).1 = 0 <;> simp [h0, hl]
  right_inv y := by
    classical
    cases y with
    | inl y =>
        dsimp
        simp [y.2]
    | inr yz =>
        cases yz with
        | inl y =>
            dsimp
            have hnot0 : ¬(y.1.1.1 (0 : Fin (m + 2))).1 = 0 := by
              intro h0
              have hsame :
                  y.1.1.1 (0 : Fin (m + 2)) =
                    y.1.1.1 (Fin.last (m + 1)) := by
                ext
                rw [h0, y.2]
              have hidx := y.1.2.1.1.1 hsame
              have hv := congrArg (fun z : Fin (m + 2) => z.1) hidx
              simp at hv
            simp [hnot0, y.2]
        | inr y =>
            dsimp
            simp [y.2.1, y.2.2]

lemma seqEdge01Marked_card_recurrence (m : ℕ) :
    Nat.card (SeqEdge01Marked (m + 1)) =
      Nat.card (SeqEdge01Marked m) + 2 * Nat.card (SeqStartZero (m + 1)) := by
  classical
  have hsplit := Nat.card_congr (seqEdgeMarkedSplitEquiv m)
  have hstart : Nat.card (SeqEdgeStartZero m) = Nat.card (SeqStartZero (m + 1)) :=
    Nat.card_congr (edgeStartZeroEquiv m)
  have hend : Nat.card (SeqEdgeEndZero m) = Nat.card (SeqStartZero (m + 1)) :=
    Nat.card_congr (edgeEndZeroEquiv m)
  have hint : Nat.card (SeqEdgeInternalZeroMarked m) = Nat.card (SeqEdge01Marked m) :=
    Nat.card_congr (edgeInternalZeroMarkedEquiv m)
  rw [Nat.card_sum, Nat.card_sum, hstart, hend, hint] at hsplit
  omega

noncomputable def goodCount (n : ℕ) : ℕ := by
  classical
  exact Fintype.card {e : Equiv.Perm (Fin n) // good n e}

lemma goodCount_eq_seqGoodCount (n : ℕ) :
    goodCount n = seqGoodCount n := by
  classical
  rw [goodCount, seqGoodCount]
  exact Fintype.card_congr (permSeqEquiv n)

lemma original_ncard_eq_goodCount (n : ℕ) :
    {pi : Finset.Icc 1 n → Finset.Icc 1 n | originalGood n pi}.ncard = goodCount n := by
  classical
  rw [← Nat.card_coe_set_eq]
  rw [goodCount, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (originalFinEquiv n)

def starts (n k : ℕ) (e : Equiv.Perm (Fin n)) : Prop :=
  ∃ h : 0 < n, (e ⟨0, h⟩).1 = k

noncomputable def startCount (n k : ℕ) : ℕ := by
  classical
  exact Fintype.card
    {e : Equiv.Perm (Fin n) // good n e ∧ starts n k e}

def edge01At (n : ℕ) (e : Equiv.Perm (Fin (n + 1))) (i : Fin n) : Prop :=
  ((e i.castSucc).1 = 0 ∧ (e i.succ).1 = 1) ∨
    ((e i.castSucc).1 = 1 ∧ (e i.succ).1 = 0)

noncomputable def edge01Count (n : ℕ) : ℕ := by
  classical
  exact Fintype.card
    {x : (e : Equiv.Perm (Fin (n + 1))) × Fin n // good (n + 1) x.1 ∧ edge01At n x.1 x.2}

def aSeq : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | n + 3 => aSeq (n + 2) + aSeq n + 1

def rSeq : ℕ → ℕ
  | 0 => 0
  | n + 1 => rSeq n + 2 * aSeq n

def cSeq : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 => rSeq (n + 1) + 2 * aSeq (n + 2)

lemma seqStartZero_card_eq_aSeq (n : ℕ) :
    Nat.card (SeqStartZero n) = aSeq n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      cases n with
      | zero =>
          simpa [aSeq] using seqStartZero_card_zero
      | succ n =>
          cases n with
          | zero =>
              simpa [aSeq] using seqStartZero_card_one
          | succ n =>
              cases n with
              | zero =>
                  simpa [aSeq] using seqStartZero_card_two
              | succ n =>
                  cases n with
                  | zero =>
                      simpa [aSeq] using seqStartZero_card_three
                  | succ m =>
                      rw [seqStartZero_card_recurrence m]
                      rw [ih (m + 3) (by omega), ih (m + 1) (by omega)]
                      rfl

lemma seqStartCount_zero_eq_aSeq (n : ℕ) :
    seqStartCount n 0 = aSeq n := by
  classical
  rw [seqStartCount, ← Nat.card_eq_fintype_card]
  exact seqStartZero_card_eq_aSeq n

lemma seqEdge01Marked_card_zero :
    Nat.card (SeqEdge01Marked 0) = 0 := by
  classical
  rw [Nat.card_eq_zero]
  left
  refine ⟨?_⟩
  intro x
  exact x.1.2.elim0

lemma seqEdge01Marked_card_eq_rSeq_succ (n : ℕ) :
    Nat.card (SeqEdge01Marked n) = rSeq (n + 1) := by
  induction n with
  | zero =>
      simpa [rSeq, aSeq] using seqEdge01Marked_card_zero
  | succ n ih =>
      rw [seqEdge01Marked_card_recurrence n, ih, seqStartZero_card_eq_aSeq]
      rfl

lemma seqAll_card_eq_cSeq_add_two (m : ℕ) :
    Nat.card (SeqAll (m + 2)) = cSeq (m + 2) := by
  rw [seqAll_card_recurrence m, seqStartZero_card_eq_aSeq,
    seqEdge01Marked_card_eq_rSeq_succ]
  rw [show cSeq (m + 2) = rSeq (m + 1) + 2 * aSeq (m + 2) by rfl]
  omega

lemma seqGoodCount_eq_cSeq_add_two (m : ℕ) :
    seqGoodCount (m + 2) = cSeq (m + 2) := by
  classical
  rw [seqGoodCount, ← Nat.card_eq_fintype_card]
  exact seqAll_card_eq_cSeq_add_two m

lemma goodCount_eq_cSeq_add_two (m : ℕ) :
    goodCount (m + 2) = cSeq (m + 2) := by
  rw [goodCount_eq_seqGoodCount, seqGoodCount_eq_cSeq_add_two]

lemma original_ncard_eq_cSeq_add_two (m : ℕ) :
    {pi : Finset.Icc 1 (m + 2) → Finset.Icc 1 (m + 2) | originalGood (m + 2) pi}.ncard =
      cSeq (m + 2) := by
  rw [original_ncard_eq_goodCount, goodCount_eq_cSeq_add_two]

lemma cSeq_target_aux (n : ℕ) :
    (cSeq (n + 7) : ℤ) - cSeq (n + 6) - cSeq (n + 5) + cSeq (n + 2) = 4 := by
  rw [show cSeq (n + 7) = rSeq (n + 6) + 2 * aSeq (n + 7) by rfl]
  rw [show cSeq (n + 6) = rSeq (n + 5) + 2 * aSeq (n + 6) by rfl]
  rw [show cSeq (n + 5) = rSeq (n + 4) + 2 * aSeq (n + 5) by rfl]
  rw [show cSeq (n + 2) = rSeq (n + 1) + 2 * aSeq (n + 2) by rfl]
  rw [show rSeq (n + 6) = rSeq (n + 5) + 2 * aSeq (n + 5) by rfl]
  rw [show rSeq (n + 5) = rSeq (n + 4) + 2 * aSeq (n + 4) by rfl]
  rw [show rSeq (n + 4) = rSeq (n + 3) + 2 * aSeq (n + 3) by rfl]
  rw [show rSeq (n + 3) = rSeq (n + 2) + 2 * aSeq (n + 2) by rfl]
  rw [show rSeq (n + 2) = rSeq (n + 1) + 2 * aSeq (n + 1) by rfl]
  rw [show aSeq (n + 7) = aSeq (n + 6) + aSeq (n + 4) + 1 by rfl]
  rw [show aSeq (n + 6) = aSeq (n + 5) + aSeq (n + 3) + 1 by rfl]
  rw [show aSeq (n + 5) = aSeq (n + 4) + aSeq (n + 2) + 1 by rfl]
  rw [show aSeq (n + 4) = aSeq (n + 3) + aSeq (n + 1) + 1 by rfl]
  rw [show aSeq (n + 3) = aSeq (n + 2) + aSeq n + 1 by rfl]
  omega

end Putnam2015B5

-- 4
/--
Let $P_n$ be the number of permutations $\pi$ of $\{1,2,\dots,n\}$ such that
\[
|i-j| = 1 \mbox{ implies } |\pi(i) -\pi(j)| \leq 2
\]
for all $i,j$ in $\{1,2,\dots,n\}$. Show that for $n \geq 2$, the quantity
\[
P_{n+5} - P_{n+4} - P_{n+3} + P_n
\]
does not depend on $n$, and find its value.
-/
theorem putnam_2015_b5
(P : ℕ → ℕ)
(hP : P = fun n ↦ {pi : Finset.Icc 1 n → Finset.Icc 1 n | Bijective pi ∧ ∀ i j : Finset.Icc 1 n, Nat.dist i j = 1 → Nat.dist (pi i) (pi j) ≤ 2}.ncard)
: (∀ n : ℕ, n ≥ 2 →
    (P (n + 5) : ℤ) - (P (n + 4) : ℤ) - (P (n + 3) : ℤ) + (P n : ℤ) = ((4) : ℕ )) := by
  intro n hn
  have hPcSeq : ∀ m : ℕ, P (m + 2) = Putnam2015B5.cSeq (m + 2) := by
    intro m
    rw [hP]
    change
      {pi : Finset.Icc 1 (m + 2) → Finset.Icc 1 (m + 2) |
        Putnam2015B5.originalGood (m + 2) pi}.ncard =
          Putnam2015B5.cSeq (m + 2)
    exact Putnam2015B5.original_ncard_eq_cSeq_add_two m
  have hnrepr : n = (n - 2) + 2 := by omega
  have htarget := Putnam2015B5.cSeq_target_aux (n - 2)
  have h7 : n - 2 + 7 = n + 5 := by omega
  have h6 : n - 2 + 6 = n + 4 := by omega
  have h5 : n - 2 + 5 = n + 3 := by omega
  have h2 : n - 2 + 2 = n := by omega
  rw [hPcSeq (n + 3), hPcSeq (n + 2), hPcSeq (n + 1)]
  rw [hnrepr, hPcSeq (n - 2)]
  simpa [h7, h6, h5, h2] using htarget
