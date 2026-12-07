import Mathlib

open Polynomial

noncomputable def putnamR : ℕ → ℕ → ℚ[X]
  | 0, _ => 1
  | a + 1, b =>
      C ((a + 1 : ℕ) : ℚ) * putnamR a b +
        C ((Nat.choose (a + b + 1) (a + 1) : ℚ)) * ascPochhammer ℚ (a + 1)

noncomputable def putnamK (a b : ℕ) : ℚ :=
  ((a + 1 : ℕ) : ℚ) * (Nat.choose (a + b + 1) (a + 1) : ℚ)

noncomputable def putnamPolyAux (a b : ℕ) : ℚ[X] :=
  C ((Nat.factorial (a + b + 1) : ℚ)⁻¹) * (ascPochhammer ℚ (b + 1) * putnamR a b)

lemma putnam_coeff_linear (r j : ℕ) : 0 ≤ ((X + (r : ℚ[X])).coeff j) := by
  by_cases h1 : j = 1
  · subst j
    simp
  · by_cases h0 : j = 0
    · subst j
      simp
    · have hj1 : (1 : ℕ) ≠ j := by omega
      simp [Polynomial.coeff_add, Polynomial.coeff_X, hj1, h0]

lemma putnam_coeff_asc (r i : ℕ) : 0 ≤ (ascPochhammer ℚ r).coeff i := by
  induction r generalizing i with
  | zero =>
      by_cases hi : i = 0
      · subst i
        simp [ascPochhammer_zero]
      · simp [ascPochhammer_zero, Polynomial.coeff_one, hi]
  | succ r ih =>
      rw [ascPochhammer_succ_right, Polynomial.coeff_mul]
      exact Finset.sum_nonneg (by
        intro x hx
        exact mul_nonneg (ih x.1) (putnam_coeff_linear r x.2))

lemma putnam_coeff_mul_nonneg {p q : ℚ[X]} (hp : ∀ i, 0 ≤ p.coeff i)
    (hq : ∀ i, 0 ≤ q.coeff i) (i : ℕ) : 0 ≤ (p * q).coeff i := by
  rw [Polynomial.coeff_mul]
  exact Finset.sum_nonneg (by
    intro x hx
    exact mul_nonneg (hp x.1) (hq x.2))

lemma putnam_coeff_C_mul_nonneg {c : ℚ} {p : ℚ[X]} (hc : 0 ≤ c)
    (hp : ∀ i, 0 ≤ p.coeff i) (i : ℕ) : 0 ≤ (C c * p).coeff i := by
  rw [Polynomial.coeff_C_mul]
  exact mul_nonneg hc (hp i)

lemma putnamR_coeff_nonneg (a b i : ℕ) : 0 ≤ (putnamR a b).coeff i := by
  induction a generalizing i with
  | zero =>
      by_cases hi : i = 0
      · subst i
        simp [putnamR]
      · simp [putnamR, Polynomial.coeff_one, hi]
  | succ a ih =>
      simp only [putnamR, Polynomial.coeff_add]
      exact add_nonneg
        (putnam_coeff_C_mul_nonneg (by positivity) ih i)
        (putnam_coeff_C_mul_nonneg (by positivity) (putnam_coeff_asc (a + 1)) i)

lemma putnamPolyAux_coeff_nonneg (a b i : ℕ) : 0 ≤ (putnamPolyAux a b).coeff i := by
  unfold putnamPolyAux
  apply putnam_coeff_C_mul_nonneg
  · exact inv_nonneg.mpr (by positivity)
  · intro j
    exact putnam_coeff_mul_nonneg (putnam_coeff_asc (b + 1)) (putnamR_coeff_nonneg a b) j

lemma eval_asc_sub_one_succ (a : ℕ) (x : ℚ) :
    (ascPochhammer ℚ (a + 1)).eval (x - 1) =
      (x - 1) * (ascPochhammer ℚ a).eval x := by
  rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  ring_nf

lemma eval_asc_succ (a : ℕ) (x : ℚ) :
    (ascPochhammer ℚ (a + 1)).eval x =
      (ascPochhammer ℚ a).eval x * (x + a) := by
  rw [ascPochhammer_succ_right, Polynomial.eval_mul]
  simp only [Polynomial.eval_add, Polynomial.eval_X]
  norm_num

lemma putnamK_succ (a b : ℕ) :
    putnamK (a + 1) b =
      ((a + b + 2 : ℕ) : ℚ) * (Nat.choose (a + b + 1) (a + 1) : ℚ) := by
  unfold putnamK
  have h : (a + b + 2) * Nat.choose (a + b + 1) (a + 1) =
      Nat.choose (a + b + 2) (a + 2) * (a + 2) := by
    simpa [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      Nat.add_one_mul_choose_eq (a + b + 1) (a + 1)
  have hq : (((a + b + 2) * Nat.choose (a + b + 1) (a + 1) : ℕ) : ℚ) =
      ((Nat.choose (a + b + 2) (a + 2) * (a + 2) : ℕ) : ℚ) := by
    exact_mod_cast h
  simpa [Nat.cast_mul, show a + 1 + b + 1 = a + b + 2 by omega,
    show a + 1 + 1 = a + 2 by omega, mul_comm] using hq.symm

lemma putnamR_eval_sub (a b : ℕ) (x : ℚ) :
    (x + b) * (putnamR a b).eval x - (x - 1) * (putnamR a b).eval (x - 1) =
      putnamK a b * (ascPochhammer ℚ a).eval x := by
  induction a with
  | zero => simp [putnamR, putnamK]
  | succ a ih =>
      simp only [putnamR, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      rw [eval_asc_succ, eval_asc_sub_one_succ, putnamK_succ]
      unfold putnamK at ih
      simp only [Nat.cast_add, Nat.cast_one] at ih ⊢
      linear_combination ((a + 1 : ℚ) * ih)

lemma putnamK_factorial (a b : ℕ) :
    ((Nat.factorial (a + b + 1) : ℚ)⁻¹) * putnamK a b =
      ((Nat.factorial a : ℚ)⁻¹) * ((Nat.factorial b : ℚ)⁻¹) := by
  have hle : a + 1 ≤ a + b + 1 := by omega
  have hnat := Nat.choose_mul_factorial_mul_factorial (n := a + b + 1) (k := a + 1) hle
  have hsub : a + b + 1 - (a + 1) = b := by omega
  rw [hsub] at hnat
  have hfac : (a + 1).factorial = (a + 1) * a.factorial := by rw [Nat.factorial_succ]
  rw [hfac] at hnat
  have hq : ((Nat.choose (a + b + 1) (a + 1) * ((a + 1) * a.factorial) *
      b.factorial : ℕ) : ℚ) = (Nat.factorial (a + b + 1) : ℚ) := by
    exact_mod_cast hnat
  unfold putnamK
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul] at hq
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (a + b + 1))]
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, mul_assoc, mul_comm, mul_left_comm]
    using hq

lemma putnamPolyAux_eval_sub (a b : ℕ) (x : ℚ) :
    (putnamPolyAux a b).eval x - (putnamPolyAux a b).eval (x - 1) =
      (((Nat.factorial a : ℚ)⁻¹) * (ascPochhammer ℚ a).eval x) *
        (((Nat.factorial b : ℚ)⁻¹) * (ascPochhammer ℚ b).eval x) := by
  unfold putnamPolyAux
  simp only [Polynomial.eval_mul, Polynomial.eval_C]
  rw [eval_asc_succ, eval_asc_sub_one_succ]
  calc
    (↑(a + b + 1).factorial)⁻¹ *
          ((ascPochhammer ℚ b).eval x * (x + ↑b) * (putnamR a b).eval x) -
        (↑(a + b + 1).factorial)⁻¹ *
          ((x - 1) * (ascPochhammer ℚ b).eval x * (putnamR a b).eval (x - 1))
        = (↑(a + b + 1).factorial)⁻¹ * (ascPochhammer ℚ b).eval x *
          ((x + ↑b) * (putnamR a b).eval x -
            (x - 1) * (putnamR a b).eval (x - 1)) := by ring
    _ = (↑(a + b + 1).factorial)⁻¹ * (ascPochhammer ℚ b).eval x *
          (putnamK a b * (ascPochhammer ℚ a).eval x) := by rw [putnamR_eval_sub]
    _ = (((Nat.factorial a : ℚ)⁻¹) * (ascPochhammer ℚ a).eval x) *
        (((Nat.factorial b : ℚ)⁻¹) * (ascPochhammer ℚ b).eval x) := by
          rw [show (↑(a + b + 1).factorial)⁻¹ * (ascPochhammer ℚ b).eval x *
              (putnamK a b * (ascPochhammer ℚ a).eval x) =
              (((↑(a + b + 1).factorial)⁻¹ * putnamK a b) *
                (ascPochhammer ℚ a).eval x) * (ascPochhammer ℚ b).eval x by ring]
          rw [putnamK_factorial]
          ring

lemma inv_factorial_mul_eval_asc_eq_choose (a n : ℕ) :
    ((Nat.factorial a : ℚ)⁻¹) * (ascPochhammer ℚ a).eval ((n + 1 : ℕ) : ℚ) =
      (Nat.choose (n + a) a : ℚ) := by
  have hnat : (n + 1).ascFactorial a = a.factorial * Nat.choose (n + a) a := by
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      Nat.ascFactorial_eq_factorial_mul_choose n a
  have hq : (↑((n + 1).ascFactorial a) : ℚ) =
      (a.factorial : ℚ) * (Nat.choose (n + a) a : ℚ) := by
    exact_mod_cast hnat
  rw [ascPochhammer_nat_eq_natCast_ascFactorial]
  rw [hq]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)]

lemma putnamPolyAux_eval_succ_sub (a b n : ℕ) :
    (putnamPolyAux a b).eval ((n + 1 : ℕ) : ℚ) - (putnamPolyAux a b).eval (n : ℚ) =
      ((Nat.choose (n + a) a * Nat.choose (n + b) b : ℕ) : ℚ) := by
  have h := putnamPolyAux_eval_sub a b ((n + 1 : ℕ) : ℚ)
  norm_num at h
  have ha := inv_factorial_mul_eval_asc_eq_choose a n
  have hb := inv_factorial_mul_eval_asc_eq_choose b n
  norm_num at ha hb
  rw [ha, hb] at h
  rw [Nat.cast_mul]
  simpa [mul_comm, mul_left_comm, mul_assoc] using h

lemma putnamPolyAux_eval_eq_sum (a b n : ℕ) :
    (putnamPolyAux a b).eval (n : ℚ) =
      ∑ t ∈ Finset.range n, ((Nat.choose (t + a) a * Nat.choose (t + b) b : ℕ) : ℚ) := by
  induction n with
  | zero =>
      unfold putnamPolyAux
      simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ← ih]
      have h := putnamPolyAux_eval_succ_sub a b n
      norm_num at h ⊢
      linarith

noncomputable def monoFinEquivSym (q z : ℕ) :
    {u : Fin q → Fin z // Monotone u} ≃ Sym (Fin z) q where
  toFun u := Sym.mk (List.ofFn u.1 : Multiset (Fin z)) (by
    rw [Multiset.coe_card, List.length_ofFn])
  invFun s := by
    let l := (s : Multiset (Fin z)).sort (· ≤ ·)
    have hlen : l.length = q := by
      rw [Multiset.length_sort, Sym.card_coe]
    refine ⟨fun i : Fin q => l.get ⟨i.1, by simpa [hlen] using i.2⟩, ?_⟩
    have hsorted : l.SortedLE :=
      List.sortedLE_iff_pairwise.mpr (Multiset.pairwise_sort (s : Multiset (Fin z)) (· ≤ ·))
    intro i j hij
    exact hsorted.monotone_get
      (show (⟨i.1, by simpa [hlen] using i.2⟩ : Fin l.length) ≤
          ⟨j.1, by simpa [hlen] using j.2⟩ by
        simpa using hij)
  left_inv u := by
    apply Subtype.ext
    let l := ((List.ofFn u.1 : Multiset (Fin z))).sort (· ≤ ·)
    have hsort : l.SortedLE :=
      List.sortedLE_iff_pairwise.mpr
        (Multiset.pairwise_sort (List.ofFn u.1 : Multiset (Fin z)) (· ≤ ·))
    have hu_sorted : (List.ofFn u.1).SortedLE := by
      simpa using (List.sortedLE_ofFn_iff.mpr u.2)
    have hperm : l.Perm (List.ofFn u.1) := by
      exact Multiset.coe_eq_coe.mp (Multiset.sort_eq (List.ofFn u.1 : Multiset (Fin z)) (· ≤ ·))
    have hl : l = List.ofFn u.1 := hperm.eq_of_sortedLE hsort hu_sorted
    have hmerge : (List.ofFn u.1).mergeSort (fun x1 x2 => decide (x1 ≤ x2)) =
        List.ofFn u.1 := by
      simpa [l, Multiset.coe_sort] using hl
    funext i
    simp [Sym.coe_mk, hmerge]
  right_inv s := by
    apply Sym.ext
    let l := (s : Multiset (Fin z)).sort (· ≤ ·)
    have hlen : l.length = q := by rw [Multiset.length_sort, Sym.card_coe]
    change (List.ofFn (fun i : Fin q => l.get ⟨i.1, by simpa [hlen] using i.2⟩) :
        Multiset (Fin z)) = ↑s
    have hof : List.ofFn (fun i : Fin q => l.get ⟨i.1, by simpa [hlen] using i.2⟩) = l := by
      have h := List.ofFn_congr hlen l.get
      rw [List.ofFn_get] at h
      simpa using h.symm
    rw [hof]
    exact Multiset.sort_eq (s : Multiset (Fin z)) (· ≤ ·)

noncomputable def qualSeqEquivMonoFinSucc (q z : ℕ) :
    {w : Fin (q + 1) → ℕ // Monotone w ∧ 1 ≤ w 0 ∧ w (-1 : Fin (q + 1)) ≤ z} ≃
      {u : Fin (q + 1) → Fin z // Monotone u} where
  toFun w := by
    refine ⟨fun i => ⟨w.1 i - 1, ?_⟩, ?_⟩
    · have hlast_eq : (Fin.last q : Fin (q + 1)) = (-1 : Fin (q + 1)) := by
        ext
        simp [Fin.coe_neg_one]
      have hlast : w.1 (Fin.last q) ≤ z := by simpa [hlast_eq] using w.2.2.2
      have hle : w.1 i ≤ z := le_trans (w.2.1 (Fin.le_last i)) hlast
      have hpos : 1 ≤ w.1 i := le_trans w.2.2.1 (w.2.1 (Fin.zero_le i))
      omega
    · intro i j hij
      apply (Fin.le_iff_val_le_val).2
      change w.1 i - 1 ≤ w.1 j - 1
      have hw := w.2.1 hij
      have hposi : 1 ≤ w.1 i := le_trans w.2.2.1 (w.2.1 (Fin.zero_le i))
      have hposj : 1 ≤ w.1 j := le_trans w.2.2.1 (w.2.1 (Fin.zero_le j))
      omega
  invFun u := by
    refine ⟨fun i => (u.1 i).1 + 1, ?_⟩
    constructor
    · intro i j hij
      have hu := u.2 hij
      exact Nat.succ_le_succ (Fin.le_iff_val_le_val.mp hu)
    constructor
    · simp
    · have hlt : ((u.1 (-1 : Fin (q + 1))) : ℕ) < z := (u.1 _).2
      change (u.1 (-1 : Fin (q + 1))).1 + 1 ≤ z
      omega
  left_inv w := by
    apply Subtype.ext
    funext i
    change (w.1 i - 1) + 1 = w.1 i
    have hpos : 1 ≤ w.1 i := le_trans w.2.2.1 (w.2.1 (Fin.zero_le i))
    omega
  right_inv u := by
    apply Subtype.ext
    funext i
    apply Fin.ext
    simp

noncomputable def qualSeqEquivConcrete
    (IsQualifyingSeq : {q : ℕ} → (Fin q → ℕ) → ℕ → Prop)
    (IsQualifyingSeq_def : ∀ q w z, ∀ [NeZero q],
      IsQualifyingSeq w z ↔ Monotone w ∧ 1 ≤ w 0 ∧ w (-1 : Fin q) ≤ z)
    (q z : ℕ) [NeZero q] :
    {w : Fin q → ℕ // IsQualifyingSeq w z} ≃
      {w : Fin q → ℕ // Monotone w ∧ 1 ≤ w 0 ∧ w (-1 : Fin q) ≤ z} where
  toFun w := ⟨w.1, (IsQualifyingSeq_def q w.1 z).1 w.2⟩
  invFun w := ⟨w.1, (IsQualifyingSeq_def q w.1 z).2 w.2⟩
  left_inv w := by simp
  right_inv w := by simp

noncomputable def qualSeqEquivSym
    (IsQualifyingSeq : {q : ℕ} → (Fin q → ℕ) → ℕ → Prop)
    (IsQualifyingSeq_def : ∀ q w z, ∀ [NeZero q],
      IsQualifyingSeq w z ↔ Monotone w ∧ 1 ≤ w 0 ∧ w (-1 : Fin q) ≤ z)
    (q z : ℕ) [NeZero q] :
    {w : Fin q → ℕ // IsQualifyingSeq w z} ≃ Sym (Fin z) q := by
  cases q with
  | zero => exact False.elim ((NeZero.ne (0 : ℕ)) rfl)
  | succ q =>
      exact (qualSeqEquivConcrete IsQualifyingSeq IsQualifyingSeq_def (q + 1) z).trans
        ((qualSeqEquivMonoFinSucc q z).trans (monoFinEquivSym (q + 1) z))

lemma qualSeq_nat_card
    (IsQualifyingSeq : {q : ℕ} → (Fin q → ℕ) → ℕ → Prop)
    (IsQualifyingSeq_def : ∀ q w z, ∀ [NeZero q],
      IsQualifyingSeq w z ↔ Monotone w ∧ 1 ≤ w 0 ∧ w (-1 : Fin q) ≤ z)
    (q z : ℕ) [NeZero q] :
    Nat.card {w : Fin q → ℕ // IsQualifyingSeq w z} = Nat.choose (z + q - 1) q := by
  rw [Nat.card_congr (qualSeqEquivSym IsQualifyingSeq IsQualifyingSeq_def q z)]
  rw [Nat.card_eq_fintype_card]
  simpa [Fintype.card_fin] using (Sym.card_sym_eq_choose (α := Fin z) q)

noncomputable def tripleEquivSigma
    (IsQualifyingSeq : {q : ℕ} → (Fin q → ℕ) → ℕ → Prop)
    (IsQualifyingSeq_def : ∀ q w z, ∀ [NeZero q],
      IsQualifyingSeq w z ↔ Monotone w ∧ 1 ≤ w 0 ∧ w (-1 : Fin q) ≤ z)
    (k m n : ℕ) [NeZero k] [NeZero m] :
    ({p : (Fin k → ℕ) × (Fin m → ℕ) × ℕ |
        IsQualifyingSeq p.1 p.2.2 ∧ IsQualifyingSeq p.2.1 p.2.2 ∧ p.2.2 ≤ n} :
      Set ((Fin k → ℕ) × (Fin m → ℕ) × ℕ)) ≃
      Σ t : Fin n,
        {x : Fin k → ℕ // IsQualifyingSeq x (t.1 + 1)} ×
          {y : Fin m → ℕ // IsQualifyingSeq y (t.1 + 1)} where
  toFun p := by
    rcases p with ⟨⟨x, y, z⟩, hp⟩
    rcases hp with ⟨hx, hy, hzn⟩
    have hxprops := (IsQualifyingSeq_def k x z).1 hx
    have hzpos : 1 ≤ z := by
      exact le_trans hxprops.2.1 (le_trans (hxprops.1 (Fin.zero_le (-1 : Fin k))) hxprops.2.2)
    refine ⟨⟨z - 1, ?_⟩, ⟨⟨x, ?_⟩, ⟨y, ?_⟩⟩⟩
    · have hzle : z - 1 + 1 ≤ n := by
        simpa [Nat.sub_add_cancel hzpos] using hzn
      exact Nat.lt_of_succ_le hzle
    · simpa [Nat.sub_add_cancel hzpos] using hx
    · simpa [Nat.sub_add_cancel hzpos] using hy
  invFun s := by
    rcases s with ⟨t, x, y⟩
    refine ⟨(x.1, y.1, t.1 + 1), ?_⟩
    exact ⟨x.2, y.2, Nat.succ_le_of_lt t.2⟩
  left_inv p := by
    rcases p with ⟨⟨x, y, z⟩, hp⟩
    rcases hp with ⟨hx, hy, hzn⟩
    have hxprops := (IsQualifyingSeq_def k x z).1 hx
    have hzpos : 1 ≤ z := by
      exact le_trans hxprops.2.1 (le_trans (hxprops.1 (Fin.zero_le (-1 : Fin k))) hxprops.2.2)
    apply Subtype.ext
    simp [Nat.sub_add_cancel hzpos]
  right_inv s := by
    rcases s with ⟨t, x, y⟩
    apply Sigma.ext
    · apply Fin.ext
      simp
    · rfl

lemma triple_nat_card_eq_sum
    (IsQualifyingSeq : {q : ℕ} → (Fin q → ℕ) → ℕ → Prop)
    (IsQualifyingSeq_def : ∀ q w z, ∀ [NeZero q],
      IsQualifyingSeq w z ↔ Monotone w ∧ 1 ≤ w 0 ∧ w (-1 : Fin q) ≤ z)
    (k m n : ℕ) [NeZero k] [NeZero m] :
    Nat.card ({p : (Fin k → ℕ) × (Fin m → ℕ) × ℕ |
        IsQualifyingSeq p.1 p.2.2 ∧ IsQualifyingSeq p.2.1 p.2.2 ∧ p.2.2 ≤ n} :
      Set ((Fin k → ℕ) × (Fin m → ℕ) × ℕ)) =
      ∑ t ∈ Finset.range n, Nat.choose (t + k) k * Nat.choose (t + m) m := by
  rw [Nat.card_congr (tripleEquivSigma IsQualifyingSeq IsQualifyingSeq_def k m n)]
  letI : ∀ t : Fin n, Finite {x : Fin k → ℕ // IsQualifyingSeq x (t.1 + 1)} := fun t =>
    Finite.of_equiv (Sym (Fin (t.1 + 1)) k)
      (qualSeqEquivSym IsQualifyingSeq IsQualifyingSeq_def k (t.1 + 1)).symm
  letI : ∀ t : Fin n, Finite {y : Fin m → ℕ // IsQualifyingSeq y (t.1 + 1)} := fun t =>
    Finite.of_equiv (Sym (Fin (t.1 + 1)) m)
      (qualSeqEquivSym IsQualifyingSeq IsQualifyingSeq_def m (t.1 + 1)).symm
  rw [Nat.card_sigma]
  simp_rw [Nat.card_prod]
  simp_rw [qualSeq_nat_card IsQualifyingSeq IsQualifyingSeq_def]
  have hk : ∀ t : Fin n, t.1 + 1 + k - 1 = t.1 + k := by intro t; omega
  have hm : ∀ t : Fin n, t.1 + 1 + m - 1 = t.1 + m := by intro t; omega
  simp_rw [hk, hm]
  rw [Finset.sum_fin_eq_sum_range]
  apply Finset.sum_congr rfl
  intro t ht
  have hlt : t < n := Finset.mem_range.mp ht
  simp [hlt]

/--
Let $k$ and $m$ be positive integers. For a positive integer $n$, let $f(n)$ be the number of integer sequences $x_1, ..., x_k, y_1, ..., y_m, z$ satisfying $1 \leq x_1 \leq ... \leq x_k \leq z \leq n$
and $1 \leq y_1 \leq ... \leq y_m \leq z \leq n$. Show that $f(n)$ can be expressed as a polynomial in $n$ with nonnegative coefficients.
-/
theorem putnam_2024_b5
    (IsQualifyingSeq : {q : ℕ} → (Fin q → ℕ) → ℕ → Prop)
    (IsQualifyingSeq_def : ∀ q w z, ∀ [NeZero q],
      IsQualifyingSeq w z ↔ Monotone w ∧ 1 ≤ w 0 ∧ w (-1 : Fin q) ≤ z)
    (k m : ℕ) [NeZero k] [NeZero m]
    (f : ℕ → ℕ)
    (f_def : ∀ n,
      f n = {(x, y, z) : (Fin k → ℕ) × (Fin m → ℕ) × ℕ |
        IsQualifyingSeq x z ∧ IsQualifyingSeq y z ∧ z ≤ n}.ncard) :
    ∃ P : ℚ[X],
      (∀ n > 0, f n = P.eval (n : ℚ)) ∧
      (∀ i, 0 ≤ P.coeff i) := by
  refine ⟨putnamPolyAux k m, ?_, putnamPolyAux_coeff_nonneg k m⟩
  intro n hn
  rw [f_def n]
  rw [← Nat.card_coe_set_eq]
  change ((Nat.card ({p : (Fin k → ℕ) × (Fin m → ℕ) × ℕ |
      IsQualifyingSeq p.1 p.2.2 ∧ IsQualifyingSeq p.2.1 p.2.2 ∧ p.2.2 ≤ n} :
    Set ((Fin k → ℕ) × (Fin m → ℕ) × ℕ)) : ℕ) : ℚ) = (putnamPolyAux k m).eval (n : ℚ)
  rw [triple_nat_card_eq_sum IsQualifyingSeq IsQualifyingSeq_def k m n]
  rw [putnamPolyAux_eval_eq_sum]
  norm_num [Nat.cast_sum, Nat.cast_mul]
