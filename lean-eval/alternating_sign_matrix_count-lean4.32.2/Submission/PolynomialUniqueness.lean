import Submission.CyclicPolynomialClosure

namespace Submission.Helpers

open MvPolynomial

lemma fin_val_le_of_strictMono
    {N : ℕ} (g : Fin N → ℕ) (hg : StrictMono g) (i : Fin N) :
    i.1 ≤ g i := by
  have haux : ∀ (k : ℕ) (hk : k < N), k ≤ g ⟨k, hk⟩ := by
    intro k hk
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
        have hk' : k < N := by omega
        have hlt :
            g ⟨k, hk'⟩ < g ⟨k + 1, hk⟩ :=
          hg (by simp)
        exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hk') hlt)
  exact haux i.1 i.2

lemma choose_le_degree_of_injective
    {N : ℕ} (d : Fin N →₀ ℕ) (hd : Function.Injective d) :
    Nat.choose N 2 ≤ d.degree := by
  classical
  let s : Finset ℕ := Finset.univ.image d
  have hcard : s.card = N := by
    dsimp only [s]
    rw [Finset.card_image_of_injective Finset.univ hd]
    simp
  let g : Fin N ↪o ℕ := s.orderEmbOfFin hcard
  have hpoint (i : Fin N) : i.1 ≤ g i :=
    fin_val_le_of_strictMono g g.strictMono i
  calc
    Nat.choose N 2 = ∑ i : Fin N, i.1 := by
      rw [show (∑ i : Fin N, i.1) =
          ∑ i ∈ Finset.range N, i by
        simpa using Fin.sum_univ_eq_sum_range (fun i : ℕ => i) N]
      simp [Finset.sum_range_id, Nat.choose_two_right]
    _ ≤ ∑ i : Fin N, g i :=
      Finset.sum_le_sum fun i _ => hpoint i
    _ = ∑ x : s, (x : ℕ) := by
      simpa [g] using
        (s.orderIsoOfFin hcard).toEquiv.sum_comp (fun x : s => (x : ℕ))
    _ = ∑ x ∈ s, x := by
      simpa using Finset.sum_coe_sort s (fun x : ℕ => x)
    _ = ∑ i : Fin N, d i := by
      dsimp only [s]
      rw [Finset.sum_image]
      exact hd.injOn
    _ = d.degree := by
      rw [Finsupp.degree_eq_sum]

lemma mapDomain_swap_eq_of_eq
    {α : Type*} [DecidableEq α] (d : α →₀ ℕ) {a b : α}
    (h : d a = d b) :
    d.mapDomain (Equiv.swap a b) = d := by
  ext x
  simp only [Finsupp.mapDomain_equiv_apply]
  by_cases hxa : x = a
  · subst x
    simp [h.symm]
  · by_cases hxb : x = b
    · subst x
      simp [h]
    · simp [Equiv.swap_apply_def, hxa, hxb]

lemma exponent_injective_of_rename_sign
    {N : ℕ} (H : MvPolynomial (Fin N) ℚ)
    (hperm : ∀ e : Equiv.Perm (Fin N),
      MvPolynomial.rename e H =
        ((Equiv.Perm.sign e : ℤˣ) : ℤ) • H)
    {d : Fin N →₀ ℕ} (hd : d ∈ H.support) :
    Function.Injective d := by
  intro a b hab
  by_contra hne
  have hswap := hperm (Equiv.swap a b)
  rw [Equiv.Perm.sign_swap hne] at hswap
  have hfixed : d.mapDomain (Equiv.swap a b) = d :=
    mapDomain_swap_eq_of_eq d hab
  have hcoeff := congrArg
    (fun p : MvPolynomial (Fin N) ℚ =>
      p.coeff (d.mapDomain (Equiv.swap a b))) hswap
  have hzero : H.coeff d = 0 := by
    rw [MvPolynomial.coeff_rename_mapDomain
      _ (Equiv.swap a b).injective] at hcoeff
    have : H.coeff d = -H.coeff d := by
      simpa [hfixed] using hcoeff
    linarith
  exact (MvPolynomial.mem_support_iff.mp hd) hzero

lemma choose_le_totalDegree_of_fullShift
    (N : ℕ) (p : MvPolynomial (Fin N) ℚ)
    (f : (Fin N → ℤ) → ℤ)
    (hrep : ∀ row,
      MvPolynomial.eval (intCastFun row) p = (f row : ℚ))
    (hfull : IsFullyShiftAntisymmetric N f)
    (hp : p ≠ 0) :
    Nat.choose N 2 ≤ p.totalDegree := by
  cases N with
  | zero => simp
  | succ m =>
      have hsupp : p.support.Nonempty :=
        MvPolynomial.support_nonempty.mpr hp
      obtain ⟨d, hd, hdegree⟩ :=
        p.support.exists_mem_eq_sup hsupp (fun e => e.degree)
      have hdegree' : d.degree = p.totalDegree := by
        simpa only [MvPolynomial.totalDegree, Finsupp.degree_apply,
          Finsupp.sum] using hdegree.symm
      have hdH :
          d ∈ (MvPolynomial.homogeneousComponent p.totalDegree p).support := by
        rw [MvPolynomial.support_homogeneousComponent]
        exact Finset.mem_filter.mpr ⟨hd, hdegree'⟩
      have hperm (e : Equiv.Perm (Fin (m + 1))) :
          MvPolynomial.rename e
              (MvPolynomial.homogeneousComponent p.totalDegree p) =
            ((Equiv.Perm.sign e : ℤˣ) : ℤ) •
              MvPolynomial.homogeneousComponent p.totalDegree p :=
        homogeneousComponent_rename_perm m p f hrep hfull
          p.totalDegree le_rfl e
      have hinj : Function.Injective d :=
        exponent_injective_of_rename_sign
          (MvPolynomial.homogeneousComponent p.totalDegree p) hperm hdH
      exact (choose_le_degree_of_injective d hinj).trans_eq hdegree'

def shiftAntisymValueRat
    {n : ℕ} (f : (Fin (n + 2) → ℤ) → ℚ)
    (x y : ℤ) (tail : Fin n → ℤ) : ℚ :=
  f (Fin.cons x (Fin.cons y tail)) +
      f (Fin.cons (x + 1) (Fin.cons (y + 1) tail)) -
    f (Fin.cons x (Fin.cons (y + 1) tail))

def IsShiftAntisymmetricRat
    (n : ℕ) (f : (Fin (n + 2) → ℤ) → ℚ) : Prop :=
  ∀ x y tail,
    shiftAntisymValueRat f x y tail =
      -shiftAntisymValueRat f y x tail

def IsFullyShiftAntisymmetricRat :
    (m : ℕ) → (((Fin m → ℤ) → ℚ) → Prop)
  | 0, _ => True
  | 1, _ => True
  | m + 2, f =>
      IsShiftAntisymmetricRat m f ∧
        ∀ a : ℤ,
          IsFullyShiftAntisymmetricRat (m + 1)
            (fun row => f (Fin.cons a row))

lemma fullyShiftAntisymmetric_cast :
    ∀ (m : ℕ) (f : (Fin m → ℤ) → ℤ),
      IsFullyShiftAntisymmetric m f →
      IsFullyShiftAntisymmetricRat m (fun row => (f row : ℚ))
  | 0, _, _ => trivial
  | 1, _, _ => trivial
  | m + 2, f, hf => by
      constructor
      · intro x y tail
        have h := hf.1 x y tail
        simp only [shiftAntisymValueRat, shiftAntisymValue] at h ⊢
        exact_mod_cast h
      · intro a
        exact fullyShiftAntisymmetric_cast (m + 1)
          (fun row => f (Fin.cons a row)) (hf.2 a)

lemma fullyShiftAntisymmetricRat_coeff_of_int_eval :
    ∀ (m : ℕ) (P : (Fin m → ℤ) → Polynomial ℚ) (k : ℕ),
      (∀ t : ℤ,
        IsFullyShiftAntisymmetricRat m
          (fun row => (P row).eval (t : ℚ))) →
      IsFullyShiftAntisymmetricRat m
        (fun row => (P row).coeff k)
  | 0, _, _, _ => trivial
  | 1, _, _, _ => trivial
  | m + 2, P, k, hP => by
      constructor
      · intro x y tail
        let R : Polynomial ℚ :=
          P (Fin.cons x (Fin.cons y tail)) +
              P (Fin.cons (x + 1) (Fin.cons (y + 1) tail)) -
            P (Fin.cons x (Fin.cons (y + 1) tail)) +
            (P (Fin.cons y (Fin.cons x tail)) +
                P (Fin.cons (y + 1) (Fin.cons (x + 1) tail)) -
              P (Fin.cons y (Fin.cons (x + 1) tail)))
        have hR : R = 0 := by
          apply Polynomial.eq_zero_of_infinite_isRoot
          refine Set.Infinite.mono ?_
            (Set.infinite_range_of_injective Int.cast_injective)
          intro t ht
          rcases ht with ⟨t, rfl⟩
          change R.eval (t : ℚ) = 0
          have h := (hP t).1 x y tail
          simp only [shiftAntisymValueRat] at h
          simp only [R, Polynomial.eval_add, Polynomial.eval_sub]
          linarith
        have hcoeff := congrArg (fun q : Polynomial ℚ => q.coeff k) hR
        simp only [R, Polynomial.coeff_add, Polynomial.coeff_sub,
          Polynomial.coeff_zero] at hcoeff
        simp only [shiftAntisymValueRat]
        linarith
      · intro a
        exact fullyShiftAntisymmetricRat_coeff_of_int_eval (m + 1)
          (fun row => P (Fin.cons a row)) k
          (fun t => (hP t).2 a)

lemma fullyShiftAntisymmetricRat_tail
    (m : ℕ) (f : (Fin (m + 1) → ℤ) → ℚ)
    (hfull : IsFullyShiftAntisymmetricRat (m + 1) f)
    (a : ℤ) :
    IsFullyShiftAntisymmetricRat m (fun row => f (Fin.cons a row)) := by
  cases m with
  | zero => trivial
  | succ m => exact hfull.2 a

lemma coeff_finSuccEquiv_isFullyShiftAntisymmetricRat
    (m : ℕ) (p : MvPolynomial (Fin (m + 1)) ℚ)
    (f : (Fin (m + 1) → ℤ) → ℚ)
    (hrep : ∀ row,
      MvPolynomial.eval (intCastFun row) p = f row)
    (hfull : IsFullyShiftAntisymmetricRat (m + 1) f)
    (k : ℕ) :
    IsFullyShiftAntisymmetricRat m
      (fun row =>
        MvPolynomial.eval (intCastFun row)
          ((MvPolynomial.finSuccEquiv ℚ m p).coeff k)) := by
  let P : (Fin m → ℤ) → Polynomial ℚ := fun row =>
    Polynomial.map (MvPolynomial.eval (intCastFun row))
      (MvPolynomial.finSuccEquiv ℚ m p)
  have hP :
      ∀ t : ℤ,
        IsFullyShiftAntisymmetricRat m
          (fun row => (P row).eval (t : ℚ)) := by
    intro t
    have hfunctions :
        (fun row : Fin m → ℤ => (P row).eval (t : ℚ)) =
          fun row => f (Fin.cons t row) := by
      funext row
      dsimp only [P]
      rw [← MvPolynomial.eval_eq_eval_mv_eval']
      rw [show Fin.cons (t : ℚ) (intCastFun row) =
          intCastFun (Fin.cons t row) by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;>
          simp [intCastFun]]
      exact hrep (Fin.cons t row)
    rw [hfunctions]
    exact fullyShiftAntisymmetricRat_tail m f hfull t
  simpa only [P, Polynomial.coeff_map] using
    fullyShiftAntisymmetricRat_coeff_of_int_eval m P k hP

lemma fullyShiftAntisymmetricRat_relation_at :
    ∀ (i n : ℕ) (f : (Fin (n + i + 2) → ℤ) → ℚ),
      IsFullyShiftAntisymmetricRat (n + i + 2) f →
      ∀ row,
        f row + f (addRows row (bothAt i n)) -
              f (addRows row (secondAt i n)) =
            -(f (swapAt i n row) +
                f (addRows (swapAt i n row) (bothAt i n)) -
              f (addRows (swapAt i n row) (secondAt i n)))
  | 0, n, f, hf, row => by
      have hrow :
          Fin.cons (row 0)
              (Fin.cons (row 1) (Fin.tail (Fin.tail row))) =
            row := by
        calc
          _ = Fin.cons (row 0) (Fin.tail row) := by
            congr 1
            exact Fin.cons_self_tail (Fin.tail row)
          _ = row := Fin.cons_self_tail row
      have h := hf.1 (row 0) (row 1) (Fin.tail (Fin.tail row))
      simp only [shiftAntisymValueRat] at h
      rw [← hrow]
      simpa only [bothAt, secondAt, addRows_cons,
        swapAt_zero_cons_cons, addRows_zero, add_zero]
        using h
  | i + 1, n, f, hf, row => by
      let g : (Fin (n + i + 2) → ℤ) → ℚ := fun tail =>
        f (Fin.cons (row 0) tail)
      have hg : IsFullyShiftAntisymmetricRat (n + i + 2) g :=
        hf.2 (row 0)
      have h :=
        fullyShiftAntisymmetricRat_relation_at i n g hg (Fin.tail row)
      have hrow : Fin.cons (row 0) (Fin.tail row) = row :=
        Fin.cons_self_tail row
      rw [← hrow]
      simpa only [g, bothAt, secondAt, addRows_cons,
        swapAt_succ_cons, add_zero] using h

lemma homogeneousComponent_swapAt_eval_rat
    (i n : ℕ) (p : MvPolynomial (Fin (n + i + 2)) ℚ)
    (f : (Fin (n + i + 2) → ℤ) → ℚ)
    (hrep : ∀ row,
      MvPolynomial.eval (intCastFun row) p = f row)
    (hfull : IsFullyShiftAntisymmetricRat (n + i + 2) f)
    (d : ℕ) (hdegree : p.totalDegree ≤ d)
    (row : Fin (n + i + 2) → ℤ) :
    MvPolynomial.eval (intCastFun row)
        (MvPolynomial.homogeneousComponent d p) =
      -MvPolynomial.eval (intCastFun (swapAt i n row))
        (MvPolynomial.homogeneousComponent d p) := by
  let swapped := swapAt i n row
  let bothQ := intCastFun (bothAt i n)
  let secondQ := intCastFun (secondAt i n)
  let P : Polynomial ℚ :=
    scaleAffine p (intCastFun row) 0 +
        scaleAffine p (intCastFun row) bothQ -
      scaleAffine p (intCastFun row) secondQ +
      (scaleAffine p (intCastFun swapped) 0 +
          scaleAffine p (intCastFun swapped) bothQ -
        scaleAffine p (intCastFun swapped) secondQ)
  have hP : P = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono ?_
      (Set.infinite_range_of_injective Int.cast_injective)
    intro t ht
    rcases ht with ⟨t, rfl⟩
    change P.eval (t : ℚ) = 0
    have h :=
      fullyShiftAntisymmetricRat_relation_at i n f hfull (smulRows t row)
    rw [swapAt_smul] at h
    have haffine (base offset : Fin (n + i + 2) → ℤ) :
        (fun j => intCastFun base j * (t : ℚ) + intCastFun offset j) =
          intCastFun (addRows (smulRows t base) offset) := by
      funext j
      simp only [intCastFun, addRows, smulRows]
      push_cast
      ring
    have hzero (base : Fin (n + i + 2) → ℤ) :
        (fun j =>
            intCastFun base j * (t : ℚ) +
              (0 : Fin (n + i + 2) → ℚ) j) =
          intCastFun (smulRows t base) := by
      funext j
      simp [intCastFun, smulRows, mul_comm]
    simp only [P, Polynomial.eval_add, Polynomial.eval_sub,
      scaleAffine_eval]
    rw [hzero row, haffine row (bothAt i n),
      haffine row (secondAt i n), hzero swapped,
      haffine swapped (bothAt i n), haffine swapped (secondAt i n)]
    rw [hrep, hrep, hrep, hrep, hrep, hrep]
    dsimp only [swapped] at h ⊢
    linarith
  have hcoeff := congrArg (fun q : Polynomial ℚ => q.coeff d) hP
  simp only [P, Polynomial.coeff_add, Polynomial.coeff_sub,
    Polynomial.coeff_zero] at hcoeff
  rw [scaleAffine_coeff_eq_eval_homogeneousComponent _ _ _ d hdegree,
    scaleAffine_coeff_eq_eval_homogeneousComponent _ _ _ d hdegree,
    scaleAffine_coeff_eq_eval_homogeneousComponent _ _ _ d hdegree,
    scaleAffine_coeff_eq_eval_homogeneousComponent _ _ _ d hdegree,
    scaleAffine_coeff_eq_eval_homogeneousComponent _ _ _ d hdegree,
    scaleAffine_coeff_eq_eval_homogeneousComponent _ _ _ d hdegree] at hcoeff
  dsimp only [swapped] at hcoeff ⊢
  linarith

lemma homogeneousComponent_rename_adjacent_rat
    (i n : ℕ) (p : MvPolynomial (Fin (n + i + 2)) ℚ)
    (f : (Fin (n + i + 2) → ℤ) → ℚ)
    (hrep : ∀ row,
      MvPolynomial.eval (intCastFun row) p = f row)
    (hfull : IsFullyShiftAntisymmetricRat (n + i + 2) f)
    (d : ℕ) (hdegree : p.totalDegree ≤ d) :
    MvPolynomial.rename (adjacentPerm i n)
        (MvPolynomial.homogeneousComponent d p) =
      -MvPolynomial.homogeneousComponent d p := by
  apply mvPolynomial_eq_of_int_eval_eq
  intro row
  rw [MvPolynomial.eval_rename, MvPolynomial.eval_neg]
  rw [← swapAt_eq_comp_adjacentPerm]
  have h := homogeneousComponent_swapAt_eval_rat
    i n p f hrep hfull d hdegree row
  rw [← intCastFun_swapAt]
  linarith

lemma homogeneousComponent_rename_adjacent_rat_of_size
    (i n m : ℕ) (hsize : n + i + 2 = m)
    (p : MvPolynomial (Fin m) ℚ)
    (f : (Fin m → ℤ) → ℚ)
    (hrep : ∀ row,
      MvPolynomial.eval (intCastFun row) p = f row)
    (hfull : IsFullyShiftAntisymmetricRat m f)
    (d : ℕ) (hdegree : p.totalDegree ≤ d) :
    MvPolynomial.rename
        (Equiv.swap (⟨i, by omega⟩ : Fin m)
          (⟨i + 1, by omega⟩ : Fin m))
        (MvPolynomial.homogeneousComponent d p) =
      -MvPolynomial.homogeneousComponent d p := by
  subst m
  simpa only [adjacentPerm, adjacentLeft, adjacentRight] using
    homogeneousComponent_rename_adjacent_rat
      i n p f hrep hfull d hdegree

lemma homogeneousComponent_rename_perm_rat
    (m : ℕ) (p : MvPolynomial (Fin (m + 1)) ℚ)
    (f : (Fin (m + 1) → ℤ) → ℚ)
    (hrep : ∀ row,
      MvPolynomial.eval (intCastFun row) p = f row)
    (hfull : IsFullyShiftAntisymmetricRat (m + 1) f)
    (d : ℕ) (hdegree : p.totalDegree ≤ d)
    (e : Equiv.Perm (Fin (m + 1))) :
    MvPolynomial.rename e (MvPolynomial.homogeneousComponent d p) =
      ((Equiv.Perm.sign e : ℤˣ) : ℤ) •
        MvPolynomial.homogeneousComponent d p := by
  apply rename_eq_sign_smul_of_adjacent m
  intro j
  let k := m - j.1 - 1
  have hsize : k + j.1 + 2 = m + 1 := by
    dsimp only [k]
    omega
  have hadj :=
    homogeneousComponent_rename_adjacent_rat_of_size
      j.1 k (m + 1) hsize p f hrep hfull d hdegree
  have hleft :
      (⟨j.1, by omega⟩ : Fin (m + 1)) = j.castSucc := by
    apply Fin.ext
    rfl
  have hright :
      (⟨j.1 + 1, by omega⟩ : Fin (m + 1)) = j.succ := by
    apply Fin.ext
    rfl
  rw [hleft, hright] at hadj
  exact hadj

lemma choose_le_totalDegree_of_fullShiftRat
    (N : ℕ) (p : MvPolynomial (Fin N) ℚ)
    (f : (Fin N → ℤ) → ℚ)
    (hrep : ∀ row,
      MvPolynomial.eval (intCastFun row) p = f row)
    (hfull : IsFullyShiftAntisymmetricRat N f)
    (hp : p ≠ 0) :
    Nat.choose N 2 ≤ p.totalDegree := by
  cases N with
  | zero => simp
  | succ m =>
      have hsupp : p.support.Nonempty :=
        MvPolynomial.support_nonempty.mpr hp
      obtain ⟨d, hd, hdegree⟩ :=
        p.support.exists_mem_eq_sup hsupp (fun e => e.degree)
      have hdegree' : d.degree = p.totalDegree := by
        simpa only [MvPolynomial.totalDegree, Finsupp.degree_apply,
          Finsupp.sum] using hdegree.symm
      have hdH :
          d ∈ (MvPolynomial.homogeneousComponent p.totalDegree p).support := by
        rw [MvPolynomial.support_homogeneousComponent]
        exact Finset.mem_filter.mpr ⟨hd, hdegree'⟩
      have hperm (e : Equiv.Perm (Fin (m + 1))) :
          MvPolynomial.rename e
              (MvPolynomial.homogeneousComponent p.totalDegree p) =
            ((Equiv.Perm.sign e : ℤˣ) : ℤ) •
              MvPolynomial.homogeneousComponent p.totalDegree p :=
        homogeneousComponent_rename_perm_rat m p f hrep hfull
          p.totalDegree le_rfl e
      have hinj : Function.Injective d :=
        exponent_injective_of_rename_sign
          (MvPolynomial.homogeneousComponent p.totalDegree p) hperm hdH
      exact (choose_le_degree_of_injective d hinj).trans_eq hdegree'

lemma degreeOf_zero_le_of_fullShiftRat
    (m : ℕ) (p : MvPolynomial (Fin (m + 1)) ℚ)
    (f : (Fin (m + 1) → ℤ) → ℚ)
    (hrep : ∀ row,
      MvPolynomial.eval (intCastFun row) p = f row)
    (hfull : IsFullyShiftAntisymmetricRat (m + 1) f)
    (hdegree : p.totalDegree ≤ Nat.choose (m + 1) 2) :
    p.degreeOf 0 ≤ m := by
  by_cases hp : p = 0
  · simp [hp]
  let P := MvPolynomial.finSuccEquiv ℚ m p
  let k := P.natDegree
  let q : MvPolynomial (Fin m) ℚ := P.coeff k
  have hP : P ≠ 0 := by
    exact (MvPolynomial.finSuccEquiv ℚ m).injective.ne hp
  have hq : q ≠ 0 := by
    dsimp only [q, k]
    rw [Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hP
  have hqfull :
      IsFullyShiftAntisymmetricRat m
        (fun row => MvPolynomial.eval (intCastFun row) q) := by
    exact coeff_finSuccEquiv_isFullyShiftAntisymmetricRat
      m p f hrep hfull k
  have hqmin : Nat.choose m 2 ≤ q.totalDegree :=
    choose_le_totalDegree_of_fullShiftRat m q
      (fun row => MvPolynomial.eval (intCastFun row) q)
      (fun _ => rfl) hqfull hq
  have hqtop : q.totalDegree + k ≤ p.totalDegree := by
    exact MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le p k hq
  rw [← MvPolynomial.natDegree_finSuccEquiv] at ⊢
  change k ≤ m
  have hchoose :
      Nat.choose (m + 1) 2 = Nat.choose m 2 + m := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]
  rw [hchoose] at hdegree
  omega

end Submission.Helpers
