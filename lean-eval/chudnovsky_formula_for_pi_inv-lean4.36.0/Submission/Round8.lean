import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Tactic

set_option warningAsError false

noncomputable section

open MvPolynomial

namespace Degree41Certificate

abbrev WeberRecord := Nat × Nat × Int

def phi41Records : List WeberRecord :=
  [(42, 0, 1),
   (41, 17, 41),
   (41, 41, -1),
   (40, 10, 943),
   (40, 34, 123),
   (39, 3, 574),
   (39, 27, -4059),
   (38, 20, 40713),
   (37, 13, -155554),
   (37, 37, 574),
   (36, 6, 72939),
   (36, 30, 3772),
   (35, 23, -160310),
   (34, 16, 733531),
   (33, 9, 701100),
   (33, 33, -2050),
   (32, 2, 15088),
   (32, 26, 339111),
   (31, 19, -1753160),
   (30, 12, -6494359),
   (29, 5, -2488864),
   (29, 29, -462726),
   (28, 22, 3112310),
   (27, 15, 20156994),
   (26, 8, 11736496),
   (25, 1, 10496),
   (25, 25, -3571756),
   (24, 18, -36004437),
   (23, 11, -28050560),
   (22, 4, 10422528),
   (21, 21, 45567400),
   (20, 14, 49796960),
   (19, 7, -41039360),
   (17, 17, -57148096),
   (16, 10, 86812416),
   (15, 3, -16625664),
   (13, 13, -118457856),
   (12, 6, 15450112),
   (9, 9, -8396800),
   (8, 2, 8060928),
   (5, 5, 37617664),
   (1, 1, -1048576)]

def recordKey (r : WeberRecord) : Nat × Nat := (r.1, r.2.1)

def recordCoefficient (r : WeberRecord) : Int := r.2.2

def swapRecord (r : WeberRecord) : WeberRecord :=
  (r.2.1, r.1, r.2.2)

def symmetrizeRecord (r : WeberRecord) : List WeberRecord :=
  if r.1 = r.2.1 then [r] else [r, swapRecord r]

def phi41ExpandedRecords : List WeberRecord :=
  phi41Records.flatMap symmetrizeRecord

theorem phi41Records_length : phi41Records.length = 42 := by
  decide +kernel

theorem phi41RecordKeys_nodup :
    (phi41Records.map recordKey).Nodup := by
  decide +kernel

theorem phi41Records_nonzero :
    phi41Records.Forall (fun r ↦ recordCoefficient r ≠ 0) := by
  decide +kernel

theorem phi41Records_ordered :
    phi41Records.Forall (fun r ↦ r.2.1 ≤ r.1) := by
  decide +kernel

theorem phi41Records_same_parity :
    phi41Records.Forall (fun r ↦ r.1 % 2 = r.2.1 % 2) := by
  decide +kernel

theorem phi41ExpandedRecords_length : phi41ExpandedRecords.length = 73 := by
  decide +kernel

theorem phi41ExpandedRecordKeys_nodup :
    (phi41ExpandedRecords.map recordKey).Nodup := by
  decide +kernel

theorem phi41ExpandedRecords_nonzero :
    phi41ExpandedRecords.Forall (fun r ↦ recordCoefficient r ≠ 0) := by
  decide +kernel

def exponentPair (i j : Nat) : Fin 2 →₀ Nat :=
  Finsupp.single 0 i + Finsupp.single 1 j

@[simp] theorem exponentPair_apply_zero (i j : Nat) :
    exponentPair i j 0 = i := by
  simp [exponentPair]

@[simp] theorem exponentPair_apply_one (i j : Nat) :
    exponentPair i j 1 = j := by
  simp [exponentPair]

theorem exponentPair_inj {i j a b : Nat} :
    exponentPair i j = exponentPair a b ↔ i = a ∧ j = b := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg (fun d ↦ d 0) h,
      by simpa using congrArg (fun d ↦ d 1) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem exponentPair_eta (d : Fin 2 →₀ Nat) :
    exponentPair (d 0) (d 1) = d := by
  ext i
  fin_cases i <;> simp

def recordMonomial (r : WeberRecord) : MvPolynomial (Fin 2) Int :=
  monomial (exponentPair r.1 r.2.1) r.2.2

def polynomialOfRecords : List WeberRecord → MvPolynomial (Fin 2) Int
  | [] => 0
  | r :: rs => recordMonomial r + polynomialOfRecords rs

def symmetricRecordPolynomial (r : WeberRecord) :
    MvPolynomial (Fin 2) Int :=
  polynomialOfRecords (symmetrizeRecord r)

def symmetricPolynomialOfRecords :
    List WeberRecord → MvPolynomial (Fin 2) Int
  | [] => 0
  | r :: rs => symmetricRecordPolynomial r + symmetricPolynomialOfRecords rs

def Phi41 : MvPolynomial (Fin 2) Int :=
  symmetricPolynomialOfRecords phi41Records

def recordLookup : List WeberRecord → Nat → Nat → Int
  | [], _, _ => 0
  | r :: rs, i, j =>
      (if (i, j) = recordKey r then recordCoefficient r else 0) +
        recordLookup rs i j

theorem coeff_polynomialOfRecords (rs : List WeberRecord) (i j : Nat) :
    (polynomialOfRecords rs).coeff (exponentPair i j) =
      recordLookup rs i j := by
  induction rs with
  | nil => simp [polynomialOfRecords, recordLookup]
  | cons r rs ih =>
      simp only [polynomialOfRecords, recordLookup, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, recordMonomial, MvPolynomial.coeff_monomial, ih]
      by_cases hi : i = r.1 <;> by_cases hj : j = r.2.1 <;>
        simp_all [exponentPair_inj, recordKey, recordCoefficient, eq_comm]

theorem polynomialOfRecords_append (xs ys : List WeberRecord) :
    polynomialOfRecords (xs ++ ys) =
      polynomialOfRecords xs + polynomialOfRecords ys := by
  induction xs with
  | nil => simp [polynomialOfRecords]
  | cons x xs ih =>
      simp [polynomialOfRecords, ih, add_assoc]

theorem symmetricPolynomial_eq_expanded (rs : List WeberRecord) :
    symmetricPolynomialOfRecords rs =
      polynomialOfRecords (rs.flatMap symmetrizeRecord) := by
  induction rs with
  | nil => simp [symmetricPolynomialOfRecords, polynomialOfRecords]
  | cons r rs ih =>
      simp [symmetricPolynomialOfRecords, symmetricRecordPolynomial,
        polynomialOfRecords_append, ih]

theorem Phi41_eq_expanded :
    Phi41 = polynomialOfRecords phi41ExpandedRecords := by
  simpa [Phi41, phi41ExpandedRecords] using
    symmetricPolynomial_eq_expanded phi41Records

theorem coeff_Phi41 (i j : Nat) :
    Phi41.coeff (exponentPair i j) =
      recordLookup phi41ExpandedRecords i j := by
  rw [Phi41_eq_expanded, coeff_polynomialOfRecords]

theorem recordLookup_ne_zero_iff_mem_keys
    {rs : List WeberRecord}
    (hkeys : (rs.map recordKey).Nodup)
    (hnz : rs.Forall (fun r ↦ recordCoefficient r ≠ 0))
    (i j : Nat) :
    recordLookup rs i j ≠ 0 ↔ (i, j) ∈ rs.map recordKey := by
  induction rs generalizing i j with
  | nil => simp [recordLookup]
  | cons r rs ih =>
      have hnodup := List.nodup_cons.mp hkeys
      have hcoeff : recordCoefficient r ≠ 0 := by
        exact (List.forall_iff_forall_mem.mp hnz) r (by simp)
      have hnzTail : rs.Forall (fun s ↦ recordCoefficient s ≠ 0) := by
        exact (List.forall_cons _ _ rs).mp hnz |>.2
      have ih' := ih hnodup.2 hnzTail i j
      by_cases hkey : (i, j) = recordKey r
      · have htail : recordLookup rs i j = 0 := by
          apply not_ne_iff.mp
          rw [ih']
          simpa [hkey] using hnodup.1
        simp [recordLookup, hkey, htail, hcoeff]
      · simp [recordLookup, hkey, ih']

theorem recordLookup_Phi41_ne_zero_iff (i j : Nat) :
    recordLookup phi41ExpandedRecords i j ≠ 0 ↔
      (i, j) ∈ phi41ExpandedRecords.map recordKey :=
  recordLookup_ne_zero_iff_mem_keys phi41ExpandedRecordKeys_nodup
    phi41ExpandedRecords_nonzero i j

theorem mem_support_Phi41_iff (d : Fin 2 →₀ Nat) :
    d ∈ Phi41.support ↔
      (d 0, d 1) ∈ phi41ExpandedRecords.map recordKey := by
  calc
    d ∈ Phi41.support ↔ Phi41.coeff d ≠ 0 :=
      MvPolynomial.mem_support_iff
    _ ↔ Phi41.coeff (exponentPair (d 0) (d 1)) ≠ 0 := by
      rw [exponentPair_eta]
    _ ↔ recordLookup phi41ExpandedRecords (d 0) (d 1) ≠ 0 := by
      rw [coeff_Phi41]
    _ ↔ (d 0, d 1) ∈ phi41ExpandedRecords.map recordKey :=
      recordLookup_Phi41_ne_zero_iff (d 0) (d 1)

def phi41SourceSupport : Finset (Fin 2 →₀ Nat) :=
  (phi41ExpandedRecords.map
    (fun r ↦ exponentPair r.1 r.2.1)).toFinset

theorem Phi41_support_complete : Phi41.support = phi41SourceSupport := by
  ext d
  rw [mem_support_Phi41_iff]
  simp only [phi41SourceSupport, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨r, hr, hkey⟩
    refine ⟨r, hr, ?_⟩
    calc
      exponentPair r.1 r.2.1 = exponentPair (d 0) (d 1) :=
        exponentPair_inj.mpr (by simpa [recordKey] using hkey)
      _ = d := exponentPair_eta d
  · rintro ⟨r, hr, hd⟩
    refine ⟨r, hr, ?_⟩
    apply Prod.ext
    · simpa [recordKey] using congrArg (fun e ↦ e 0) hd
    · simpa [recordKey] using congrArg (fun e ↦ e 1) hd

theorem phi41SourceSupport_card : phi41SourceSupport.card = 73 := by
  have hpair : Function.Injective
      (fun k : Nat × Nat ↦ exponentPair k.1 k.2) := by
    intro a b h
    exact Prod.ext (exponentPair_inj.mp h).1 (exponentPair_inj.mp h).2
  have hn : (phi41ExpandedRecords.map
      (fun r ↦ exponentPair r.1 r.2.1)).Nodup := by
    have := phi41ExpandedRecordKeys_nodup.map hpair
    simpa [Function.comp_def, recordKey] using this
  rw [phi41SourceSupport, List.toFinset_card_of_nodup hn]
  exact phi41ExpandedRecords_length

theorem Phi41_support_card : Phi41.support.card = 73 := by
  rw [Phi41_support_complete, phi41SourceSupport_card]

def swapVariables : Fin 2 → Fin 2 := Equiv.swap 0 1

theorem swapVariables_zero : swapVariables 0 = 1 := by
  decide

theorem swapVariables_one : swapVariables 1 = 0 := by
  decide

theorem mapDomain_swap_exponentPair (i j : Nat) :
    (exponentPair i j).mapDomain swapVariables = exponentPair j i := by
  simp [exponentPair, Finsupp.mapDomain_add, swapVariables_zero,
    swapVariables_one, add_comm]

theorem rename_swap_recordMonomial (r : WeberRecord) :
    rename swapVariables (recordMonomial r) =
      recordMonomial (swapRecord r) := by
  rw [recordMonomial, MvPolynomial.rename_monomial,
    mapDomain_swap_exponentPair]
  rfl

theorem rename_swap_symmetricRecordPolynomial (r : WeberRecord) :
    rename swapVariables (symmetricRecordPolynomial r) =
      symmetricRecordPolynomial r := by
  rcases r with ⟨i, j, c⟩
  by_cases h : i = j
  · subst j
    simp [symmetricRecordPolynomial, symmetrizeRecord,
      polynomialOfRecords, rename_swap_recordMonomial, swapRecord]
  · simp [symmetricRecordPolynomial, symmetrizeRecord, h,
      polynomialOfRecords, rename_swap_recordMonomial, swapRecord,
      add_comm]

theorem rename_swap_symmetricPolynomialOfRecords (rs : List WeberRecord) :
    rename swapVariables (symmetricPolynomialOfRecords rs) =
      symmetricPolynomialOfRecords rs := by
  induction rs with
  | nil => simp [symmetricPolynomialOfRecords]
  | cons r rs ih =>
      simp [symmetricPolynomialOfRecords,
        rename_swap_symmetricRecordPolynomial, ih]

theorem Phi41_swap_symmetric :
    rename swapVariables Phi41 = Phi41 := by
  exact rename_swap_symmetricPolynomialOfRecords phi41Records

theorem phi41ExpandedRecords_same_parity :
    phi41ExpandedRecords.Forall (fun r ↦ r.1 % 2 = r.2.1 % 2) := by
  decide +kernel

def x41 : MvPolynomial (Fin 2) Int := X 0

def y41 : MvPolynomial (Fin 2) Int := X 1

def halveEvenRecord (r : WeberRecord) : WeberRecord :=
  (r.1 / 2, r.2.1 / 2, r.2.2)

def halveOddRecordForR (r : WeberRecord) : WeberRecord :=
  ((r.1 - 1) / 2, (r.2.1 - 1) / 2, -r.2.2)

def qHalfRecordTerm (r : WeberRecord) : MvPolynomial (Fin 2) Int :=
  if r.1 % 2 = 0 then recordMonomial (halveEvenRecord r) else 0

def rHalfRecordTerm (r : WeberRecord) : MvPolynomial (Fin 2) Int :=
  if r.1 % 2 = 0 then 0 else recordMonomial (halveOddRecordForR r)

def qHalfPolynomialOfRecords :
    List WeberRecord → MvPolynomial (Fin 2) Int
  | [] => 0
  | r :: rs => qHalfRecordTerm r + qHalfPolynomialOfRecords rs

def rHalfPolynomialOfRecords :
    List WeberRecord → MvPolynomial (Fin 2) Int
  | [] => 0
  | r :: rs => rHalfRecordTerm r + rHalfPolynomialOfRecords rs

def Q41Half : MvPolynomial (Fin 2) Int :=
  qHalfPolynomialOfRecords phi41ExpandedRecords

def R41Half : MvPolynomial (Fin 2) Int :=
  rHalfPolynomialOfRecords phi41ExpandedRecords

def Q41 : MvPolynomial (Fin 2) Int := expand 2 Q41Half

def R41 : MvPolynomial (Fin 2) Int := expand 2 R41Half

theorem two_smul_half_even_exponentPair (i j : Nat)
    (hi : i % 2 = 0) (hj : j % 2 = 0) :
    2 • exponentPair (i / 2) (j / 2) = exponentPair i j := by
  ext k
  fin_cases k <;> simp [exponentPair] <;> omega

theorem expand_recordMonomial_halveEven (r : WeberRecord)
    (hi : r.1 % 2 = 0) (hj : r.2.1 % 2 = 0) :
    expand 2 (recordMonomial (halveEvenRecord r)) = recordMonomial r := by
  rcases r with ⟨i, j, c⟩
  simp only at hi hj
  simp only [recordMonomial, halveEvenRecord, MvPolynomial.expand_monomial]
  rw [two_smul_half_even_exponentPair i j hi hj]

theorem x41_y41_mul_recordMonomial (i j : Nat) (c : Int) :
    x41 * y41 * recordMonomial (i, j, c) =
      recordMonomial (i + 1, j + 1, c) := by
  simp only [x41, y41, recordMonomial, MvPolynomial.X,
    MvPolynomial.monomial_mul_monomial, one_mul]
  have he : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 +
      exponentPair i j = exponentPair (i + 1) (j + 1) := by
    ext k
    fin_cases k <;> simp [exponentPair, Nat.add_comm]
  rw [he]

theorem two_smul_half_odd_exponentPair (i j : Nat)
    (hi : i % 2 = 1) (hj : j % 2 = 1) :
    2 • exponentPair ((i - 1) / 2) ((j - 1) / 2) =
      exponentPair (i - 1) (j - 1) := by
  ext k
  fin_cases k <;> simp [exponentPair] <;> omega

theorem recordMonomial_eq_neg_xy_expand_halveOdd (r : WeberRecord)
    (hi : r.1 % 2 = 1) (hj : r.2.1 % 2 = 1) :
    recordMonomial r =
      -(x41 * y41 * expand 2 (recordMonomial (halveOddRecordForR r))) := by
  rcases r with ⟨i, j, c⟩
  simp only at hi hj
  have hiPos : 0 < i := by omega
  have hjPos : 0 < j := by omega
  have hexpand :
      expand 2 (recordMonomial (halveOddRecordForR (i, j, c))) =
        recordMonomial (i - 1, j - 1, -c) := by
    simp only [recordMonomial, halveOddRecordForR,
      MvPolynomial.expand_monomial]
    rw [two_smul_half_odd_exponentPair i j hi hj]
  rw [hexpand, x41_y41_mul_recordMonomial]
  rw [Nat.sub_add_cancel hiPos, Nat.sub_add_cancel hjPos]
  simp [recordMonomial]

theorem recordMonomial_parity_split (r : WeberRecord)
    (hparity : r.1 % 2 = r.2.1 % 2) :
    recordMonomial r =
      expand 2 (qHalfRecordTerm r) -
        x41 * y41 * expand 2 (rHalfRecordTerm r) := by
  by_cases heven : r.1 % 2 = 0
  · have hevenY : r.2.1 % 2 = 0 := by omega
    simp only [qHalfRecordTerm, rHalfRecordTerm, ite_eq_left heven,
      map_zero, mul_zero, sub_zero]
    exact (expand_recordMonomial_halveEven r heven hevenY).symm
  · have hodd : r.1 % 2 = 1 := by omega
    have hoddY : r.2.1 % 2 = 1 := by omega
    simp only [qHalfRecordTerm, rHalfRecordTerm, ite_eq_right heven,
      map_zero, zero_sub]
    exact recordMonomial_eq_neg_xy_expand_halveOdd r hodd hoddY

theorem polynomialOfRecords_parity_split (rs : List WeberRecord)
    (hparity : rs.Forall (fun r ↦ r.1 % 2 = r.2.1 % 2)) :
    polynomialOfRecords rs =
      expand 2 (qHalfPolynomialOfRecords rs) -
        x41 * y41 * expand 2 (rHalfPolynomialOfRecords rs) := by
  induction rs with
  | nil =>
      simp [polynomialOfRecords, qHalfPolynomialOfRecords,
        rHalfPolynomialOfRecords]
  | cons r rs ih =>
      have hp := (List.forall_cons _ _ rs).mp hparity
      rw [polynomialOfRecords, qHalfPolynomialOfRecords,
        rHalfPolynomialOfRecords, map_add, map_add,
        recordMonomial_parity_split r hp.1, ih hp.2]
      ring

theorem Phi41_even_odd_split :
    Phi41 = Q41 - x41 * y41 * R41 := by
  rw [Phi41_eq_expanded, Q41, R41]
  exact polynomialOfRecords_parity_split phi41ExpandedRecords
    phi41ExpandedRecords_same_parity

def S41 : MvPolynomial (Fin 2) Int :=
  Q41 ^ 2 - x41 ^ 2 * y41 ^ 2 * R41 ^ 2

def P41Preimage : MvPolynomial (Fin 2) Int :=
  Q41Half ^ 2 - x41 * y41 * R41Half ^ 2

theorem expand_P41Preimage : expand 2 P41Preimage = S41 := by
  simp [P41Preimage, S41, Q41, R41, x41, y41]

theorem support_expand_two_even (p : MvPolynomial (Fin 2) Int)
    {d : Fin 2 →₀ Nat} (hd : d ∈ (expand 2 p).support) (i : Fin 2) :
    2 ∣ d i := by
  rw [MvPolynomial.support_expand p (by norm_num)] at hd
  rcases Finset.mem_image.mp hd with ⟨e, _, rfl⟩
  exact ⟨e i, by simp⟩

theorem S41_support_even {d : Fin 2 →₀ Nat} (hd : d ∈ S41.support)
    (i : Fin 2) : 2 ∣ d i := by
  rw [← expand_P41Preimage] at hd
  exact support_expand_two_even P41Preimage hd i

def halveExponent (d : Fin 2 →₀ Nat) : Fin 2 →₀ Nat :=
  d.mapRange (fun n ↦ n / 2) (by rfl)

theorem two_smul_halveExponent (d : Fin 2 →₀ Nat)
    (h : ∀ i, 2 ∣ d i) : 2 • halveExponent d = d := by
  ext i
  simp only [halveExponent, Finsupp.smul_apply, Finsupp.mapRange_apply]
  exact Nat.mul_div_cancel' (h i)

def halveEvenPolynomial (p : MvPolynomial (Fin 2) Int) :
    MvPolynomial (Fin 2) Int :=
  (AddMonoidAlgebra.coeff p).sum
    (fun d c ↦ monomial (halveExponent d) c)

theorem expand_halveEvenPolynomial (p : MvPolynomial (Fin 2) Int)
    (h : ∀ d ∈ p.support, ∀ i, 2 ∣ d i) :
    expand 2 (halveEvenPolynomial p) = p := by
  calc
    expand 2 (halveEvenPolynomial p) =
        ∑ d ∈ p.support,
          monomial (2 • halveExponent d) (p.coeff d) := by
      rw [halveEvenPolynomial, MvPolynomial.sum_def]
      simp only [map_sum, MvPolynomial.expand_monomial]
    _ = ∑ d ∈ p.support, monomial d (p.coeff d) := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [two_smul_halveExponent d (h d hd)]
    _ = p := p.as_sum.symm

def P41 : MvPolynomial (Fin 2) Int := halveEvenPolynomial S41

theorem P41_square_substitution :
    expand 2 P41 = Q41 ^ 2 - x41 ^ 2 * y41 ^ 2 * R41 ^ 2 := by
  change expand 2 (halveEvenPolynomial S41) = S41
  exact expand_halveEvenPolynomial S41
    (fun d hd i ↦ S41_support_even (d := d) hd i)

theorem P41_eval₂_squares :
    eval₂ C (fun i : Fin 2 ↦ X i ^ 2) P41 =
      Q41 ^ 2 - x41 ^ 2 * y41 ^ 2 * R41 ^ 2 := by
  change expand 2 P41 = _
  exact P41_square_substitution

theorem P41_eq_preimage : P41 = P41Preimage := by
  apply MvPolynomial.expand_injective (R := Int) (σ := Fin 2)
    (n := 2) (by norm_num)
  rw [P41_square_substitution, expand_P41Preimage]
  rfl

theorem coeff_Phi41_split (d : Fin 2 →₀ Nat) :
    Phi41.coeff d = Q41.coeff d - (x41 * y41 * R41).coeff d := by
  rw [Phi41_even_odd_split, MvPolynomial.coeff_sub]

theorem Q41_support_even {d : Fin 2 →₀ Nat} (hd : d ∈ Q41.support)
    (i : Fin 2) : 2 ∣ d i := by
  exact support_expand_two_even Q41Half (by simpa [Q41] using hd) i

theorem R41_support_even {d : Fin 2 →₀ Nat} (hd : d ∈ R41.support)
    (i : Fin 2) : 2 ∣ d i := by
  exact support_expand_two_even R41Half (by simpa [R41] using hd) i

theorem coeff_Phi41_42_0 : Phi41.coeff (exponentPair 42 0) = 1 := by
  rw [coeff_Phi41]
  decide +kernel

theorem coeff_Phi41_0_42 : Phi41.coeff (exponentPair 0 42) = 1 := by
  rw [coeff_Phi41]
  decide +kernel

theorem coeff_Phi41_41_41 : Phi41.coeff (exponentPair 41 41) = -1 := by
  rw [coeff_Phi41]
  decide +kernel

theorem coeff_Phi41_40_34 : Phi41.coeff (exponentPair 40 34) = 123 := by
  rw [coeff_Phi41]
  decide +kernel

theorem coeff_Phi41_34_40 : Phi41.coeff (exponentPair 34 40) = 123 := by
  rw [coeff_Phi41]
  decide +kernel

theorem coeff_Phi41_1_1 :
    Phi41.coeff (exponentPair 1 1) = -1048576 := by
  rw [coeff_Phi41]
  decide +kernel

theorem coeff_Phi41_42_42 : Phi41.coeff (exponentPair 42 42) = 0 := by
  rw [coeff_Phi41]
  decide +kernel

def evalAtOne (p : MvPolynomial (Fin 2) Int) : Int :=
  eval (fun _ ↦ 1) p

@[simp] theorem evalAtOne_zero : evalAtOne (0 : MvPolynomial (Fin 2) Int) = 0 := by
  simp [evalAtOne]

@[simp] theorem evalAtOne_add (p q : MvPolynomial (Fin 2) Int) :
    evalAtOne (p + q) = evalAtOne p + evalAtOne q := by
  simp [evalAtOne]

@[simp] theorem evalAtOne_sub (p q : MvPolynomial (Fin 2) Int) :
    evalAtOne (p - q) = evalAtOne p - evalAtOne q := by
  simp [evalAtOne]

@[simp] theorem evalAtOne_mul (p q : MvPolynomial (Fin 2) Int) :
    evalAtOne (p * q) = evalAtOne p * evalAtOne q := by
  simp [evalAtOne]

@[simp] theorem evalAtOne_pow (p : MvPolynomial (Fin 2) Int) (n : Nat) :
    evalAtOne (p ^ n) = evalAtOne p ^ n := by
  simp [evalAtOne]

theorem evalAtOne_recordMonomial (r : WeberRecord) :
    evalAtOne (recordMonomial r) = recordCoefficient r := by
  simp only [evalAtOne, recordMonomial, MvPolynomial.eval_monomial, one_pow]
  rw [Finsupp.prod_fun_one, mul_one]
  rfl

theorem evalAtOne_polynomialOfRecords (rs : List WeberRecord) :
    evalAtOne (polynomialOfRecords rs) =
      (rs.map recordCoefficient).sum := by
  induction rs with
  | nil => simp [evalAtOne, polynomialOfRecords]
  | cons r rs ih =>
      simp only [polynomialOfRecords, List.map_cons, List.sum_cons,
        evalAtOne_add, evalAtOne_recordMonomial, ih]

def qRecordValue (r : WeberRecord) : Int :=
  if r.1 % 2 = 0 then recordCoefficient r else 0

def rRecordValue (r : WeberRecord) : Int :=
  if r.1 % 2 = 0 then 0 else -recordCoefficient r

theorem evalAtOne_qHalfRecordTerm (r : WeberRecord) :
    evalAtOne (qHalfRecordTerm r) = qRecordValue r := by
  by_cases h : r.1 % 2 = 0 <;>
    simp [qHalfRecordTerm, qRecordValue, h,
      evalAtOne_recordMonomial, halveEvenRecord, recordCoefficient]

theorem evalAtOne_rHalfRecordTerm (r : WeberRecord) :
    evalAtOne (rHalfRecordTerm r) = rRecordValue r := by
  by_cases h : r.1 % 2 = 0 <;>
    simp [rHalfRecordTerm, rRecordValue, h,
      evalAtOne_recordMonomial, halveOddRecordForR, recordCoefficient]

theorem evalAtOne_qHalfPolynomialOfRecords (rs : List WeberRecord) :
    evalAtOne (qHalfPolynomialOfRecords rs) =
      (rs.map qRecordValue).sum := by
  induction rs with
  | nil => simp [evalAtOne, qHalfPolynomialOfRecords]
  | cons r rs ih =>
      simp only [qHalfPolynomialOfRecords, List.map_cons, List.sum_cons,
        evalAtOne_add,
        evalAtOne_qHalfRecordTerm, ih]

theorem evalAtOne_rHalfPolynomialOfRecords (rs : List WeberRecord) :
    evalAtOne (rHalfPolynomialOfRecords rs) =
      (rs.map rRecordValue).sum := by
  induction rs with
  | nil => simp [evalAtOne, rHalfPolynomialOfRecords]
  | cons r rs ih =>
      simp only [rHalfPolynomialOfRecords, List.map_cons, List.sum_cons,
        evalAtOne_add,
        evalAtOne_rHalfRecordTerm, ih]

theorem evalAtOne_expand_two (p : MvPolynomial (Fin 2) Int) :
    evalAtOne (expand 2 p) = evalAtOne p := by
  unfold evalAtOne
  rw [MvPolynomial.eval_expand]
  rfl

theorem evalAtOne_Phi41 : evalAtOne Phi41 = 43479475 := by
  rw [Phi41_eq_expanded, evalAtOne_polynomialOfRecords]
  decide +kernel

theorem evalAtOne_Q41Half : evalAtOne Q41Half = 288198350 := by
  rw [Q41Half, evalAtOne_qHalfPolynomialOfRecords]
  decide +kernel

theorem evalAtOne_R41Half : evalAtOne R41Half = 244718875 := by
  rw [R41Half, evalAtOne_rHalfPolynomialOfRecords]
  decide +kernel

theorem evalAtOne_Q41 : evalAtOne Q41 = 288198350 := by
  rw [Q41, evalAtOne_expand_two, evalAtOne_Q41Half]

theorem evalAtOne_R41 : evalAtOne R41 = 244718875 := by
  rw [R41, evalAtOne_expand_two, evalAtOne_R41Half]

theorem evalAtOne_P41 : evalAtOne P41 = 23170961161456875 := by
  rw [P41_eq_preimage]
  simp only [P41Preimage, evalAtOne_sub, evalAtOne_pow, evalAtOne_mul,
    evalAtOne_Q41Half, evalAtOne_R41Half]
  have hx : evalAtOne x41 = 1 := by simp [evalAtOne, x41]
  have hy : evalAtOne y41 = 1 := by simp [evalAtOne, y41]
  rw [hx, hy]
  norm_num

end Degree41Certificate
