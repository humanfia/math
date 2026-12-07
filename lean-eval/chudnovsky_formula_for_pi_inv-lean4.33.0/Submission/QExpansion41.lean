import Submission.QCertificate41Powers
import Mathlib
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse

namespace Submission.Helpers

open PowerSeries

def Represents (n : Nat) (a : TruncatedSeries) (f : PowerSeries ℂ) : Prop :=
  a.size = n ∧ ∀ i, i < n → coeff i f = (tsGet a i : ℂ)

lemma tsGet_ofFn (n : Nat) (f : Fin n → Int) {i : Nat} (hi : i < n) :
    tsGet (Array.ofFn f) i = f ⟨i, hi⟩ := by
  simp [tsGet, hi]

lemma foldl_add_range {R : Type*} [AddCommMonoid R] (f : Nat → R) (n : Nat) :
    (Array.range n).foldl (fun s k ↦ s + f k) 0 = ∑ k ∈ Finset.range n, f k := by
  rw [← Array.foldl_toList, Array.toList_range, ← List.foldl_map, ← List.sum_eq_foldl]
  rfl

lemma sum_mul_expand (p i : Nat) (hp : 0 < p) (a b : Nat → Int) :
    (∑ q ∈ Finset.range (i / p + 1), a (i - p * q) * b q) =
      ∑ k ∈ Finset.range (i + 1),
        a k * (if p ∣ i - k then b ((i - k) / p) else 0) := by
  simp_rw [mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun q _ ↦ i - p * q)
  · intro q hq
    simp only [Finset.mem_range] at hq
    have hqle : q ≤ i / p := by omega
    have hpq : p * q ≤ i := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hp).mp hqle
    simp [hpq, Nat.sub_sub_self]
  · intro q₁ hq₁ q₂ hq₂ heq
    simp only [Finset.mem_range] at hq₁ hq₂
    have hq₁le : q₁ ≤ i / p := by omega
    have hq₂le : q₂ ≤ i / p := by omega
    have hpq₁ : p * q₁ ≤ i := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hp).mp hq₁le
    have hpq₂ : p * q₂ ≤ i := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hp).mp hq₂le
    apply Nat.mul_left_cancel (n := p)
    · exact hp
    · have h := (Nat.sub_add_cancel hpq₁).trans (Nat.sub_add_cancel hpq₂).symm
      rw [heq] at h
      exact Nat.add_left_cancel h
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    refine ⟨(i - k) / p, ?_, ?_⟩
    · simp only [Finset.mem_range]
      have hdiv : (i - k) / p ≤ i / p :=
        Nat.div_le_div_right (Nat.sub_le i k)
      omega
    · have hmul : p * ((i - k) / p) = i - k := Nat.mul_div_cancel' hk.2
      rw [hmul, Nat.sub_sub_self (Nat.le_of_lt_succ hk.1)]
  · intro q hq
    simp only [Finset.mem_range] at hq
    have hqle : q ≤ i / p := by omega
    have hpq : p * q ≤ i := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hp).mp hqle
    simp [hpq, Nat.sub_sub_self, hp]

lemma foldl_singleton {α β : Type*} (f : β → α → β) (b : β) (x : α) :
    (#[x]).foldl f b = f b x := by
  rfl

lemma tsGet_tsMul {n i : Nat} (a b : TruncatedSeries) (hi : i < n) :
    tsGet (tsMul n a b) i =
      ∑ k ∈ Finset.range (i + 1), tsGet a k * tsGet b (i - k) := by
  simp only [tsMul, tsGet_ofFn n _ hi]
  exact foldl_add_range (fun k ↦ tsGet a k * tsGet b (i - k)) (i + 1)

lemma tsGet_tsMulExpand {n p i : Nat} (a b : TruncatedSeries) (hi : i < n) :
    tsGet (tsMulExpand n p a b) i =
      ∑ k ∈ Finset.range (i / p + 1), tsGet a (i - p * k) * tsGet b k := by
  simp only [tsMulExpand, tsGet_ofFn n _ hi]
  exact foldl_add_range (fun k ↦ tsGet a (i - p * k) * tsGet b k) (i / p + 1)

lemma represents_zero (n : Nat) : Represents n (tsZero n) 0 := by
  refine ⟨by simp [tsZero], ?_⟩
  intro i hi
  simp [tsGet, tsZero, hi]

lemma represents_one (n : Nat) : Represents n (tsOne n) 1 := by
  refine ⟨by simp [tsOne], ?_⟩
  intro i hi
  simp [tsGet, tsOne, hi, coeff_one]

lemma represents_add {n : Nat} {a b : TruncatedSeries} {f g : PowerSeries ℂ}
    (ha : Represents n a f) (hb : Represents n b g) :
    Represents n (tsAdd n a b) (f + g) := by
  refine ⟨by simp [tsAdd], ?_⟩
  intro i hi
  simp only [map_add]
  rw [ha.2 i hi, hb.2 i hi]
  simp [tsGet, tsAdd, hi]

lemma represents_scale {n : Nat} {a : TruncatedSeries} {f : PowerSeries ℂ} (c : Int)
    (ha : Represents n a f) :
    Represents n (tsScale n c a) ((c : ℂ) • f) := by
  refine ⟨by simp [tsScale], ?_⟩
  intro i hi
  rw [coeff_smul, ha.2 i hi]
  simp [tsGet, tsScale, hi]

lemma represents_shift {n s : Nat} {a : TruncatedSeries} {f : PowerSeries ℂ}
    (ha : Represents n a f) :
    Represents n (tsShift n s a) (X ^ s * f) := by
  refine ⟨by simp [tsShift], ?_⟩
  intro i hi
  rw [coeff_X_pow_mul']
  by_cases hs : s ≤ i
  · rw [if_pos hs, ha.2 (i - s) (by omega)]
    simp [tsGet, tsShift, hi, hs]
  · simp [tsGet, tsShift, hi, hs]

lemma represents_expand {n p : Nat} (hp : p ≠ 0) {a : TruncatedSeries}
    {f : PowerSeries ℂ} (ha : Represents n a f) :
    Represents n (tsExpand n p a) (PowerSeries.expand p hp f) := by
  refine ⟨by simp [tsExpand], ?_⟩
  intro i hi
  rw [coeff_expand]
  by_cases hpi : p ∣ i
  · rw [if_pos hpi, ha.2 (i / p) (by
      exact lt_of_le_of_lt (Nat.div_le_self i p) hi)]
    simp [tsGet, tsExpand, hi, hpi]
  · simp [tsGet, tsExpand, hi, hpi]

lemma represents_mul {n : Nat} {a b : TruncatedSeries} {f g : PowerSeries ℂ}
    (ha : Represents n a f) (hb : Represents n b g) :
    Represents n (tsMul n a b) (f * g) := by
  refine ⟨by simp [tsMul], ?_⟩
  intro i hi
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [tsGet_tsMul a b hi]
  push_cast
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [ha.2 k (by omega), hb.2 (i - k) (by omega)]

lemma represents_mulExpand {n p : Nat} (hp : p ≠ 0) {a b : TruncatedSeries}
    {f g : PowerSeries ℂ} (ha : Represents n a f) (hb : Represents n b g) :
    Represents n (tsMulExpand n p a b) (f * PowerSeries.expand p hp g) := by
  refine ⟨by simp [tsMulExpand], ?_⟩
  intro i hi
  calc
    coeff i (f * PowerSeries.expand p hp g) =
        ∑ k ∈ Finset.range (i + 1),
          coeff k f * coeff (i - k) (PowerSeries.expand p hp g) := by
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    _ = ∑ k ∈ Finset.range (i + 1),
          (tsGet a k : ℂ) *
            (if p ∣ i - k then (tsGet b ((i - k) / p) : ℂ) else 0) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      rw [ha.2 k (by omega), coeff_expand]
      by_cases hdvd : p ∣ i - k
      · rw [if_pos hdvd, hb.2 ((i - k) / p) (by
          exact lt_of_le_of_lt (Nat.div_le_self (i - k) p) (by omega))]
        simp [hdvd]
      · simp [hdvd]
    _ = (∑ k ∈ Finset.range (i + 1),
          tsGet a k * (if p ∣ i - k then tsGet b ((i - k) / p) else 0) : Int) := by
      push_cast
      rfl
    _ = (∑ k ∈ Finset.range (i / p + 1),
          tsGet a (i - p * k) * tsGet b k : Int) := by
      exact_mod_cast (sum_mul_expand p i (Nat.pos_of_ne_zero hp) (tsGet a) (tsGet b)).symm
    _ = (tsGet (tsMulExpand n p a b) i : ℂ) := by
      rw [tsGet_tsMulExpand a b hi]

lemma represents_shiftMulExpand {n shift p : Nat} (hp : p ≠ 0)
    {a b : TruncatedSeries} {f g : PowerSeries ℂ}
    (ha : Represents n a f) (hb : Represents n b g) :
    Represents n (tsShiftMulExpand n shift p a b)
      (X ^ shift * (f * PowerSeries.expand p hp g)) := by
  rw [tsShiftMulExpand_eq]
  exact represents_shift (represents_mulExpand hp ha hb)

noncomputable def e4Formal : PowerSeries ℂ :=
  PowerSeries.mk fun i ↦
    if i = 0 then 1 else (240 * (ArithmeticFunction.sigma 3 i : Int) : ℂ)

noncomputable def e6Formal : PowerSeries ℂ :=
  PowerSeries.mk fun i ↦
    if i = 0 then 1 else (-504 * (ArithmeticFunction.sigma 5 i : Int) : ℂ)

noncomputable def e4CubeFormal : PowerSeries ℂ := e4Formal ^ 3

noncomputable def deltaNumeratorFormal : PowerSeries ℂ :=
  e4CubeFormal - e6Formal ^ 2

noncomputable def deltaUnitFormal : PowerSeries ℂ :=
  PowerSeries.mk fun i ↦ coeff (i + 1) deltaNumeratorFormal / 1728

noncomputable def jRegularFormal : PowerSeries ℂ :=
  e4CubeFormal * deltaUnitFormal⁻¹

lemma represents_e4Series (n : Nat) : Represents n (e4Series n) e4Formal := by
  refine ⟨by simp [e4Series], ?_⟩
  intro i hi
  simp [e4Formal, e4Series, tsGet, hi]

lemma represents_e6Series (n : Nat) : Represents n (e6Series n) e6Formal := by
  refine ⟨by simp [e6Series], ?_⟩
  intro i hi
  simp [e6Formal, e6Series, tsGet, hi]

lemma represents_e4CubeSeries (n : Nat) :
    Represents n (e4CubeSeries n) e4CubeFormal := by
  simpa [e4CubeSeries, e4CubeFormal, pow_succ, pow_two] using
    represents_mul (represents_mul (represents_e4Series n) (represents_e4Series n))
      (represents_e4Series n)

lemma represents_deltaNumeratorSeries (n : Nat) :
    Represents n
      (tsAdd n (e4CubeSeries n) (tsScale n (-1) (tsMul n (e6Series n) (e6Series n))))
      deltaNumeratorFormal := by
  have he6sq := represents_mul (represents_e6Series n) (represents_e6Series n)
  have hneg := represents_scale (-1) he6sq
  have hneg' : Represents n
      (tsScale n (-1) (tsMul n (e6Series n) (e6Series n)))
      ((-1 : ℂ) • (e6Formal * e6Formal)) := by
    simpa using hneg
  have hformal : deltaNumeratorFormal =
      e4CubeFormal + (-1 : ℂ) • (e6Formal * e6Formal) := by
    unfold deltaNumeratorFormal
    rw [pow_two]
    module
  rw [hformal]
  exact represents_add (represents_e4CubeSeries n) hneg'

lemma represents_deltaNumeratorShiftSeries (n : Nat) :
    Represents n (deltaNumeratorShiftSeries n)
      (PowerSeries.mk fun i ↦ coeff (i + 1) deltaNumeratorFormal) := by
  let a := tsAdd (n + 1) (e4CubeSeries (n + 1))
    (tsScale (n + 1) (-1) (tsMul (n + 1) (e6Series (n + 1)) (e6Series (n + 1))) )
  have ha : Represents (n + 1) a deltaNumeratorFormal :=
    represents_deltaNumeratorSeries (n + 1)
  refine ⟨by simp [deltaNumeratorShiftSeries], ?_⟩
  intro i hi
  rw [PowerSeries.coeff_mk, ha.2 (i + 1) (by omega)]
  simp [a, deltaNumeratorShiftSeries, e4CubeSeries, tsGet, hi]

lemma represents_deltaUnitSeries :
    Represents 1765 (deltaUnitSeries 1765) deltaUnitFormal := by
  refine ⟨by simp [deltaUnitSeries], ?_⟩
  intro i hi
  have hshift := (represents_deltaNumeratorShiftSeries 1765).2 i hi
  have hcert := congrArg (fun a ↦ tsGet a i) qCertificate41_auxiliary.1
  have hcert' :
      1728 * tsGet (deltaUnitSeries 1765) i =
        tsGet (deltaNumeratorShiftSeries 1765) i := by
    simpa [tsGet, tsScale, hi] using hcert
  have hscaled :
      (1728 : ℂ) * (tsGet (deltaUnitSeries 1765) i : ℂ) =
        coeff i (PowerSeries.mk fun k ↦ coeff (k + 1) deltaNumeratorFormal) := by
    rw [hshift]
    exact_mod_cast hcert'
  rw [show coeff i deltaUnitFormal = coeff (i + 1) deltaNumeratorFormal / 1728 by
    simp [deltaUnitFormal]]
  rw [PowerSeries.coeff_mk] at hscaled
  apply (div_eq_iff (by norm_num : (1728 : ℂ) ≠ 0)).2
  simpa [mul_comm] using hscaled.symm

lemma deltaUnitFormal_constantCoeff : constantCoeff deltaUnitFormal = 1 := by
  have hcoeff := represents_deltaUnitSeries.2 0 (by norm_num)
  have hvalue : tsGet (deltaUnitSeries 1765) 0 = 1 := by
    have hvalueInt := (representsInt_auxDeltaUnitSeries 1765).2 0 (by norm_num)
    rw [auxDeltaUnitFormalInt_constantCoeff] at hvalueInt
    exact hvalueInt.symm
  rw [coeff_zero_eq_constantCoeff] at hcoeff
  simpa [hvalue] using hcoeff

lemma jRegularSeries_size (n : Nat) : (jRegularSeries n).size = n := by
  simp [jRegularSeries, tsOfNatDigits]

lemma tsMul_comm_of_size {n : Nat} {a b : TruncatedSeries}
    (ha : a.size = n) (hb : b.size = n) : tsMul n a b = tsMul n b a := by
  let f : PowerSeries ℂ := PowerSeries.mk fun i ↦ (tsGet a i : ℂ)
  let g : PowerSeries ℂ := PowerSeries.mk fun i ↦ (tsGet b i : ℂ)
  have hfa : Represents n a f := ⟨ha, by simp [f]⟩
  have hgb : Represents n b g := ⟨hb, by simp [g]⟩
  have hab := represents_mul hfa hgb
  have hba := represents_mul hgb hfa
  apply Array.ext
  · exact hab.1.trans hba.1.symm
  · intro i hi₁ hi₂
    have hi : i < n := by simpa [hab.1] using hi₁
    have hcoeff : coeff i (f * g) = coeff i (g * f) := by rw [mul_comm]
    rw [hab.2 i hi, hba.2 i hi] at hcoeff
    have hget : tsGet (tsMul n a b) i = tsGet (tsMul n b a) i := by
      exact_mod_cast hcoeff
    simpa [tsGet, hi₁, hi₂] using hget

lemma deltaUnitFormal_mul_jRegularFormal :
    deltaUnitFormal * jRegularFormal = e4CubeFormal := by
  calc
    deltaUnitFormal * jRegularFormal =
        e4CubeFormal * (deltaUnitFormal * deltaUnitFormal⁻¹) := by
      rw [jRegularFormal]
      ring
    _ = e4CubeFormal := by
      rw [PowerSeries.mul_inv_cancel deltaUnitFormal (by
        rw [deltaUnitFormal_constantCoeff]
        exact one_ne_zero)]
      simp

lemma represents_jRegularSeries :
    Represents 1765 (jRegularSeries 1765) jRegularFormal := by
  have hdelta := represents_deltaUnitSeries
  have he4 := represents_e4CubeSeries 1765
  have harray :
      tsMul 1765 (jRegularSeries 1765) (deltaUnitSeries 1765) =
        e4CubeSeries 1765 := by
    exact (tsMul_comm_of_size (jRegularSeries_size 1765) hdelta.1).trans
      qCertificate41_auxiliary.2
  refine ⟨jRegularSeries_size 1765, ?_⟩
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
      have hprod : jRegularFormal * deltaUnitFormal = e4CubeFormal := by
        rw [mul_comm]
        exact deltaUnitFormal_mul_jRegularFormal
      have hformal :
          ∑ k ∈ Finset.range (i + 1),
              coeff k jRegularFormal * coeff (i - k) deltaUnitFormal =
            (tsGet (e4CubeSeries 1765) i : ℂ) := by
        have hcoeff := congrArg (coeff i) hprod
        rw [PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, he4.2 i hi] at hcoeff
        exact hcoeff
      have harrayGet := congrArg (fun a ↦ tsGet a i) harray
      have harraySum :
          ∑ k ∈ Finset.range (i + 1),
              (tsGet (jRegularSeries 1765) k : ℂ) *
                (tsGet (deltaUnitSeries 1765) (i - k) : ℂ) =
            (tsGet (e4CubeSeries 1765) i : ℂ) := by
        have harrayInt :
            ∑ k ∈ Finset.range (i + 1),
                tsGet (jRegularSeries 1765) k *
                  tsGet (deltaUnitSeries 1765) (i - k) =
              tsGet (e4CubeSeries 1765) i := by
          rw [tsGet_tsMul (jRegularSeries 1765) (deltaUnitSeries 1765) hi] at harrayGet
          exact harrayGet
        exact_mod_cast harrayInt
      have hprefix :
          ∑ k ∈ Finset.range i,
              coeff k jRegularFormal * coeff (i - k) deltaUnitFormal =
            ∑ k ∈ Finset.range i,
              (tsGet (jRegularSeries 1765) k : ℂ) *
                (tsGet (deltaUnitSeries 1765) (i - k) : ℂ) := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_range] at hk
        rw [ih k hk (by omega), hdelta.2 (i - k) (by omega)]
      have hd0 : coeff 0 deltaUnitFormal = 1 := by
        simpa [coeff_zero_eq_constantCoeff] using deltaUnitFormal_constantCoeff
      have hda0 : (tsGet (deltaUnitSeries 1765) 0 : ℂ) = 1 := by
        have := hdelta.2 0 (by norm_num)
        rw [hd0] at this
        exact this.symm
      rw [Finset.sum_range_succ, hprefix, Nat.sub_self, hd0, mul_one] at hformal
      rw [Finset.sum_range_succ, Nat.sub_self, hda0, mul_one] at harraySum
      exact add_left_cancel (hformal.trans harraySum.symm)

lemma represents_jRegularPower (i : Nat) (hi : i < 43) :
    Represents 1765
      (tsOfNatDigits 1765 (powerDigitsAt i))
      (jRegularFormal ^ i) := by
  induction i with
  | zero =>
      have hzero : Represents 1765
          (tsOfNatDigits 1765 (powerDigitsAt 0)) 1 := by
        refine ⟨by simp [tsOfNatDigits], ?_⟩
        intro k hk
        rw [tsGet_tsOfNatDigits _ hk]
        have hdigits : powerDigitsAt 0 = 1 :: List.replicate 1764 0 := by
          rfl
        rw [hdigits]
        cases k with
        | zero =>
            rw [PowerSeries.coeff_one, if_pos rfl, List.getD_cons_zero]
            norm_num
        | succ k =>
            rw [List.getD_cons_succ,
              List.getD_replicate (x := 0) (y := 0) (by omega)]
            rw [PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero k)]
            norm_num
      simpa using hzero
  | succ i ih =>
      cases i with
      | zero =>
          simpa [jRegularSeries, powerDigitsAt, powerCertificateAt,
            powerCertificate1] using represents_jRegularSeries
      | succ i =>
          have hi41 : i < 41 := by omega
          have hmul := tsMul_tsOfNatDigits_of_pad 1765
            (powerDigitsAt (i + 1)) powerDigits1
            (powerDigitsAt (i + 2))
            (powerDigitsAt_succ_mul ⟨i, hi41⟩)
          rw [← hmul]
          simpa [pow_succ, jRegularSeries] using
            represents_mul (ih (by omega)) represents_jRegularSeries

noncomputable def phi41RowFormal (yDegree : Nat) : PowerSeries ℂ :=
  (Array.range 43).foldl (fun row xDegree ↦
    row + X ^ (42 - xDegree) *
      ((phi41Coeff xDegree yDegree : ℂ) • jRegularFormal ^ xDegree)) 0

noncomputable def phi41PrincipalFormal : PowerSeries ℂ :=
  (Array.range 43).foldl (fun total yDegree ↦
    total + X ^ (1722 - 41 * yDegree) *
      (phi41RowFormal yDegree *
        PowerSeries.expand 41 (by norm_num) (jRegularFormal ^ yDegree))) 0

noncomputable def phi41RowPartFormal (positive : Bool)
    (yDegree : Nat) : PowerSeries ℂ :=
  (Array.range 43).foldl (fun row xDegree ↦
    row + X ^ (42 - xDegree) *
      ((phi41CoeffPart positive xDegree yDegree : ℂ) •
        jRegularFormal ^ xDegree)) 0

lemma phi41Coeff_eq_parts (i j : Nat) :
    (phi41Coeff i j : ℂ) =
      (phi41CoeffPart true i j : ℂ) -
        (phi41CoeffPart false i j : ℂ) := by
  change (((phi41CoeffPart true i j : Int) -
    (phi41CoeffPart false i j : Int) : Int) : ℂ) = _
  push_cast
  rfl

lemma phi41RowFormal_eq_parts (yDegree : Nat) :
    phi41RowFormal yDegree =
      phi41RowPartFormal true yDegree -
        phi41RowPartFormal false yDegree := by
  let originalStep := fun (row : PowerSeries ℂ) (xDegree : Nat) ↦
    row + X ^ (42 - xDegree) *
      ((phi41Coeff xDegree yDegree : ℂ) •
        jRegularFormal ^ xDegree)
  let partStep := fun (positive : Bool)
      (row : PowerSeries ℂ) (xDegree : Nat) ↦
    row + X ^ (42 - xDegree) *
      ((phi41CoeffPart positive xDegree yDegree : ℂ) •
        jRegularFormal ^ xDegree)
  have h := Array.foldl_induction (as := Array.range 43)
    (motive := fun i original ↦
      original =
        (Array.range i).foldl (partStep true) 0 -
          (Array.range i).foldl (partStep false) 0)
    (init := (0 : PowerSeries ℂ)) (by
      rw [show Array.range 0 = #[] by
        exact Array.range_eq_empty_iff.mpr rfl]
      simp) (f := originalStep) (by
      intro i original horiginal
      have hiElem : (Array.range 43)[i] = i.1 := by
        exact Array.getElem_range i.2
      have htrue :
          (Array.range (i + 1)).foldl (partStep true) 0 =
            partStep true ((Array.range i).foldl (partStep true) 0) i := by
        rw [Array.range_succ, Array.foldl_append, foldl_singleton]
      have hfalse :
          (Array.range (i + 1)).foldl (partStep false) 0 =
            partStep false ((Array.range i).foldl (partStep false) 0) i := by
        rw [Array.range_succ, Array.foldl_append, foldl_singleton]
      rw [hiElem, htrue, hfalse, horiginal]
      simp only [originalStep, partStep]
      rw [phi41Coeff_eq_parts]
      rw [sub_smul, mul_sub]
      abel)
  change (Array.range 43).foldl originalStep 0 =
    (Array.range 43).foldl (partStep true) 0 -
      (Array.range 43).foldl (partStep false) 0
  simpa only [Array.size_range] using h

lemma represents_phi41RowPart (positive : Bool) (yDegree : Nat) :
    Represents 1765
      (tsOfNatDigits 1765 (phi41RowDigits positive yDegree))
      (phi41RowPartFormal positive yDegree) := by
  let arrayStep := fun (row : List Nat) (xDegree : Nat) ↦
    digitAdd row (digitShift (42 - xDegree)
      (digitScale (phi41CoeffPart positive xDegree yDegree)
        (powerDigitsAt xDegree)))
  let formalStep := fun (row : PowerSeries ℂ) (xDegree : Nat) ↦
    row + X ^ (42 - xDegree) *
      ((phi41CoeffPart positive xDegree yDegree : ℂ) •
        jRegularFormal ^ xDegree)
  have h := fold_range_relation 43 arrayStep formalStep
    (fun digits formal ↦
      Represents 1765 (tsOfNatDigits 1765 digits) formal)
    [] 0 (by
      rw [tsOfNatDigits_nil]
      exact represents_zero 1765) (by
      intro i hi digits formal hrow
      have hterm := represents_shift (s := 42 - i)
        (represents_scale (phi41CoeffPart positive i yDegree : Int)
          (represents_jRegularPower i hi))
      rw [tsScale_tsOfNatDigits, tsShift_tsOfNatDigits] at hterm
      rw [← tsAdd_tsOfNatDigits]
      exact represents_add hrow hterm)
  change Represents 1765
    (tsOfNatDigits 1765 ((Array.range 43).foldl arrayStep []))
    ((Array.range 43).foldl formalStep 0)
  exact h

end Submission.Helpers
