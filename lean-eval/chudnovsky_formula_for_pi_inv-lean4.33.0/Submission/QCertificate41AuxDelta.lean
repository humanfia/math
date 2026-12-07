import Submission.QCertificate41AuxDefs
import Mathlib.Tactic.IntervalCases
import Mathlib.RingTheory.PowerSeries.Basic

namespace Submission.Helpers

open scoped BigOperators

lemma int_pow_five_sub_pow_three_dvd_twelve (d : Nat) :
    (12 : Int) ∣ (d : Int) ^ 5 - (d : Int) ^ 3 := by
  have hlt : d % 12 < 12 := Nat.mod_lt d (by norm_num)
  have hd : (d : Int) = 12 * (d / 12 : Nat) + (d % 12 : Nat) := by
    omega
  interval_cases h : d % 12 <;>
    rw [hd] <;>
    norm_num <;>
    ring_nf <;>
    rw [Int.dvd_iff_emod_eq_zero] <;>
    simp [Int.add_emod, Int.mul_emod]
  exact dvd_mul_of_dvd_right (by norm_num : (12 : Int) ∣ 1728) _

lemma sigma_five_sub_sigma_three_dvd_twelve (n : Nat) :
    (12 : Int) ∣
      (ArithmeticFunction.sigma 5 n : Int) -
        (ArithmeticFunction.sigma 3 n : Int) := by
  rw [ArithmeticFunction.sigma_apply, ArithmeticFunction.sigma_apply]
  push_cast
  rw [← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun d _ => int_pow_five_sub_pow_three_dvd_twelve d

open PowerSeries

def RepresentsInt (n : Nat) (a : TruncatedSeries) (f : PowerSeries Int) : Prop :=
  a.size = n ∧ ∀ i, i < n → coeff i f = tsGet a i

lemma aux_tsGet_ofFn (n : Nat) (f : Fin n → Int) {i : Nat} (hi : i < n) :
    tsGet (Array.ofFn f) i = f ⟨i, hi⟩ := by
  simp [tsGet, hi]

lemma aux_foldl_add_range (f : Nat → Int) (n : Nat) :
    (Array.range n).foldl (fun s k => s + f k) 0 =
      ∑ k ∈ Finset.range n, f k := by
  rw [← Array.foldl_toList, Array.toList_range, ← List.foldl_map,
    ← List.sum_eq_foldl]
  rfl

lemma aux_tsGet_tsMul {n i : Nat} (a b : TruncatedSeries) (hi : i < n) :
    tsGet (tsMul n a b) i =
      ∑ k ∈ Finset.range (i + 1), tsGet a k * tsGet b (i - k) := by
  simp only [tsMul, aux_tsGet_ofFn n _ hi]
  exact aux_foldl_add_range (fun k => tsGet a k * tsGet b (i - k)) (i + 1)

lemma representsInt_add {n : Nat} {a b : TruncatedSeries} {f g : PowerSeries Int}
    (ha : RepresentsInt n a f) (hb : RepresentsInt n b g) :
    RepresentsInt n (tsAdd n a b) (f + g) := by
  refine ⟨by simp [tsAdd], ?_⟩
  intro i hi
  rw [map_add, ha.2 i hi, hb.2 i hi]
  simp [tsGet, tsAdd, hi]

lemma representsInt_scale {n : Nat} {a : TruncatedSeries} {f : PowerSeries Int}
    (c : Int) (ha : RepresentsInt n a f) :
    RepresentsInt n (tsScale n c a) (c • f) := by
  refine ⟨by simp [tsScale], ?_⟩
  intro i hi
  change c * coeff i f = tsGet (tsScale n c a) i
  rw [ha.2 i hi]
  simp [tsGet, tsScale, hi]

lemma representsInt_mul {n : Nat} {a b : TruncatedSeries} {f g : PowerSeries Int}
    (ha : RepresentsInt n a f) (hb : RepresentsInt n b g) :
    RepresentsInt n (tsMul n a b) (f * g) := by
  refine ⟨by simp [tsMul], ?_⟩
  intro i hi
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [aux_tsGet_tsMul a b hi]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [ha.2 k (by omega), hb.2 (i - k) (by omega)]

noncomputable def e4FormalInt : PowerSeries Int :=
  PowerSeries.mk fun i =>
    if i = 0 then 1 else 240 * (ArithmeticFunction.sigma 3 i : Int)

noncomputable def e6FormalInt : PowerSeries Int :=
  PowerSeries.mk fun i =>
    if i = 0 then 1 else -504 * (ArithmeticFunction.sigma 5 i : Int)

noncomputable def sigmaThreeFormal : PowerSeries Int :=
  PowerSeries.mk fun i => if i = 0 then 0 else (ArithmeticFunction.sigma 3 i : Int)

noncomputable def sigmaFiveFormal : PowerSeries Int :=
  PowerSeries.mk fun i => if i = 0 then 0 else (ArithmeticFunction.sigma 5 i : Int)

lemma e4FormalInt_eq :
    e4FormalInt = 1 + 240 • sigmaThreeFormal := by
  ext i
  by_cases hi : i = 0
  · subst i
    simp [e4FormalInt, sigmaThreeFormal]
  · rw [map_add]
    change coeff i e4FormalInt = coeff i (1 : PowerSeries Int) +
      240 * coeff i sigmaThreeFormal
    simp [e4FormalInt, sigmaThreeFormal, hi]

lemma e6FormalInt_eq :
    e6FormalInt = 1 + (-504) • sigmaFiveFormal := by
  ext i
  by_cases hi : i = 0
  · subst i
    simp [e6FormalInt, sigmaFiveFormal]
  · rw [map_add]
    change coeff i e6FormalInt = coeff i (1 : PowerSeries Int) +
      (-504) * coeff i sigmaFiveFormal
    simp [e6FormalInt, sigmaFiveFormal, hi]

lemma representsInt_e4Series (n : Nat) :
    RepresentsInt n (e4Series n) e4FormalInt := by
  refine ⟨by simp [e4Series], ?_⟩
  intro i hi
  simp [e4FormalInt, e4Series, tsGet, hi]

lemma representsInt_e6Series (n : Nat) :
    RepresentsInt n (e6Series n) e6FormalInt := by
  refine ⟨by simp [e6Series], ?_⟩
  intro i hi
  simp [e6FormalInt, e6Series, tsGet, hi]

noncomputable def deltaNumeratorFormalInt : PowerSeries Int :=
  e4FormalInt ^ 3 - e6FormalInt ^ 2

lemma representsInt_deltaNumeratorSeries (n : Nat) :
    RepresentsInt n
      (tsAdd n (e4CubeSeries n)
        (tsScale n (-1) (tsMul n (e6Series n) (e6Series n))))
      deltaNumeratorFormalInt := by
  have he4 := representsInt_e4Series n
  have he6 := representsInt_e6Series n
  have he4cube : RepresentsInt n (e4CubeSeries n) (e4FormalInt ^ 3) := by
    simpa [e4CubeSeries, pow_succ, pow_two] using
      representsInt_mul (representsInt_mul he4 he4) he4
  have he6sq : RepresentsInt n
      (tsMul n (e6Series n) (e6Series n)) (e6FormalInt ^ 2) := by
    simpa [pow_two] using representsInt_mul he6 he6
  have hneg := representsInt_scale (-1) he6sq
  have hadd := representsInt_add he4cube hneg
  simpa [deltaNumeratorFormalInt, sub_eq_add_neg] using hadd

lemma deltaNumeratorFormalInt_coeff_dvd (i : Nat) :
    (1728 : Int) ∣ coeff (i + 1) deltaNumeratorFormalInt := by
  have hsig := sigma_five_sub_sigma_three_dvd_twelve (i + 1)
  obtain ⟨z, hz⟩ := hsig
  have hlin :
      (1728 : Int) ∣
        720 * (ArithmeticFunction.sigma 3 (i + 1) : Int) +
          1008 * (ArithmeticFunction.sigma 5 (i + 1) : Int) := by
    refine ⟨(ArithmeticFunction.sigma 3 (i + 1) : Int) + 7 * z, ?_⟩
    rw [show (ArithmeticFunction.sigma 5 (i + 1) : Int) =
        (ArithmeticFunction.sigma 3 (i + 1) : Int) + 12 * z by omega]
    ring
  have hexpand : deltaNumeratorFormalInt =
      720 • sigmaThreeFormal + 1008 • sigmaFiveFormal +
        172800 • (sigmaThreeFormal ^ 2) +
        13824000 • (sigmaThreeFormal ^ 3) +
        (-254016) • (sigmaFiveFormal ^ 2) := by
    rw [deltaNumeratorFormalInt, e4FormalInt_eq, e6FormalInt_eq]
    ring
  rw [hexpand]
  simp only [map_add]
  change (1728 : Int) ∣
    720 * coeff (i + 1) sigmaThreeFormal +
      1008 * coeff (i + 1) sigmaFiveFormal +
      172800 * coeff (i + 1) (sigmaThreeFormal ^ 2) +
      13824000 * coeff (i + 1) (sigmaThreeFormal ^ 3) +
      (-254016) * coeff (i + 1) (sigmaFiveFormal ^ 2)
  have hi : i + 1 ≠ 0 := by omega
  simp only [sigmaThreeFormal, sigmaFiveFormal, PowerSeries.coeff_mk, if_neg hi]
  have hsq3 : (1728 : Int) ∣
      172800 * coeff (i + 1) (sigmaThreeFormal ^ 2) :=
    dvd_mul_of_dvd_left (by norm_num : (1728 : Int) ∣ 172800) _
  have hcube3 : (1728 : Int) ∣
      13824000 * coeff (i + 1) (sigmaThreeFormal ^ 3) :=
    dvd_mul_of_dvd_left (by norm_num : (1728 : Int) ∣ 13824000) _
  have hsq5 : (1728 : Int) ∣
      -254016 * coeff (i + 1) (sigmaFiveFormal ^ 2) :=
    dvd_mul_of_dvd_left (by norm_num : (1728 : Int) ∣ -254016) _
  exact dvd_add (dvd_add (dvd_add hlin hsq3) hcube3) hsq5

lemma aux_deltaNumeratorShift_get (n i : Nat) (hi : i < n) :
    tsGet (deltaNumeratorShiftSeries n) i =
      coeff (i + 1) deltaNumeratorFormalInt := by
  let numerator := tsAdd (n + 1) (e4CubeSeries (n + 1))
    (tsScale (n + 1) (-1)
      (tsMul (n + 1) (e6Series (n + 1)) (e6Series (n + 1))))
  have hrep := representsInt_deltaNumeratorSeries (n + 1)
  rw [hrep.2 (i + 1) (by omega)]
  simp [deltaNumeratorShiftSeries, e4CubeSeries, tsGet, hi]

lemma aux_deltaUnit_get (n i : Nat) (hi : i < n) :
    tsGet (deltaUnitSeries n) i =
      coeff (i + 1) deltaNumeratorFormalInt / 1728 := by
  let numerator := tsAdd (n + 1) (e4CubeSeries (n + 1))
    (tsScale (n + 1) (-1)
      (tsMul (n + 1) (e6Series (n + 1)) (e6Series (n + 1))))
  have hrep := representsInt_deltaNumeratorSeries (n + 1)
  rw [hrep.2 (i + 1) (by omega)]
  simp [deltaUnitSeries, e4CubeSeries, tsGet, hi]

theorem qCertificate41_auxiliary_delta :
    tsScale 1765 1728 (deltaUnitSeries 1765) =
      deltaNumeratorShiftSeries 1765 := by
  apply Array.ext
  · simp [tsScale, deltaNumeratorShiftSeries]
  · intro i hleft hright
    have hi : i < 1765 := by simpa [tsScale] using hleft
    have hdvd := deltaNumeratorFormalInt_coeff_dvd i
    have hmul :
        1728 * (coeff (i + 1) deltaNumeratorFormalInt / 1728) =
          coeff (i + 1) deltaNumeratorFormalInt := by
      rw [mul_comm]
      exact Int.ediv_mul_cancel hdvd
    have hget :
        tsGet (tsScale 1765 1728 (deltaUnitSeries 1765)) i =
          tsGet (deltaNumeratorShiftSeries 1765) i := by
      rw [tsGet_scale _ _ hi, aux_deltaUnit_get _ _ hi,
        aux_deltaNumeratorShift_get _ _ hi]
      exact hmul
    simpa [tsGet, hleft, hright] using hget

end Submission.Helpers
